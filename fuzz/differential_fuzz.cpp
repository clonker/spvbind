// Coverage-guided differential fuzzing of SPIRV-Reflect against spvbind, with FuzzTest. See README.md.
//
// Both run in this process: SPIRV-Reflect from spirv_reflect.c, spvbind as its compiled Lean code (oracle.hpp). In
// fuzzing mode both are instrumented, so the fuzzer is guided by what paths the module takes through either.
//
// The property: if spvbind accepts a module, SPIRV-Reflect accepts it and prints the same scalars. A crash of
// SPIRV-Reflect is caught by the sanitizers. A failing input is written to SPVBIND_FUZZ_FINDINGS (or fuzz/findings)
// as a .spv with both outputs, besides FuzzTest's own reproducer. The bytes target fails on nothing but a crash: what
// would be a failure elsewhere it records (`Records`), a few modules of each kind, to be classified with spirv-val.

#include "oracle.hpp"
#include "reflect_locations.hpp"

#include <fuzztest/fuzztest.h>
#include <gtest/gtest.h>

#include <algorithm>
#include <cctype>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <map>
#include <mutex>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

// Lean's runtime keeps its persistent objects until the process ends, which LeakSanitizer would report at exit. A
// failed huge allocation returns null instead of aborting: SPIRV-Reflect sizes a struct's member arrays by the largest
// member index any decoration names, so one bogus index asks for hundreds of gigabytes, which it then reports as
// ALLOC_FAILED (a rejection, recorded by the bytes target) rather than ending the run.
extern "C" const char* __asan_default_options() { return "detect_leaks=0:allocator_may_return_null=1"; }

namespace {

using spvbind_fuzz::oracleLocations;
using spvbind_fuzz::oracleRejected;
using spvbind_fuzz::oracleSkipped;
using spvbind_fuzz::reflectLocations;

// The most scalars a module may have to be compared. A module of a few hundred bytes can declare billions (one mutated
// array length, or arrays of structs nested a few deep), and listing them takes minutes and gigabytes on both sides,
// which ends a FuzzTest run on its time or memory limit. Over the budget spvbind counts the scalars instead of listing
// them, SPIRV-Reflect's walk stops, and the module is skipped; SPIRV-Reflect still parses it in full, which is where it
// crashes. At 100,000 a module costs at most about half a second in fuzzing mode with AddressSanitizer (2 to 4
// microseconds a scalar for both sides and the comparison), and the structured target skips under 0.1% of the modules
// spvbind accepts.
constexpr std::uint64_t kScalarBudget = 100000;

std::vector<std::string> sortedLines(const std::string& text) {
    std::vector<std::string> lines;
    std::istringstream in(text);
    for (std::string line; std::getline(in, line);)
        if (!line.empty()) lines.push_back(line);
    std::sort(lines.begin(), lines.end());
    return lines;
}

std::string join(const std::vector<std::string>& lines) {
    std::string out;
    for (const auto& l : lines) out += "  " + l + '\n';
    return out;
}

// FNV-1a, to name findings.
std::string digest(const std::string& data) {
    uint64_t h = 1469598103934665603ull;
    for (unsigned char c : data) h = (h ^ c) * 1099511628211ull;
    char buffer[17];
    std::snprintf(buffer, sizeof buffer, "%016llx", (unsigned long long)h);
    return buffer;
}

/// Saves the module and both outputs as `<name>-<hash>.spv`, `.spvbind.txt` and `.reflect.txt`, unless the module is
/// there already; whether it was not.
bool saveFinding(const std::string& module, const std::string& oracle, const std::string& reflect,
                 const std::string& name = "mismatch") {
    const char* env = std::getenv("SPVBIND_FUZZ_FINDINGS");
    std::filesystem::path dir = env ? env : SPVBIND_FUZZ_FINDINGS_DEFAULT;
    dir /= "fuzztest";
    std::error_code ec;
    std::filesystem::create_directories(dir, ec);
    const std::filesystem::path spv = dir / (name + '-' + digest(module) + ".spv");
    if (std::filesystem::exists(spv, ec)) return false;
    std::ofstream(spv, std::ios::binary) << module;
    std::ofstream(std::filesystem::path(spv).replace_extension(".spvbind.txt")) << oracle;
    std::ofstream(std::filesystem::path(spv).replace_extension(".reflect.txt")) << reflect;
    std::fprintf(stderr, "finding saved as %s\n", spv.c_str());
    return true;
}

/// What the bytes target records instead of failing, grouped by kind and a signature of the disagreement: the first
/// `kKeep` modules of a group are saved, every one counted, so that a common kind (thousands a minute) leaves a few
/// files and does not crowd out a rare one. Past `kMaxGroups` groups a new one is counted only, which bounds the files
/// at `kMaxGroups * kKeep` modules. The tally goes to stderr when the process ends.
class Records {
public:
    static constexpr unsigned kKeep = 3, kMaxGroups = 100;

    void add(const std::string& group, const std::string& module, const std::string& oracle,
             const std::string& reflect) {
        std::lock_guard<std::mutex> lock(mutex_);
        auto it = groups_.find(group);
        if (it == groups_.end()) it = groups_.emplace(group, Group{0, 0, groups_.size() < kMaxGroups}).first;
        Group& g = it->second;
        ++g.seen;
        if (g.saved && g.kept < kKeep && saveFinding(module, oracle, reflect, group)) ++g.kept;
    }
    void skip() {
        std::lock_guard<std::mutex> lock(mutex_);
        ++skipped_;
    }
    ~Records() {
        if (groups_.empty() && skipped_ == 0) return;
        std::fprintf(stderr, "records (times seen, modules saved):\n");
        for (const auto& [name, g] : groups_)
            std::fprintf(stderr, "  %-60s %10llu %3u\n", name.c_str(), (unsigned long long)g.seen, g.kept);
        std::fprintf(stderr, "skipped over the scalar budget: %llu\n", (unsigned long long)skipped_);
    }

private:
    struct Group {
        std::uint64_t seen;
        unsigned kept;
        bool saved;  // false past kMaxGroups: counted only
    };
    std::mutex mutex_;
    std::map<std::string, Group> groups_;
    std::uint64_t skipped_ = 0;
};
Records records;

/// The group of a rejection: SPIRV-Reflect's result code, and whether it came from enumerating the push constant
/// blocks rather than from parsing the module: `rejected-result5`, `rejected-result5-enumerating`.
std::string rejectionGroup(const std::string& error) {
    std::string code;
    for (char c : error)
        if (std::isdigit((unsigned char)c)) code += c;
    return "rejected-result" + code + (error.find("enumerating") != std::string::npos ? "-enumerating" : "");
}

/// The signature of a disagreement: the columns whose values differ between the two outputs, taken as multisets (`id`,
/// `struct`, `index`, `name`, `offset`, `scalar`), after `count` if the number of lines does, then what SPIRV-Reflect
/// printed as `unsupported` first, if anything: `scalar+unsupported-0x00000002` for a member it sees as a bool.
std::string disagreementSignature(const std::vector<std::string>& expected, const std::vector<std::string>& actual) {
    static const char* const kColumns[] = {"id", "struct", "index", "name", "offset", "scalar"};
    auto column = [](const std::vector<std::string>& lines, size_t c) {
        std::vector<std::string> values;
        for (const auto& line : lines) {
            size_t start = 0;
            for (size_t i = 0; i < c && start != std::string::npos; ++i)
                if ((start = line.find('\t', start)) != std::string::npos) ++start;
            values.push_back(start == std::string::npos ? "" : line.substr(start, line.find('\t', start) - start));
        }
        std::sort(values.begin(), values.end());
        return values;
    };
    std::vector<std::string> parts;
    if (expected.size() != actual.size()) parts.push_back("count");
    for (size_t c = 0; c < 6; ++c)
        if (column(expected, c) != column(actual, c)) parts.push_back(kColumns[c]);
    for (const auto& line : actual) {
        const size_t u = line.find("\tunsupported ");
        if (u == std::string::npos) continue;
        std::string what = line.substr(u + 13, line.find(' ', u + 13) - (u + 13));  // flags=0x... or matrix
        if (what.compare(0, 6, "flags=") == 0) what.erase(0, 6);
        parts.push_back("unsupported-" + what);
        break;
    }
    std::string signature;
    for (const auto& p : parts) signature += (signature.empty() ? "" : "+") + p;
    return signature;
}

/// The property, for a module given as bytes. If `strict`, SPIRV-Reflect rejecting a module spvbind accepts, listing
/// different scalars, contradicting its own offsets or alone being over the budget is a failure. Otherwise, for the
/// bytes target, it is recorded (`Records`) and the run goes on: on arbitrary bytes it almost always means invalid
/// SPIR-V that the two read differently (a decoration of an undefined id, a result id defined twice), which only
/// spirv-val can tell apart, and FuzzTest ends at the first failure; so only a crash, a sanitizer report or the time
/// limit ends a run there. A module with more scalars than `kScalarBudget` is skipped.
void check(const std::string& module, bool strict) {
    // A crash leaves no time to save the module; with SPVBIND_FUZZ_DUMP=<file>, replaying FuzzTest's reproducer writes
    // it as a .spv before SPIRV-Reflect sees it.
    if (const char* dump = std::getenv("SPVBIND_FUZZ_DUMP")) std::ofstream(dump, std::ios::binary) << module;
    std::string oracle = oracleLocations(module.data(), module.size(), kScalarBudget);
    auto r = reflectLocations(module.data(), module.size(), kScalarBudget);  // always: a crash is a finding by itself
    if (oracleRejected(oracle)) return;                                       // the oracle is silent
    if (oracleSkipped(oracle)) {
        records.skip();
        std::fprintf(stderr, "skipped, spvbind counts %s\n", oracle.c_str() + 6);
        return;
    }
    if (!r.ok) {
        if (!strict) {
            records.add(rejectionGroup(r.text), module, oracle, r.text);
            return;
        }
        saveFinding(module, oracle, r.text, "rejected");
        FAIL() << "spvbind accepted the module, SPIRV-Reflect rejected it: " << r.text;
    }
    auto expected = sortedLines(oracle);
    auto actual = sortedLines(r.text);
    if (r.overBudget) {
        // Not a skip: spvbind lists no more than the budget and SPIRV-Reflect more, so they disagree. (SPIRV-Reflect's
        // walk also counts a member or element it prints nothing for, but where it sees the types spvbind accepted,
        // there is none.)
        if (!strict) {
            records.add("over-budget", module, oracle, r.text);
            return;
        }
        saveFinding(module, oracle, r.text);
        ADD_FAILURE() << "spvbind lists " << expected.size() << " scalars, SPIRV-Reflect more than " << kScalarBudget;
        return;
    }
    if (r.inconsistent || expected != actual) {
        if (!strict) {
            records.add(std::string(r.inconsistent ? "inconsistent-" : "mismatch-") +
                            disagreementSignature(expected, actual), module, oracle, r.text);
            return;
        }
        saveFinding(module, oracle, r.text);
        if (r.inconsistent) ADD_FAILURE() << "SPIRV-Reflect contradicts itself:\n" << r.text;
        EXPECT_EQ(expected, actual) << "spvbind:\n" << join(expected) << "SPIRV-Reflect:\n" << join(actual);
    }
}

// --- Arbitrary bytes, seeded with real modules -------------------------------------------------------------------

std::vector<std::tuple<std::string>> seeds() { return fuzztest::ReadFilesFromDirectory(SPVBIND_FUZZ_SEEDS); }

void OracleAgreesOnBytes(const std::string& module) { check(module, /*strict=*/false); }
FUZZ_TEST(Differential, OracleAgreesOnBytes).WithDomains(fuzztest::Arbitrary<std::string>()).WithSeeds(seeds);

// --- Random interfaces, written as SPIR-V word by word ---------------------------------------------------------------
//
// A structured domain: the fuzzer mutates the interface, not the bytes, so every input is a well-formed module and
// most are valid SPIR-V that spvbind accepts; coverage then guides it to the layouts that matter.

struct Member {
    uint8_t kind;    // < 10: a scalar (kScalars); < 40: a vector of scalar (kind - 10) % 10 with 2 + (kind - 10) / 10
                     // components; < 76: a matrix, see matrixOf; otherwise an earlier struct, by (kind - 76) % their number
    uint8_t gap;     // extra alignments of padding before the member
    uint8_t length;  // 0: as is; otherwise an array of that many, with the std430 stride
};

// Matrix kinds 40 to 75: float or double, 2 to 4 columns and rows, column- or row-major.
struct MatrixKind {
    uint32_t scalar;  // index into kScalars: 0 float, 1 double
    uint32_t columns, rows;
    bool rowMajor;
    uint32_t type() const { return scalar * 9 + (columns - 2) * 3 + (rows - 2); }  // the SPIR-V type, 0 to 17
};
MatrixKind matrixOf(uint8_t kind) {
    uint32_t m = kind - 40;
    return {m / 18, 2 + (m % 9) / 3, 2 + (m % 9) % 3, (m % 18) / 9 != 0};
}
struct StructDesc {
    std::vector<Member> members;
};
struct Interface {
    std::vector<StructDesc> structs;  // in dependency order; the last is the push constant block
    uint8_t flags;                    // kFlag*
    uint16_t salt;                    // chooses ids and the order of names and decorations
};

enum : uint8_t {
    kFlagScalarLayout = 1,    // structs end with their last member, as in the scalar block layout
    kFlagAnonymous = 2,       // the variable has an empty name, as glslc gives anonymous blocks
    kFlagNoBlock = 4,         // no Block decoration (invalid for Vulkan; spvbind does not care)
    kFlagSecondVariable = 8,  // a second push constant variable of the same type
    kFlagDecoy = 16,          // a storage buffer variable of the same struct
    kFlagShuffle = 32,        // names and decorations in an order glslc never produces
    kFlagSwapOffsets = 64,    // the block's first two members have their offsets swapped (valid; spvbind rejects)
};

struct ScalarKind {
    char kind;
    uint32_t width;
};
constexpr ScalarKind kScalars[10] = {{'f', 32}, {'f', 64}, {'i', 32}, {'u', 32}, {'i', 8}, {'u', 8}, {'i', 16}, {'u', 16},
                                     {'i', 64}, {'u', 64}};

constexpr uint32_t kMagic = 0x07230203;
enum Op : uint32_t {
    OpName = 5, OpMemberName = 6, OpMemoryModel = 14, OpEntryPoint = 15, OpExecutionMode = 16, OpCapability = 17,
    OpTypeVoid = 19, OpTypeInt = 21, OpTypeFloat = 22, OpTypeVector = 23, OpTypeMatrix = 24, OpTypeArray = 28,
    OpTypeStruct = 30, OpTypePointer = 32, OpTypeFunction = 33, OpConstant = 43,
    OpFunction = 54, OpFunctionEnd = 56, OpVariable = 59, OpDecorate = 71, OpMemberDecorate = 72, OpLabel = 248,
    OpReturn = 253,
};
enum Capability : uint32_t {
    CapShader = 1, CapFloat64 = 10, CapInt64 = 11, CapInt16 = 22, CapInt8 = 39, CapStoragePushConstant16 = 4435,
    CapStoragePushConstant8 = 4450,
};
constexpr uint32_t kDecorationBlock = 2, kDecorationRowMajor = 4, kDecorationColMajor = 5, kDecorationArrayStride = 6,
    kDecorationMatrixStride = 7, kDecorationOffset = 35, kPushConstant = 9, kStorageBuffer = 12;

using Words = std::vector<uint32_t>;

Words op(uint32_t opcode, std::initializer_list<uint32_t> operands) {
    Words w{((uint32_t)(operands.size() + 1) << 16) | opcode};
    w.insert(w.end(), operands.begin(), operands.end());
    return w;
}
void append(Words& to, const Words& from) { to.insert(to.end(), from.begin(), from.end()); }
Words literal(const std::string& s) {
    std::string bytes = s + '\0';
    while (bytes.size() % 4) bytes += '\0';
    Words w;
    for (size_t i = 0; i < bytes.size(); i += 4)
        w.push_back((uint8_t)bytes[i] | (uint8_t)bytes[i + 1] << 8 | (uint8_t)bytes[i + 2] << 16 | (uint8_t)bytes[i + 3] << 24);
    return w;
}
uint32_t alignUp(uint32_t n, uint32_t a) { return (n + a - 1) / a * a; }
std::string bytesOf(const Words& words) {
    std::string bytes(words.size() * 4, '\0');
    for (size_t i = 0; i < words.size(); ++i)
        for (int b = 0; b < 4; ++b) bytes[4 * i + b] = (char)(words[i] >> (8 * b));
    return bytes;
}

struct Lcg {
    uint32_t state;
    uint32_t next() { return state = state * 1664525u + 1013904223u; }
};

std::string encode(const Interface& interface) {
    const bool scalarLayout = interface.flags & kFlagScalarLayout;
    Lcg rng{interface.salt * 2654435761u + 1};

    // Ids: a permutation of 1..n, so that definition order and numbering are unrelated.
    uint32_t nextId = 1;
    std::vector<uint32_t> ids;
    auto fresh = [&] { ids.push_back(nextId); return nextId++; };
    const size_t nStructs = interface.structs.size();
    std::vector<uint32_t> scalarIds(10, 0), vectorIds(30, 0);  // vector slot v: scalar v % 10, 2 + v / 10 components
    std::vector<uint32_t> matrixIds(18, 0);                      // by MatrixKind::type
    std::vector<uint32_t> lengthIds(256, 0);                     // the OpConstant of each array length used
    std::vector<uint32_t> structIds(nStructs);
    for (auto& s : structIds) s = fresh();
    uint32_t pointer = fresh(), variable = fresh(), main = fresh(), voidType = fresh(), fnType = fresh(), label = fresh();
    uint32_t other = fresh(), decoyPointer = fresh(), decoyVariable = fresh();
    // Resolve member kinds and collect the scalars and vectors used.
    enum Kind : uint8_t { kScalar, kVector, kMatrix, kStruct };
    struct Resolved { Kind kind; uint32_t index; uint32_t length; uint32_t arrayId; };  // a scalar kind, a vector slot,
                                                                                        // a matrix kind, or a struct index
    std::vector<std::vector<Resolved>> resolved(nStructs);
    for (size_t i = 0; i < nStructs; ++i)
        for (const Member& m : interface.structs[i].members) {
            Resolved res{kScalar, 0, m.length, 0};
            if (m.kind >= 76 && i > 0) res = {kStruct, (uint32_t)((m.kind - 76) % i), m.length, 0};
            else if (m.kind >= 40 && m.kind < 76) {
                MatrixKind mk = matrixOf(m.kind);
                res = {kMatrix, m.kind, m.length, 0};
                uint32_t column = (mk.rows - 2) * 10 + mk.scalar;  // the column vector's slot
                if (!scalarIds[mk.scalar]) scalarIds[mk.scalar] = fresh();
                if (!vectorIds[column]) vectorIds[column] = fresh();
                if (!matrixIds[mk.type()]) matrixIds[mk.type()] = fresh();
            } else if (m.kind >= 10 && m.kind < 40) {
                uint32_t v = m.kind - 10;
                res = {kVector, v, m.length, 0};
                if (!scalarIds[v % 10]) scalarIds[v % 10] = fresh();
                if (!vectorIds[v]) vectorIds[v] = fresh();
            } else {
                uint32_t k = m.kind % 10;
                res = {kScalar, k, m.length, 0};
                if (!scalarIds[k]) scalarIds[k] = fresh();
            }
            if (m.length) {
                if (!scalarIds[3]) scalarIds[3] = fresh();  // the lengths' type, a 32-bit unsigned integer
                if (!lengthIds[m.length]) lengthIds[m.length] = fresh();
                res.arrayId = fresh();
            }
            resolved[i].push_back(res);
        }
    for (uint32_t i = 1; i < nextId; ++i) std::swap(ids[i - 1], ids[rng.next() % i]);  // shuffle 1..n
    auto id = [&](uint32_t sequential) { return ids[sequential - 1]; };

    Words capabilities{CapShader};
    Words types, debug, annotations;
    std::vector<Words> debugList, annotationList;
    for (uint32_t k = 0; k < 10; ++k) {
        if (!scalarIds[k]) continue;
        const ScalarKind& s = kScalars[k];
        if (s.kind == 'f') {
            append(types, op(OpTypeFloat, {id(scalarIds[k]), s.width}));
            if (s.width == 64) capabilities.push_back(CapFloat64);
        } else {
            append(types, op(OpTypeInt, {id(scalarIds[k]), s.width, s.kind == 'i' ? 1u : 0u}));
            if (s.width == 64) capabilities.push_back(CapInt64);
            if (s.width == 16) capabilities.push_back(CapInt16);
            if (s.width == 8) capabilities.push_back(CapInt8);
        }
        if (s.width == 8) capabilities.push_back(CapStoragePushConstant8);
        if (s.width == 16) capabilities.push_back(CapStoragePushConstant16);
    }
    for (uint32_t v = 0; v < 30; ++v)
        if (vectorIds[v]) append(types, op(OpTypeVector, {id(vectorIds[v]), id(scalarIds[v % 10]), 2 + v / 10}));
    for (uint32_t t = 0; t < 18; ++t)
        if (matrixIds[t]) {
            uint32_t scalar = t / 9, columns = 2 + (t % 9) / 3, rows = 2 + (t % 9) % 3;
            append(types, op(OpTypeMatrix, {id(matrixIds[t]), id(vectorIds[(rows - 2) * 10 + scalar]), columns}));
        }
    for (uint32_t n = 1; n < 256; ++n)
        if (lengthIds[n]) append(types, op(OpConstant, {id(scalarIds[3]), id(lengthIds[n]), n}));
    std::vector<std::pair<uint32_t, uint32_t>> placed(nStructs);  // (alignment, size) of each struct as laid out
    for (size_t i = 0; i < nStructs; ++i) {
        const bool isBlock = i + 1 == nStructs;
        Words structOp{0, id(structIds[i])};
        uint32_t cursor = 0, align = 1;
        std::vector<uint32_t> offsets;
        for (size_t j = 0; j < resolved[i].size(); ++j) {
            const Resolved& m = resolved[i][j];
            uint32_t a, size, elementId;
            if (m.kind == kStruct) { a = placed[m.index].first; size = placed[m.index].second; elementId = id(structIds[m.index]); }
            else if (m.kind == kMatrix) {
                // An array of its columns, or rows: each a vector, the stride its size rounded up to its alignment.
                MatrixKind mk = matrixOf((uint8_t)m.index);
                uint32_t component = kScalars[mk.scalar].width / 8;
                uint32_t vectorCount = mk.rowMajor ? mk.columns : mk.rows, count = mk.rowMajor ? mk.rows : mk.columns;
                a = scalarLayout ? component : component * (vectorCount == 2 ? 2 : 4);
                uint32_t stride = alignUp(vectorCount * component, a);
                size = count * stride;
                elementId = id(matrixIds[mk.type()]);
                annotationList.push_back(op(OpMemberDecorate, {id(structIds[i]), (uint32_t)j, kDecorationMatrixStride, stride}));
                annotationList.push_back(op(OpMemberDecorate, {id(structIds[i]), (uint32_t)j, mk.rowMajor ? kDecorationRowMajor : kDecorationColMajor}));
            } else if (m.kind == kVector) {
                // std430: a two-component vector is aligned to twice its component, three or four to four times.
                uint32_t component = kScalars[m.index % 10].width / 8, count = 2 + m.index / 10;
                a = scalarLayout ? component : component * (count == 2 ? 2 : 4);
                size = count * component;
                elementId = id(vectorIds[m.index]);
            } else { a = size = kScalars[m.index].width / 8; elementId = id(scalarIds[m.index]); }
            if (m.length) {
                // An array of the element: its std430 stride is the element's size rounded up to its alignment.
                uint32_t stride = alignUp(size, a);
                append(types, op(OpTypeArray, {id(m.arrayId), elementId, id(lengthIds[m.length])}));
                annotationList.push_back(op(OpDecorate, {id(m.arrayId), kDecorationArrayStride, stride}));
                size = m.length * stride;
                elementId = id(m.arrayId);
            }
            structOp.push_back(elementId);
            uint32_t offset = alignUp(cursor, a) + a * interface.structs[i].members[j].gap;
            offsets.push_back(offset);
            cursor = offset + size;
            align = std::max(align, a);
        }
        placed[i] = {align, scalarLayout ? cursor : alignUp(cursor, align)};
        structOp[0] = ((uint32_t)structOp.size() << 16) | OpTypeStruct;
        append(types, structOp);
        std::string name = isBlock ? "Params" : "S" + std::to_string(i);
        debugList.push_back(op(OpName, {id(structIds[i])}));
        append(debugList.back(), literal(name));
        debugList.back()[0] = ((uint32_t)debugList.back().size() << 16) | OpName;
        if (isBlock && (interface.flags & kFlagSwapOffsets) && offsets.size() >= 2) std::swap(offsets[0], offsets[1]);
        for (size_t j = 0; j < offsets.size(); ++j) {
            Words n = op(OpMemberName, {id(structIds[i]), (uint32_t)j});
            append(n, literal("m" + std::to_string(j)));
            n[0] = ((uint32_t)n.size() << 16) | OpMemberName;
            debugList.push_back(n);
            annotationList.push_back(op(OpMemberDecorate, {id(structIds[i]), (uint32_t)j, kDecorationOffset, offsets[j]}));
        }
    }
    const uint32_t block = id(structIds[nStructs - 1]);
    if (!(interface.flags & kFlagNoBlock)) annotationList.push_back(op(OpDecorate, {block, kDecorationBlock}));
    append(types, op(OpTypePointer, {id(pointer), kPushConstant, block}));
    Words variables = op(OpVariable, {id(pointer), id(variable), kPushConstant});
    {
        Words n = op(OpName, {id(variable)});
        append(n, literal(interface.flags & kFlagAnonymous ? "" : "pc"));
        n[0] = ((uint32_t)n.size() << 16) | OpName;
        debugList.push_back(n);
    }
    if (interface.flags & kFlagSecondVariable) append(variables, op(OpVariable, {id(pointer), id(other), kPushConstant}));
    if (interface.flags & kFlagDecoy) {
        append(types, op(OpTypePointer, {id(decoyPointer), kStorageBuffer, block}));
        append(variables, op(OpVariable, {id(decoyPointer), id(decoyVariable), kStorageBuffer}));
    }
    if (interface.flags & kFlagShuffle) {
        for (size_t i = debugList.size(); i > 1; --i) std::swap(debugList[i - 1], debugList[rng.next() % i]);
        for (size_t i = annotationList.size(); i > 1; --i) std::swap(annotationList[i - 1], annotationList[rng.next() % i]);
    }
    for (const auto& d : debugList) append(debug, d);
    for (const auto& a : annotationList) append(annotations, a);

    Words words{kMagic, 0x00010600, 0, nextId, 0};
    std::sort(capabilities.begin(), capabilities.end());
    capabilities.erase(std::unique(capabilities.begin(), capabilities.end()), capabilities.end());
    for (uint32_t c : capabilities) append(words, op(OpCapability, {c}));
    append(words, op(OpMemoryModel, {0, 1}));
    {
        Words e = op(OpEntryPoint, {5, id(main)});
        append(e, literal("main"));
        e.push_back(id(variable));
        e[0] = ((uint32_t)e.size() << 16) | OpEntryPoint;
        append(words, e);
    }
    append(words, op(OpExecutionMode, {id(main), 17, 1, 1, 1}));
    {
        Words n = op(OpName, {id(main)});
        append(n, literal("main"));
        n[0] = ((uint32_t)n.size() << 16) | OpName;
        append(words, n);
    }
    append(words, debug);
    append(words, annotations);
    append(words, op(OpTypeVoid, {id(voidType)}));
    append(words, op(OpTypeFunction, {id(fnType), id(voidType)}));
    append(words, types);
    append(words, variables);
    append(words, op(OpFunction, {id(voidType), id(main), 0, id(fnType)}));
    append(words, op(OpLabel, {id(label)}));
    append(words, op(OpReturn, {}));
    append(words, op(OpFunctionEnd, {}));
    return bytesOf(words);
}

auto InterfaceDomain() {
    using namespace fuzztest;
    auto member = StructOf<Member>(Arbitrary<uint8_t>(), InRange<uint8_t>(0, 8), InRange<uint8_t>(0, 6));
    auto structDesc = StructOf<StructDesc>(VectorOf(member).WithMinSize(1).WithMaxSize(8));
    return StructOf<Interface>(VectorOf(structDesc).WithMinSize(1).WithMaxSize(6), Arbitrary<uint8_t>(),
                               Arbitrary<uint16_t>());
}

void OracleAgreesOnInterfaces(const Interface& interface) { check(encode(interface), /*strict=*/true); }
FUZZ_TEST(Differential, OracleAgreesOnInterfaces).WithDomains(InterfaceDomain());

// The encoder itself: with the plain flags, every interface is a module spvbind accepts, including those with padded
// strides (a `vec3[N]`, a `mat3`, an array of a struct with tail padding), whose elements spvbind wraps in a `Padded`.
void PlainInterfacesAreAccepted(const Interface& interface) {
    Interface plain = interface;
    plain.flags &= (uint8_t)(kFlagAnonymous | kFlagSecondVariable | kFlagDecoy | kFlagShuffle);
    std::string module = encode(plain);
    std::string oracle = oracleLocations(module.data(), module.size(), kScalarBudget);
    EXPECT_FALSE(oracleRejected(oracle)) << oracle;
}
FUZZ_TEST(Encoder, PlainInterfacesAreAccepted).WithDomains(InterfaceDomain());

std::string example() {
    std::ifstream file(std::string(SPVBIND_FUZZ_SEEDS) + "/params.spv", std::ios::binary);
    return std::string((std::istreambuf_iterator<char>(file)), std::istreambuf_iterator<char>());
}

TEST(Oracle, AgreesWithTheExample) {
    std::string module = example();
    ASSERT_FALSE(module.empty()) << "no params.spv among the seeds";
    std::string oracle = oracleLocations(module.data(), module.size(), kScalarBudget);
    ASSERT_FALSE(oracleRejected(oracle)) << oracle;
    EXPECT_NE(oracle.find("Params/Range\t2/1\trange/hi\t20\tf32"), std::string::npos) << oracle;
    check(module, /*strict=*/true);
}

// The 68 bytes on which the bytes target used to stop: a push constant variable of type `uint8_t` (invalid for Vulkan),
// with result id 0. spvbind's header rejects it, and so does the oracle, where `spvbind --locations` lists one scalar:
// SPIRV-Reflect describes the variable as a block without members, which the harness prints as `unsupported`, so the
// two would disagree on every such module.
TEST(Oracle, RejectsAPushConstantVariableThatIsNotAStruct) {
    const std::string module = bytesOf({kMagic, 0x00010400, 0, 0x10000, 0,
                                        0x00040015, 2, 8, 0,      // %2 = OpTypeInt 8 0
                                        0x00040020, 21, 0, 2,     // %21 = OpTypePointer UniformConstant %2
                                        0x0004003b, 21, 0, 9});   // %0 = OpVariable %21 PushConstant
    EXPECT_EQ(oracleLocations(module.data(), module.size(), kScalarBudget),
              "error: a push constant variable is not a struct");
    auto r = reflectLocations(module.data(), module.size(), kScalarBudget);
    EXPECT_TRUE(r.ok && r.text.find("unsupported") != std::string::npos) << r.text;
    check(module, /*strict=*/true);
}

// A budget of exactly the number of scalars lists them all, on both sides; one less, and spvbind counts them instead
// and SPIRV-Reflect stops at the budget and says so.
TEST(Budget, IsExact) {
    std::string module = example();
    ASSERT_FALSE(module.empty()) << "no params.spv among the seeds";
    std::string all = oracleLocations(module.data(), module.size(), UINT64_MAX);
    const size_t n = sortedLines(all).size();
    ASSERT_GT(n, 1u) << all;
    EXPECT_EQ(oracleLocations(module.data(), module.size(), n), all);
    EXPECT_EQ(oracleLocations(module.data(), module.size(), n - 1),
              "skip: " + std::to_string(n) + " scalars, more than " + std::to_string(n - 1));
    auto r = reflectLocations(module.data(), module.size(), n);
    EXPECT_TRUE(r.ok && !r.overBudget) << r.text;
    EXPECT_EQ(sortedLines(r.text), sortedLines(all));
    r = reflectLocations(module.data(), module.size(), n - 1);
    EXPECT_TRUE(r.ok && r.overBudget) << r.text;
    EXPECT_EQ(sortedLines(r.text).size(), n - 1);
}

// A module of a few hundred bytes with billions of scalars, like the one with which the bytes target used to end its
// runs (a block whose first member had become `float a[855834628]`): both sides stop at the budget, the module is
// skipped, and it all takes well under the 10 s that --time_limit_per_input gives an input.
TEST(Budget, HugeModulesAreSkippedPromptly) {
    const auto start = std::chrono::steady_clock::now();
    // S0 { float m0[255]; } and three more, each an array of 255 of the one before: 255^4 floats.
    Interface huge{{}, 0, 0};
    for (uint8_t i = 0; i < 4; ++i) huge.structs.push_back({{Member{uint8_t(i == 0 ? 0 : 76 + i - 1), 0, 255}}});
    std::string module = encode(huge);
    EXPECT_EQ(oracleLocations(module.data(), module.size(), kScalarBudget),
              "skip: 4228250625 scalars, more than " + std::to_string(kScalarBudget));
    auto r = reflectLocations(module.data(), module.size(), kScalarBudget);
    EXPECT_TRUE(r.ok && r.overBudget) << r.text.substr(0, 1000);
    check(module, /*strict=*/true);

    // A float before the array, with the two offsets swapped: spvbind rejects the module, and SPIRV-Reflect alone is
    // over the budget.
    huge.structs.back().members.insert(huge.structs.back().members.begin(), Member{0, 0, 0});
    huge.flags = kFlagSwapOffsets;
    module = encode(huge);
    std::string oracle = oracleLocations(module.data(), module.size(), kScalarBudget);
    EXPECT_TRUE(oracleRejected(oracle)) << oracle;
    r = reflectLocations(module.data(), module.size(), kScalarBudget);
    EXPECT_TRUE(r.ok && r.overBudget) << r.text.substr(0, 1000);
    check(module, /*strict=*/true);

    const std::chrono::duration<double> seconds = std::chrono::steady_clock::now() - start;
    EXPECT_LT(seconds.count(), 5.0);
}

}  // namespace
