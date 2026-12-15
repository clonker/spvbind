# Differential fuzzing with spvbind as the oracle

`Guarantees.generate_correct` says that what spvbind prints for a module is exactly what the module's decorations say,
for every scalar of every push constant block. That makes spvbind an oracle for other reflection libraries: generate a
module, ask both where every scalar is, and compare. The subject here is [SPIRV-Reflect](https://github.com/KhronosGroup/SPIRV-Reflect).

## The format

`spvbind --locations module.spv` prints one line per scalar, tab-separated: the variable's id; the struct names, member
indices and member names along the path, each joined with `/`, an array element, matrix column (or row, if RowMajor)
or vector component as `[k]` after its member's name; the byte offset from the start of the block; the scalar as `i`,
`u` or `f` and its width.

```
22	Params	0	count	0	u32
22	Params	1	scale	8	f64
22	Params/Range	2/0	range/lo	16	f32
22	Params/Range	2/1	range/hi	20	f32
```

`reflect_locations.cpp` (and `reflect_dump`, its command line) prints the same from SPIRV-Reflect's
`SpvReflectBlockVariable`s: offsets summed from the relative `offset`s, with its `absolute_offset` checked against the
sum where SPIRV-Reflect fills it in; `numeric`, `array` and the majorness in `decoration_flags` for the components,
elements, columns and rows; `type_description->type_name`. A member of any other kind (a reference, say) prints as
`unsupported`, so that a module spvbind accepts never agrees by accident. Any other library can be a subject by printing
this format.

## Running

Two ways to run it: `differential.py`, a black-box driver that generates modules in Python and runs both tools as
processes, which needs only a C++ compiler for `reflect_dump` (Clang for the sanitizers); and `spvbind_fuzz`,
coverage-guided with FuzzTest, below.

```sh
lake build                                                             # the oracle
cmake -S fuzz -B fuzz/build -DSPVBIND_FUZZ_SANITIZE=ON -DCMAKE_C_COMPILER=clang -DCMAKE_CXX_COMPILER=clang++
cmake --build fuzz/build                                               # reflect_dump, fetching the pinned SPIRV-Reflect
fuzz/differential.py -n 5000                                           # glsl, spirv and mutate modes, alternating
fuzz/differential.py --mode spirv --exotic 0.3 -n 20000 --seed 7       # reproducible
```

`-DSPIRV_REFLECT_SOURCE_DIR=path` uses a checkout instead of fetching, `-DSPIRV_REFLECT_GIT_TAG=` another commit, branch
or tag (`main`, say). Needs `glslc` for the glsl mode, and `spirv-val` and `spirv-dis` to classify and disassemble
findings (both from SPIRV-Tools; skipped if absent).

The default is pinned: SPIRV-Reflect `add6af0` (`main` of 2026-12-04), the revision that
`patches/spirv-reflect-known-bugs.patch` is made against. To move the pin, change the hash in `CMakeLists.txt` and
refresh the patch with it: apply the patch to a clean checkout of the new revision, redo what no longer applies, and
write the `git diff` back under the patch header. Check both from a fresh build directory: an existing one keeps the old
hash in its cache, and given the new one, fails to apply the patch over the old.

The driver works in batches: one `glslc` compiles the GLSL of a batch, which then goes through the tools `-j` modules
at a time (the cores, by default). Results are taken in order, so a `--seed` gives the same modules and findings
whatever `-j` is. A tool run longer than `--timeout` (5 s; the tools take milliseconds) is a hang, and holds up its
batch for that long: against the unpatched SPIRV-Reflect, where about one module in a hundred hangs, most of a run is
spent waiting for those.

## Coverage-guided, with FuzzTest

`spvbind_fuzz` links SPIRV-Reflect and spvbind's compiled Lean code (`Spvbind/Oracle.lean` exports
`spvbind_locations` to C; `oracle.cpp` runs Lean's runtime) into one [FuzzTest](https://github.com/google/fuzztest)
binary. In fuzzing mode both are built with coverage instrumentation and AddressSanitizer, so the fuzzer is guided by
the paths a module takes through either of them, and a crash of SPIRV-Reflect is a sanitizer report.

The oracle there is `spvbind --locations` with one difference: a push constant variable that is not a struct is
rejected, as spvbind's header rejects it, where the command line lists its scalars. Such a module is invalid for Vulkan
(VUID-StandaloneSpirv-PushConstant-06808), and SPIRV-Reflect describes the variable as a block without members, which
the harness prints as `unsupported`, so every one would be a disagreement. `differential.py` runs the command line, and
still reports them as mismatches on invalid SPIR-V.

```sh
lake build                                   # the Lean code, compiled to C under .lake/build/ir
CC=clang CXX=clang++ cmake -S fuzz -B fuzz/build-fuzztest -DCMAKE_BUILD_TYPE=RelWithDebInfo \
    -DSPVBIND_FUZZTEST=ON -DFUZZTEST_FUZZING_MODE=ON      # fetches FuzzTest, Abseil, RE2, GoogleTest; takes a while
cmake --build fuzz/build-fuzztest --target spvbind_fuzz
fuzz/build-fuzztest/spvbind_fuzz                           # unit-test mode: every test for a second
export FUZZTEST_REPRODUCERS_OUT_DIR=fuzz/findings/fuzztest
fuzz/build-fuzztest/spvbind_fuzz --fuzz=Differential.OracleAgreesOnInterfaces --fuzz_for=10m
fuzz/build-fuzztest/spvbind_fuzz --fuzz=Differential.OracleAgreesOnBytes --fuzz_for=10m --corpus_database=fuzz/corpus
```

Two fuzz tests, in `differential_fuzz.cpp`:

- **`Differential.OracleAgreesOnInterfaces`**: a structured domain, an `Interface` of structs whose members are scalars
  or earlier structs with padding gaps, plus flags for the scalar block layout, anonymous blocks, a missing `Block`
  decoration, a second variable, a decoy storage buffer, shuffled names and decorations, and swapped offsets. The
  fuzzer mutates the interface, not the bytes, so every input is a well-formed module and most are valid SPIR-V that
  spvbind accepts; coverage then steers it towards new layouts. About 2,500 modules/s.
- **`Differential.OracleAgreesOnBytes`**: arbitrary bytes, seeded with `examples/params.spv` and the compiled
  `tests/accepted` cases. This is where the malformed modules come from, and where SPIRV-Reflect crashes: FuzzTest
  stops at the first failure, so without `-DSPVBIND_FUZZ_PATCH_SPIRV_REFLECT=ON`, which applies
  `patches/spirv-reflect-known-bugs.patch` (null checks in the cleanup after a failed parse, in `OpSourceContinued` and
  in `GetRefBlkVar`, a depth limit in `ParseType`, member indices checked against the struct, the functions
  `ParseFunctions` and the members `ParseInterfaceVariable` fill checked against the number they allocated,
  `OpFunctionCall` checked for its four words, the member names `ParseDescriptorBlockVariable` reads checked against
  the node that has them, a limit on the steps `FindAccessChainBaseVariable` takes, and a limit of 32 on the array
  dimensions `ParseType` appends, which rejects valid SPIR-V too) to the fetched SPIRV-Reflect, this target finds one
  of the known segfaults within a second and ends; with it, SPIRV-Reflect rejects every module in `reproducers/` that
  crashes or hangs it unpatched. `--time_limit_per_input=10s` turns a hang into a finding too.

  Only a crash, a sanitizer report or the time limit ends a run of this target. What fails the structured target,
  SPIRV-Reflect rejecting a module spvbind accepts, listing other scalars, contradicting its own offsets or alone being
  over the scalar budget, is only recorded here: on arbitrary bytes it almost always means invalid SPIR-V that the two
  read differently (a decoration of an undefined id, a result id defined twice), which only spirv-val can tell apart,
  and the fuzz binary does not run it. The records are grouped: `rejected-result<n>` by SPIRV-Reflect's result code,
  `mismatch-` and `inconsistent-` by the columns that differ between the two outputs and what SPIRV-Reflect printed as
  `unsupported`, if anything (`mismatch-scalar+unsupported-0x00000002`: a scalar it sees as a bool), and
  `over-budget`. The first three modules of a group are saved, as `<group>-<hash>.spv` with both outputs, and all are
  counted; a group past the hundredth is only counted, so a run saves at most 300 modules however long it lasts. The
  counts, and the modules skipped over the budget, go to stderr when the run ends (not when it crashes). A
  disagreement on valid SPIR-V is a finding, so check what was saved:

  ```sh
  for f in fuzz/findings/fuzztest/*.spv; do spirv-val --target-env vulkan1.3 $f &>/dev/null && echo "valid: $f"; done
  ```

  The longest run, against `add6af0` with the patch, lasted the ten minutes it was given: 3,295,219 modules in
  10 min 0.1 s, 5,490 a second, without a crash or a hang. It recorded 18,420 modules in 13 groups, ten of rejections
  and three of disagreements, saved 39 of them, and skipped 144 over the budget. Two of the saved modules are valid
  SPIR-V, both the offset wrap at 2^32 (see the findings below).

  A few hundred bytes can declare an array of a billion floats, and listing its scalars takes minutes and gigabytes
  (`spvbind --locations`: 2.3 s and 2 GB for ten million). So both targets stop at 100,000 scalars a module
  (`kScalarBudget`): spvbind counts them without listing them, SPIRV-Reflect still parses the whole module but stops
  listing, and the module is skipped with a line on stderr. The structured target goes over on 0.065% of the modules
  spvbind accepts. If only SPIRV-Reflect is over, it lists more scalars than spvbind, a disagreement like any other: a
  failure of the structured target, a record of the bytes target. Neither
  `reflect_dump` nor `differential.py` has a budget: the driver reports spvbind running into its `--timeout` on such a
  module as a `spvbind-crash`, after up to tens of gigabytes (23 GB in 4 s for a matrix of 536,870,914 columns).

`Encoder.PlainInterfacesAreAccepted` checks the structured domain's encoder: without the exotic flags, spvbind accepts
every interface. `Oracle.AgreesWithTheExample` checks the oracle on `params.spv`,
`Oracle.RejectsAPushConstantVariableThatIsNotAStruct` its one difference from the command line, and the two `Budget`
tests the scalar budget: that it is exact on both sides, and that a module of 255^4 floats is skipped within a fraction
of a second.

A failing input is written to `fuzz/findings/fuzztest/` (or `SPVBIND_FUZZ_FINDINGS`) as `mismatch-<hash>.spv` with
both outputs, besides FuzzTest's reproducer in `FUZZTEST_REPRODUCERS_OUT_DIR`. A crash leaves no time for that, so a
reproducer is replayed with the module dumped first:

```sh
SPVBIND_FUZZ_DUMP=crash.spv FUZZTEST_REPLAY=<reproducer> fuzz/build-fuzztest/spvbind_fuzz --gtest_filter=Differential.OracleAgreesOnBytes
spirv-val --target-env vulkan1.3 crash.spv; fuzz/build-fuzztest/reflect_dump crash.spv   # the sanitizer report with lines
```

`--corpus_database=<dir>` keeps the corpus between runs; `--jobs=N` runs N processes; `--stack_limit_kb` and
`--rss_limit_mb` bound the code under test. The binary sets `detect_leaks=0` (Lean's runtime never frees its persistent
objects) and `allocator_may_return_null=1` (see `reproducers/README.md`) for AddressSanitizer. FuzzTest's own flags are
in its documentation.

For the whole chain in one process, the Lean side is `oracle.cpp` and the C that Lake wrote to `.lake/build/ir`;
`lake build` must have run, and the Lean toolchain's `libleanshared.so` is linked by path.

## Properties and findings

| Kind                   | Meaning                                                                                      |
|------------------------|----------------------------------------------------------------------------------------------|
| `mismatch`             | spvbind and the subject accept the module and disagree on a scalar                           |
| `reflect-rejects`      | spvbind accepts, the subject rejects                                                         |
| `reflect-crash`        | the subject crashed, timed out, or a sanitizer reported (built with `SPVBIND_FUZZ_SANITIZE`) |
| `reflect-inconsistent` | the subject's absolute offsets are not its relative offsets summed                           |
| `spvbind-crash`        | spvbind exited with anything but 0 or 1: a totality bug                                      |

Each finding is saved once under `findings/<kind>/<valid|invalid>/<hash>/` with the module, its disassembly, the GLSL
if there was one, both outputs, spirv-val's verdict and a `README.txt` with the diff and how the module was made.
`valid` findings are the interesting ones: a disagreement on valid SPIR-V is a bug in the subject, or a gap in
spvbind's `Spec` (which review of `Spec` is for). `invalid` ones are robustness: crashes matter, rejections usually do
not.

When spvbind rejects a module the oracle is silent; the summary tallies why, so that the generators can be aimed at what
spvbind accepts. spvbind rejects more than SPIRV-Reflect does: every member needs an Offset and a name, members must be
in offset order and aligned for C++, only integers, floats, vectors, matrices, arrays and structs are supported (not a
`float16_t`, say), and an ArrayStride or MatrixStride must be at least the element's C++ size and a multiple of its C++
alignment.

## Generators

- **glsl**: a random push constant interface (nested structs, every supported scalar, vectors of them, matrices of
  floats and doubles, row-major in the block, arrays of all of those, explicit offsets with gaps, occasionally a name
  that spvbind must reject) as GLSL, compiled with `glslc --target-env=vulkan1.3`. The realistic input; about 500
  modules/s, with one glslc for a batch (it takes 100 ms to start, and under 1 ms per shader). Arrays of `vec3`,
  matrices with three-component columns (or rows) and arrays of structs with tail padding have padded strides, which
  spvbind accepts, each element a `spvbind::Padded`; about half of the modules have one.
- **spirv**: the same interfaces written word by word, with what glslc never produces: random ids, shuffled names and
  decorations, gaps inside nested structs, the scalar block layout; and with probability `--exotic` each of: huge
  offsets, offsets out of member order, no `Block`, a nameless struct or member, a member without an Offset or with two,
  member names and decorations past the last member, a second push constant variable, a storage buffer of the same
  struct, an unused struct of the same name, a vector in an unused struct, a decoration of an undefined id. These are
  listed in each finding.
- **mutate**: a module that both tools agreed on (or one from `--corpus`), with one to three changes aimed at the
  instructions spvbind reads: an Offset moved, an operand replaced, a bit flipped, an instruction deleted or
  duplicated, a word count or opcode changed, the module truncated, a header word changed.

## Findings so far

The first 4000 modules (seed 42, all three modes, SPIRV-Reflect `563dc9a`): spvbind accepted 2150, SPIRV-Reflect
agreed on all of them but three, all valid SPIR-V with one wrong result (nested absolute offsets wrap at 2^32); and
97 malformed modules made SPIRV-Reflect segfault, in three ways (a struct that contains itself, and two null-pointer
frees in the cleanup after a failed parse). One module of each is kept in [`reproducers/`](reproducers/README.md), which is also the default
corpus of the mutate mode.

The FuzzTest bytes target then found, each within a minute once the previous one was patched: a fourth segfault
(`OpSourceContinued` without an `OpSource`), the unbounded allocation from a member index known from the earlier C++
fuzzing, a hang quadratic in that member index, and a heap buffer overflow writing past the array of functions; all in
`reproducers/`, all on invalid SPIR-V, and all guarded against by the patch.

With matrices, both fuzzers found at once what the earlier C++ fuzzing had seen through the GPU: in an array of
matrices, SPIRV-Reflect reports every column of an element at the element's start, because `ParseType` parses an
array's element type without the member's decorations and so without its `MatrixStride`. This is on valid SPIR-V as
glslc writes it for `mat4 m[2]`; 37 of 270 modules spvbind accepted in one run of the Python driver were affected,
and nothing else was. With the one-line fix, then in the patch and upstream since `d1f2413`, SPIRV-Reflect agrees with spvbind on every accepted module,
and the structured target ran 100,000 modules with vectors, matrices, arrays and structs without a disagreement. It also found something about spvbind: its decoders recursed once per word, which
under AddressSanitizer exceeded FuzzTest's 128 KiB stack limit on a 3 KB module. They now run iteratively, through
`@[csimp]` twins that Lean checks against the originals (`Spvbind/Binary.lean`). The structured target ran 450,000
modules in five minutes without a disagreement.

The bytes target then never lasted more than about half a minute, and one of the stops was the harness: a module of
2.2 KB whose push constant block starts with an array of 855,834,628 floats, which SPIRV-Reflect parsed and
`reflect_locations.cpp` then listed one line at a time. Hence the scalar budget. Past it, against `add6af0` with the
patch, the target stopped six times, after 20 s to 1 min 32 s and 27,000 to 278,000 modules each. Three stops were new
classes, all on invalid SPIR-V: a write through the null block variable that `GetRefBlkVar` returns for an access chain
whose base is not a pointer, a cycle of access chains and loads that `FindAccessChainBaseVariable` follows forever, and
an `OpFunctionCall` of fewer than four words, for which `ParseFunction` allocates too few accessed variables. Two were
guards in the patch that missed a case: a member index on a type that is not a struct, and a base with no node in
`GetRefBlkVar`. `differential.py` had found a fourth class, the null member names. All four are in `reproducers/`, and
the patch guards against them. The sixth stop was a disagreement, not a crash: a push constant variable whose type is
not a struct, invalid for Vulkan but valid SPIR-V 1.4, which spvbind lists as one scalar, or one per component, and
SPIRV-Reflect describes as a block without members, which the harness cannot list. Since then the fuzzers' oracle
rejects it, as spvbind's header does, and the bytes target records disagreements rather than failing on them. The same
day `differential.py` found a heap buffer overflow in `ParseInterfaceVariable`: it allocates an interface variable's
members by its type description, then fills them by the node `FindNode` gives for the type's id, which a duplicate id
makes a bigger struct. It is in `reproducers/` too, and the patch guards against it.

The next run lasted 59.7 s and stopped on a crash that is not only one of invalid SPIR-V. `ParseType` adds a dimension
to the type's `traits.array.dims` and `spec_constant_op_ids`, arrays of 32, for each `OpTypeArray` it descends through
(lines 2063 and 2065 at `add6af0`), and nothing bounds that. The fuzzer made a member's array its own element type
(`%18 = OpTypeArray %18 %17`), which the patch's depth limit stops only after 128 levels, past both arrays and over the
pointers after them, which the cleanup then frees: a SEGV. But GLSL reaches it too: glslc compiles a push constant
member `float a[1][1]…[1]` of 33 or more dimensions, spirv-val accepts the result, and spvbind lists its one float at
offset 0. On glslc's output SPIRV-Reflect writes past both arrays from 33 dimensions on, which
UndefinedBehaviorSanitizer reports, and succeeds up to 69 with a `dims_count` past the end of `dims` (read that far,
the dimensions come to the one element up to 65 and to none from 66; on a module written by hand, to four at 66); at
70 it fails an allocation of 1.6 TB, and from 71 on AddressSanitizer reports a SEGV or a heap buffer overflow
(`reproducers/array_dims_overflow.spv`, with 100). The patch now rejects a 33rd dimension, and so these valid modules
too: the mutate mode of `differential.py`, whose corpus has the reproducer, reports such modules as rejections on valid
SPIR-V. `reflect_locations.cpp` read `dims` as far as `dims_count` said as well; it now reports more than 32 as
SPIRV-Reflect contradicting itself (`!dims`). It also divided by zero where the product of the dimensions wraps in 32
bits (`float a[65536][65537][2]`, valid SPIR-V), which it no longer does.

With that, the bytes target ran its ten minutes. Two of the modules it saved are valid SPIR-V, both
`tests/accepted/arrays.comp` with the ArrayStride of its `uint8_t g[8]` at offset 160 turned into 2^31 + 1 by one bit:
spvbind puts `g[2]` at 4294967458, and the offset that the harness computes from SPIRV-Reflect's 32-bit offset and
stride, in 32 bits as its users would, wraps to 162. It is the wrap at 2^32 of the nested absolute offsets, in an array
element; the spirv mode of `differential.py` finds the same with its huge offsets (`--seed 42 -n 2000`: an array of
`vec4` at offset 4294967264). The other modules saved are invalid SPIR-V: rejections, and disagreements on modules with
an id defined twice, an id used as a type that is not one, or an instruction of an unknown opcode or of the wrong size.
