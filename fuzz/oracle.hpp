// spvbind as a function: the compiled Lean code of the `Spvbind` library, linked in, with its runtime.
#pragma once

#include <cstddef>
#include <cstdint>
#include <string>

namespace spvbind_fuzz {

/// What `spvbind --locations` prints for the bytes of a module, or `error: ` and the message. If the module's push
/// constant blocks have more than `budget` scalars, `skip: ` and their number instead, counted without listing them.
/// One difference from `spvbind --locations`: a push constant variable that is not a struct is an error, as it is for
/// spvbind's header. Such a module is invalid for Vulkan, and SPIRV-Reflect describes the variable as a block without
/// members, which the harness cannot list, so every one would be a disagreement (`Spvbind/Oracle.lean`). Initializes
/// the Lean runtime on first use.
std::string oracleLocations(const void* data, std::size_t size, std::uint64_t budget);

/// Whether `oracleLocations` returned a rejection.
bool oracleRejected(const std::string& output);

/// Whether `oracleLocations` returned the number of scalars instead of the locations, there being more than the budget.
bool oracleSkipped(const std::string& output);

}  // namespace spvbind_fuzz
