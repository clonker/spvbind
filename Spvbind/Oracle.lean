import Spvbind.Print

/-!
# The oracle as a C function

For the differential fuzzer in `fuzz/`, which links the compiled Lean code of spvbind into a FuzzTest binary and calls
this instead of running the executable for every input.
-/

namespace Spvbind

open Spec.Cpp (Ty Member)

mutual
/-- How many scalars `Ty.locations` lists for a value of the type, counted without listing them: an array of a
billion floats is one `Ty`, and its locations a billion. -/
def scalarCount : Ty → Nat
  | .scalar _ => 1
  | .array element count => count * scalarCount element
  | .padded element _ => scalarCount element
  | .struct _ members => membersScalarCount members

def membersScalarCount : List Member → Nat
  | [] => 0
  | .mk _ _ type :: members => scalarCount type + membersScalarCount members
end

/-- What `spvbind --locations` prints for the bytes of a module, or `error: ` and the message, which no locations
output starts with (its lines start with a decimal id, or there are none). If the push constant blocks have more than
`budget` scalars, `skip: ` and their number instead of the locations: a module of a few hundred bytes can declare
billions, more than the fuzzer has time and memory to list. Exported to C as
`lean_object* spvbind_locations(lean_object* bytes, uint64_t budget)`, taking the `ByteArray` and returning a
`String`.

One difference from `spvbind --locations`: a push constant variable that is not a struct is rejected, with the
condition and message of `print`, where `printLocations` lists its scalars. Such a module is invalid for Vulkan
(VUID-StandaloneSpirv-PushConstant-06808), and SPIRV-Reflect describes the variable as a block without members, which
the fuzzer's harness cannot list, so every such module would be a disagreement that says nothing about either side. -/
@[export spvbind_locations]
def oracleLocations (bytes : ByteArray) (budget : UInt64) : String :=
  match words bytes >>= generate with
  | .ok blocks =>
    if !blocks.all (fun (_, t) => t matches .struct ..) then "error: a push constant variable is not a struct" else
    let count := blocks.foldl (fun n (_, t) => n + scalarCount t) 0
    if count ≤ budget.toNat then printLocations blocks else s!"skip: {count} scalars, more than {budget}"
  | .error e => "error: " ++ e

end Spvbind
