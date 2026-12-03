import SszReference.Contract.Common
import SszReference.Layout.Value

/-!
Entry conditions shared by the L2 functions that take a `TypeDescriptor`, a
`Value` and a `Scratch`.
-/
namespace Ssz.Contract.L2

open Crypto.Baseline Ssz.Layout EthLib.Serialization.Ssz

/-- The descriptor is valid and `value` holds a valid `Value` of its root type. -/
def TypedValue (m : Memory) (type value : Nat) : Prop :=
  DescriptorValid m type ∧ ∃ v, ValueValid m type value v

/-- The EthLib type and value at entry, when both are valid. -/
def typedValue (m : Memory) (type value : Nat) : Option (Desc × Value) := do
  let desc ← (descriptorAt m type).rootDesc
  let v ← valueOf m type value
  pure (desc, v)

/-- serialization.md, Caller must: "Pass a value whose encoding is shorter than 2^32
bytes." For a valid value EthLib's `serialize` refuses only an encoding of 2^32 bytes
or more (`offsetOverflow`), so the condition is that it gives an encoding. -/
def EncodingFits (m : Memory) (type value : Nat) : Prop :=
  ∃ desc v bytes, typedValue m type value = some (desc, v) ∧
    EthLib.Serialization.Ssz.serialize desc v = .ok bytes ∧ bytes.size < 2 ^ 32

/-- serialization.md, Limits: the `scratch` bytes of the root `TypeNode`. -/
def scratchNeed (m : Memory) (type : Nat) : Nat := (rootNode m type).scratch

def scratchBytes (m : Memory) (scratch : Nat) (p : Address) : Prop :=
  Within scratch (scratchSize m scratch) p

/-- A writable buffer `[w, w + n)` apart from the descriptor and from the value. -/
def ApartFromInputs (m : Memory) (type value w n : Nat) : Prop :=
  Apart w n type (descriptorAt m type).size ∧ ∀ p : Address, valueBytes m type value p → ¬Within w n p

/-- Stack frames of the L2 entries (docs/reference, Limits), callees included. -/
def hashTreeRootStack : Isa → Nat
  | .x86_64 => 4256
  | .arm64 => 4960
  | .riscv64 => 5024

def buildProofStack : Isa → Nat
  | .x86_64 => 4240
  | .arm64 => 4880
  | .riscv64 => 4944

def serializeStack : Isa → Nat
  | .x86_64 => 1840
  | .arm64 => 1872
  | .riscv64 => 1872

def deserializeStack : Isa → Nat
  | .x86_64 => 4000
  | .arm64 => 4384
  | .riscv64 => 4384

end Ssz.Contract.L2
