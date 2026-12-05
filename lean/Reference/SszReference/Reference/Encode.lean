import SszReference.Reference.Codec
import SszReference.Contract.L0

/-!
Local reference of the L0 helper `ssz_encode_value`, written from its
requirements (serialization.md): it appends the SSZ encoding of the value in
a slot. The encoding is v0.1.0 `serialize` (`Reference.serialize`) of the
node's EthLib type and the slot's EthLib value, or its refusal `RANGE`.
-/
namespace Ssz.Reference

open Crypto.Baseline Ssz.Layout EthLib.Serialization.Ssz

/-- The encoding of the value of node `i` in slot `s`. -/
def encodeValue (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) : Except Nat ByteArray :=
  match D.descOf i, Contract.L0.slotValue D m i s with
  | some d, some v => serialize d v
  | _, _ => .error noCode

/-- At the root node and the caller's value, the helper's encoding is the
encoding of `ssz_serialize`: the L2 reference composes from the L0 one. -/
theorem encodeValue_root (D : Descriptor) (m : Memory) (s : SlotRef) (d : Desc) (v : Value)
    (hd : D.rootDesc = some d) (hv : Contract.L0.slotValue D m D.root s = some v) :
    encodeValue D m D.root s = serialize d v := by
  unfold encodeValue
  have : D.descOf D.root = some d := hd
  rw [this, hv]

end Ssz.Reference
