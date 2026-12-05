import SszReference.Contract.ssz_decode_value
import SszReference.Reference.DecodeValue

/-! Hypotheses of the `ssz_deserialize` proof about its callee that the decode contract does not
state yet.

`DecodePaddingKept`: a decode call in write mode (`ctx.write = 1`) that accepts leaves every
byte of its value region that the reference does not store to as it was. `ssz_deserialize`
zeroes the padding before the call and needs the call to keep it zero; the decode contract's
`result` fixes only the bytes the reference stores (`HoldsWritten`). A reference agent is
settling the contract change; until it lands this is a named hypothesis, not proved from the
decode internals. -/
namespace Ssz.X86_64.ssz_deserialize
open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract

/-- The write `w` (an image at its start address) stores the byte at `p`. -/
def StoredBy (w : Nat × Image) (p : Nat) : Prop :=
  w.1 ≤ p ∧ p < w.1 + w.2.size ∧ w.2.written[p - w.1]?.getD false = true

/-- A write mode decode keeps the bytes of its value region that the reference does not store to. -/
def DecodePaddingKept : Prop :=
  ∀ (m : Memory) (a : DecodeValue.Args) (status : Nat) (m' : Memory) (r : Decoded),
    DecodeValue.entry m a → DecodeValue.writes m a = true → DecodeValue.result m a status m' →
    DecodeValue.reference m a = .ok r →
    ∀ p : Nat, DecodeValue.valueRegion m a p → (∀ w ∈ r.writes, ¬StoredBy w p) → byteAt m' p = byteAt m p

end Ssz.X86_64.ssz_deserialize
