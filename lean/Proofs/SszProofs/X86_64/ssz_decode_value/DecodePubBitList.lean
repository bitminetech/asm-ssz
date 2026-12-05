import SszProofs.X86_64.ssz_decode_value.DecodePubBitListFinish

/-! The complete bit-list body in measurement mode. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

private theorem bit_list_cases (m₁ : Bytes) (a : Args) : BitListCases m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A mode₁ mode₂ kind span nz at₁ at₂ L₁ L₂ rax₁ rax₂
  by_cases zero : lastB m₁ a s₁ = 0
  · exact bit_list_zero_same h₁ h₂ E A mode₁ mode₂ kind span nz zero at₁ at₂
      (by simpa [zero] using L₁) (by simpa [zero] using L₂)
  · exact bit_list_nonzero_of_store h₁ h₂ E A mode₁ mode₂ kind span nz zero at₁ at₂
      (by simpa [zero] using L₁) (by simpa [zero] using L₂) rax₁ rax₂ (bit_list_store_same m₁ a)

theorem bit_list_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0) (pos : s₂.pos = s₁.pos)
    (kind : (nd m₁ a).kind = kindBitList)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (L₁ : PartLabel e₁ m₁ a u₁ r b s₁ 609) (L₂ : PartLabel e₂ m₂ a u₂ r b s₂ 609) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ :=
  bit_list_of_cases h₁ h₂ E A mode₁ mode₂ pos kind at₁ at₂ L₁ L₂ (bit_list_cases m₁ a)

end Ssz.X86_64.ssz_decode_value.DecodePub
