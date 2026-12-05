import SszProofs.X86_64.ssz_decode_value.DecodePubSpan
import SszProofs.X86_64.ssz_decode_value.DecodePubByteListHead

/-! The byte-list passes its read span only when the input covers the complete value. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

set_option maxHeartbeats 2500000 in
theorem byte_span_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (pos : s₂.pos = s₁.pos)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (L₁ : PartLabel e₁ m₁ a u₁ r b s₁ 509) (L₂ : PartLabel e₂ m₂ a u₂ r b s₂ 509) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ 5 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 5 ∧
      PartLabel e₁ m₁ a v₁ r b s₁ (if endAddr m₁ a < s₁.pos + scope m₁ a then 2035 else 529) ∧
      PartLabel e₂ m₂ a v₂ r b s₂ (if endAddr m₁ a < s₁.pos + scope m₁ a then 2035 else 529) ∧
      v₁.mem = u₁.mem ∧ v₂.mem = u₂.mem ∧ v₁.regs.get .rsi = nv s₁.pos ∧ v₂.regs.get .rsi = nv s₂.pos ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  exact part_span_same h₁ h₂ E A (dst := .rax) (d := 0x5e2#64)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      i509_l, i513_l, i517_l, i520_l, i523_l, by rw [offset_eq]; rfl⟩ pos at₁ at₂ L₁ L₂

end Ssz.X86_64.ssz_decode_value.DecodePub
