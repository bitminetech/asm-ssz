import SszProofs.ARM64.ssz_decode_value.PubAPairLeaf

/-!
**Piece `PathAP`** of the public trace of `ssz_decode_value` on ARM64: the dispatch at 5276 and the
fixed size leaf (label 10), for two runs of a `Pr` pair.

`pathAP (R : RefAgreeP) (T2 : TailErrA) : PathAP`. The dispatch of both runs is decided by
`slot.form`, `ssz_size` and `kind`, equal in both memories by `R`; both runs take the same
stretch (`dp_*`, `dn_*`, the events named in `PubADisp`), then continue at label 20, 30 or 40
(`J20P`, `J30P`, `J40P`), at the leaf (`pair5336`) which ends at 7052 (`J288P`) or at label 280
(`T2`, the refusals of the leaf have no step count in `TailErrA`).
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At)
open Ssz.Reference (DState DecChild decStep decFinish decLeaf nodeRec)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The registers of a part at 5276. -/
theorem At5276.partRegs {e : Env} {m : Bytes} {u : State} {evs : List Event} (h : At5276 e m a u evs) :
    PartRegs m a u (slotRef m a).p (slotRef m a).b := ⟨h.x22, h.x23, h.x24, h.x25⟩

/-- The dispatch with a place slot, in both runs. -/
theorem pairPlace (T2 : TailErrA) (j20 : J20P e₁ e₂ m₁ m₂ a) (j30 : J30P e₁ e₂ m₁ m₂ a)
    (j40 : J40P e₁ e₂ m₁ m₂ a) (j288 : J288P e₁ e₂ m₁ m₂ a) (pr : Pr e₁ e₂ m₁ m₂ a) (ra : RefAgree m₁ m₂ a)
    {u₁ u₂ : State} {evs₁ evs₂ : List Event} (h₁ : At5276 e₁ m₁ a u₁ evs₁) (h₂ : At5276 e₂ m₂ a u₂ evs₂)
    (hpl : (slotRef m₁ a).form = Ssz.Layout.formPlace) : RestTwo e₁ e₂ u₁ u₂ := by
  have hpl₂ : (slotRef m₂ a).form = Ssz.Layout.formPlace := by rw [ra.slot]; exact hpl
  by_cases hz : (nd m₁ a).sszSize = 0
  · have hz₂ : (nd m₂ a).sszSize = 0 := by rw [ra.nd]; exact hz
    obtain ⟨v₁, s₁, k₁⟩ := dp_place30 pr.he₁ pr.A₁ h₁.core h₁.pc h₁.partRegs h₁.x9 h₁.cur hpl hz
    obtain ⟨v₂, s₂, k₂⟩ := dp_place30 pr.he₂ pr.A₂ h₂.core h₂.pc h₂.partRegs h₂.x9 h₂.cur hpl₂ hz₂
    have two := pr.two s₁ s₂ (by rw [pr.base, T0sp pr])
    exact two.rest (j30 v₁ _ v₂ _ (slotRef m₁ a).p (slotRef m₁ a).b (st0 m₁ a)
      (partAt_p30 hpl hz rfl rfl rfl) (partAt_p30 hpl₂ hz₂ (by rw [ra.slot]) (by rw [ra.slot])
        (st0_agree ra hpl).symm)
      k₁ (k₂.cast (by rw [ra.slot]) (by rw [ra.slot]) (st0_agree ra hpl)))
  · have hz₂ : (nd m₂ a).sszSize ≠ 0 := by rw [ra.nd]; exact hz
    by_cases hk9 : (nd m₁ a).kind = Ssz.Layout.kindContainer
    · have hk9₂ : (nd m₂ a).kind = Ssz.Layout.kindContainer := by rw [ra.nd]; exact hk9
      obtain ⟨v₁, s₁, k₁⟩ := dp_place40 pr.he₁ pr.A₁ h₁.core h₁.pc h₁.partRegs h₁.x9 h₁.cur hpl hz hk9
      obtain ⟨v₂, s₂, k₂⟩ := dp_place40 pr.he₂ pr.A₂ h₂.core h₂.pc h₂.partRegs h₂.x9 h₂.cur hpl₂ hz₂ hk9₂
      have two := pr.two s₁ s₂ (by rw [pr.base, T0sp pr])
      exact two.rest (j40 v₁ _ v₂ _ (slotRef m₁ a).p (st0 m₁ a)
        (fieldsAt_p40 hpl hz hk9 rfl rfl) (fieldsAt_p40 hpl₂ hz₂ hk9₂ (by rw [ra.slot]) (st0_agree ra hpl).symm)
        k₁ (k₂.cast (by rw [ra.slot]) (st0_agree ra hpl)))
    · have hk9₂ : (nd m₂ a).kind ≠ Ssz.Layout.kindContainer := by rw [ra.nd]; exact hk9
      by_cases hk7 : (nd m₁ a).kind = Ssz.Layout.kindVector
      · have hk7₂ : (nd m₂ a).kind = Ssz.Layout.kindVector := by rw [ra.nd]; exact hk7
        obtain ⟨v₁, s₁, k₁⟩ := dp_place20 pr.he₁ pr.A₁ h₁.core h₁.pc h₁.partRegs h₁.x9 h₁.cur hpl hz hk9 hk7
        obtain ⟨v₂, s₂, k₂⟩ := dp_place20 pr.he₂ pr.A₂ h₂.core h₂.pc h₂.partRegs h₂.x9 h₂.cur hpl₂ hz₂ hk9₂ hk7₂
        have two := pr.two s₁ s₂ (by rw [pr.base, T0sp pr])
        exact two.rest (j20 hpl hz hk7 v₁ _ v₂ _ k₁.at20 k₂.at20)
      · have hk7₂ : (nd m₂ a).kind ≠ Ssz.Layout.kindVector := by rw [ra.nd]; exact hk7
        obtain ⟨v₁, s₁, k₁⟩ := dp_leaf pr.he₁ pr.A₁ h₁.core h₁.pc h₁.partRegs h₁.x9 h₁.cur hpl hz hk9 hk7
        obtain ⟨v₂, s₂, k₂⟩ := dp_leaf pr.he₂ pr.A₂ h₂.core h₂.pc h₂.partRegs h₂.x9 h₂.cur hpl₂ hz₂ hk9₂ hk7₂
        have two := pr.two s₁ s₂ (by rw [pr.base, T0sp pr])
        exact two.rest (pair5336 T2 j288 pr ra ⟨hpl, hz, hk9, hk7⟩ k₁ k₂)

/-- The dispatch with a nested or top slot, in both runs. -/
theorem pairNested (j30 : J30P e₁ e₂ m₁ m₂ a) (j40 : J40P e₁ e₂ m₁ m₂ a) (pr : Pr e₁ e₂ m₁ m₂ a)
    (ra : RefAgree m₁ m₂ a) {u₁ u₂ : State} {evs₁ evs₂ : List Event} (h₁ : At5276 e₁ m₁ a u₁ evs₁)
    (h₂ : At5276 e₂ m₂ a u₂ evs₂) (hpl : (slotRef m₁ a).form ≠ Ssz.Layout.formPlace) : RestTwo e₁ e₂ u₁ u₂ := by
  have hpl₂ : (slotRef m₂ a).form ≠ Ssz.Layout.formPlace := by rw [ra.slot]; exact hpl
  by_cases hk9 : (nd m₁ a).kind = Ssz.Layout.kindContainer
  · have hk9₂ : (nd m₂ a).kind = Ssz.Layout.kindContainer := by rw [ra.nd]; exact hk9
    obtain ⟨v₁, s₁, k₁⟩ := dn_40 pr.he₁ pr.A₁ h₁.core h₁.pc h₁.partRegs h₁.x9 h₁.cur hpl hk9
    obtain ⟨v₂, s₂, k₂⟩ := dn_40 pr.he₂ pr.A₂ h₂.core h₂.pc h₂.partRegs h₂.x9 h₂.cur hpl₂ hk9₂
    have two := pr.two s₁ s₂ (by rw [pr.base, T0sp pr])
    exact two.rest (j40 v₁ _ v₂ _ (slotRef m₁ a).p (nst m₁ a)
      (fieldsAt_n40 hpl hk9 rfl rfl) (fieldsAt_n40 hpl₂ hk9₂ (by rw [ra.slot]) (nst_agree ra).symm)
      k₁ (k₂.cast (by rw [ra.slot]) (nst_agree ra)))
  · have hk9₂ : (nd m₂ a).kind ≠ Ssz.Layout.kindContainer := by rw [ra.nd]; exact hk9
    obtain ⟨v₁, s₁, k₁⟩ := dn_30 pr.he₁ pr.A₁ h₁.core h₁.pc h₁.partRegs h₁.x9 h₁.cur hpl hk9
    obtain ⟨v₂, s₂, k₂⟩ := dn_30 pr.he₂ pr.A₂ h₂.core h₂.pc h₂.partRegs h₂.x9 h₂.cur hpl₂ hk9₂
    have two := pr.two s₁ s₂ (by rw [pr.base, T0sp pr])
    exact two.rest (j30 v₁ _ v₂ _ ((slotRef m₁ a).p + 8) (slotRef m₁ a).p (nst m₁ a)
      (partAt_n30 hpl hk9 rfl rfl rfl) (partAt_n30 hpl₂ hk9₂ (by rw [ra.slot]) (by rw [ra.slot]) (nst_agree ra).symm)
      k₁ (k₂.cast (by rw [ra.slot]) (by rw [ra.slot]) (nst_agree ra)))

end

/-- **`PathAP`**: the dispatch at 5276 and the fixed size leaf, for two runs. Takes the reference
agreement `R` (piece `RefAgreeP`) and the refusal end `T2` without the step count (`TailErrA`). -/
theorem pathAP (R : RefAgreeP) (T2 : TailErrA) : PathAP := by
  intro e₁ e₂ m₁ m₂ a pr j20 j30 j40 j288 u₁ evs₁ u₂ evs₂ h₁ h₂
  have ra := R pr
  by_cases hpl : (slotRef m₁ a).form = Ssz.Layout.formPlace
  · exact pairPlace T2 j20 j30 j40 j288 pr ra h₁ h₂ hpl
  · exact pairNested j30 j40 pr ra h₁ h₂ hpl

end Ssz.ARM64.ssz_decode_value.Pub
