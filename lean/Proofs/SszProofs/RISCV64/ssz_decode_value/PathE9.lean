import SszProofs.RISCV64.ssz_decode_value.PathE8

/-! Group E, the write facts of the `PartRef` at label 30 (`PartW`) from the entry and two
open hypotheses:
- `PlaceBase`: in place, the offset base `slot.b` is at most `cursor.next` (the contract
  entry does not state it: finding E1 in the handoff note);
- `NestedPart`: not in place, in write mode, the room holds the 24-byte header and the
  parts start below 2^64 (reference request E-R1). -/

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_decode_value

local notation "ofN" => BitVec.ofNat 64

/-- Finding E1 as a hypothesis: a variable-size value in place has `slot.b ≤ cursor.next`. -/
def PlaceBase : Prop := ∀ C, Good C → (sl C).form = formPlace → (nd C).sszSize = 0 →
  writes C.m C.a = true → (sl C).b ≤ next C.m C.a

/-- Request E-R1 as a hypothesis: a value not in place, write mode, of no container kind. -/
def NestedPart : Prop := ∀ C, Good C → (sl C).form ≠ formPlace → (nd C).kind ≠ kindContainer →
  writes C.m C.a = true → 24 ≤ C.a.room ∧ (sl C).p + (nd C).valueFixed < 2 ^ 64

section
variable {C : Call} (g : Good C)
include g

theorem Good.alignedE (hw : writes C.m C.a = true) :
    ((sl C).form ≠ formPlace → (sl C).p % 8 = 0) ∧
      ((sl C).form = formPlace → (nd C).sszSize = 0 → (sl C).p % 8 = 0 ∧ next C.m C.a % 8 = 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hal, -⟩ := g.ent
  have h := (writeAligned_iff C.m C.a).mp hal hw
  rw [(Good.nodeOfEqE g)] at h
  exact h

theorem Good.fitPE (hw : writes C.m C.a = true) (hp : (sl C).form = formPlace) :
    Fits (slotRef C.m C.a).p (inPlace C.m C.a) := by
  have hwr := Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry C.m C.a g.ent
  obtain ⟨h1, -, -⟩ := (writeRegion_iff C.m C.a).mp hwr hw
  split at h1
  · exact h1.1
  · rename_i h; exact absurd hp h

theorem Good.fitNE (hw : writes C.m C.a = true) (hp : ¬(sl C).form = formPlace) :
    Fits (slotRef C.m C.a).p C.a.room := by
  have hwr := Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry C.m C.a g.ent
  obtain ⟨h1, -, -⟩ := (writeRegion_iff C.m C.a).mp hwr hw
  split at h1
  · rename_i h; exact absurd h hp
  · exact h1

theorem Good.partWE (h30 : Is30 C) (k1 : (nd C).kind ≠ kindContainer) (hB : PlaceBase) (hN : NestedPart) :
    PartW C := by
  intro hw
  obtain ⟨al1, al2⟩ := (Good.alignedE g) hw
  by_cases hp : (sl C).form = formPlace
  · have hs := (Good.size0E g) h30
    have hp' : ¬(sl C).form ≠ formPlace := fun h => h hp
    have e1 : rA C = (sl C).p := by unfold rA; rw [if_neg hp']
    have e2 : bA C = (sl C).b := by unfold bA; rw [if_neg hp']
    have e3 : stA C = st0 C := by unfold stA; rw [if_neg hp']
    have hin : inPlace C.m C.a = 16 := by
      unfold inPlace
      have : ((D C.m C.a).node? (nodeIndex C.m C.a)).getD default = nd C := (Good.nodeOfEqE g)
      rw [this]
      show (if (nd C).sszSize ≠ 0 then (nd C).memSize else 16) = 16
      rw [hs]; rfl
    have f1 := Good.fitPE g hw hp
    rw [hin] at f1
    unfold Fits at f1
    rw [e1, e2, e3]
    refine ⟨(al2 hp hs).1, f1, fun k hk => ?_, hB C g hp hs hw, Ssz.Proofs.Reference.DecodeEntry3.next_lt C.m C.a⟩
    have f1' : (sl C).p + 16 ≤ 2 ^ 64 := f1
    rw [vr_iff]; unfold valueRegion
    rw [if_pos (show (slotRef C.m C.a).form = formPlace from hp), hin]
    left; unfold Within; rw [toNat_ofN_small (by omega)]
    show (slotRef C.m C.a).p ≤ (sl C).p + k ∧ (sl C).p + k < (slotRef C.m C.a).p + 16
    unfold sl; omega
  · have e1 : rA C = (sl C).p + 8 := by unfold rA; rw [if_pos hp]
    have e2 : bA C = (sl C).p := by unfold bA; rw [if_pos hp]
    have e3 : (stA C).next = (sl C).p + (nd C).valueFixed := by unfold stA; rw [if_pos hp]
    obtain ⟨r24, nl⟩ := hN C g hp k1 hw
    have hfit := Good.fitNE g hw hp
    unfold Fits at hfit
    have p8 := al1 hp
    rw [e1, e2, e3]
    refine ⟨by unfold sl at *; omega, by unfold sl at *; omega, fun k hk => ?_, by omega, nl⟩
    rw [vr_iff]; unfold valueRegion
    rw [if_neg (show ¬(slotRef C.m C.a).form = formPlace from hp)]
    unfold Within; rw [toNat_ofN_small (by unfold sl at *; omega)]
    show (slotRef C.m C.a).p ≤ (sl C).p + 8 + k ∧ (sl C).p + 8 + k < (slotRef C.m C.a).p + C.a.room
    unfold sl; omega

omit g in
/-- Finding E1 is now an entry conjunct (`slot.b ≤ slot.p` in place, variable size). -/
theorem placeBase_of : PlaceBase := by
  intro C g hp hs _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hpn, -, -, -, -, -, -, -, -, -, -, hbp, -⟩ := g.ent
  have e : ((D C.m C.a).node? (nodeIndex C.m C.a)).getD default = nd C := Good.nodeOfEqE g
  have e' : nodeOf C.m C.a = nd C := Good.nodeOfEqE g
  have h1 := hpn hp (by rw [e]; exact hs)
  have h2 := hbp hp (by rw [e']; exact hs)
  show (slotRef C.m C.a).b ≤ next C.m C.a
  omega

end

/-- **Group E** from the two continuations still open (`EFix`, `ETab`) and the two
hypotheses of the `PartRef` facts. -/
theorem groupE_of2 (hB : PlaceBase) (hN : NestedPart) (HF : ∀ C, Good C → Is30 C → EFix C)
    (HT : ∀ C, Good C → Is30 C → ETab C) : GroupEP := by
  exact groupE_of (fun C g h k1 => e55 g ((Good.partWE g) h k1 hB hN)) HF HT

end Ssz.RISCV64.ssz_decode_value.PathE

namespace Ssz.RISCV64.ssz_decode_value.PathE

/-- **Group E** with `PlaceBase` from the entry. -/
theorem groupE_of3 (hN : NestedPart) (HF : ∀ C, Good C → Is30 C → EFix C)
    (HT : ∀ C, Good C → Is30 C → ETab C) : GroupEP :=
  groupE_of2 placeBase_of hN HF HT

end Ssz.RISCV64.ssz_decode_value.PathE
