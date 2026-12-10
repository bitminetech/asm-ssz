import SszProofs.X86_64.ssz_build_proof.PubOut
import SszProofs.X86_64.ssz_build_proof.PubNext
import SszProofs.X86_64.ssz_build_proof.Levels
import SszProofs.X86_64.ssz_build_proof.PubPieces

/-! The tree part of a level for both runs (`Pr.tree_out38`): label 38 to the end of the pass. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- Label 38 to the end of the pass, in both runs. -/
theorem Pr.tree_out38 {P f lv w i used base TD : Nat} {s : SlotRef} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}
    (hP : P ≤ 1) (hb₁ : Big m₁ a) (hb₂ : Big m₂ a)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (sa : Frame.SlotAgree m₁ m₂ a.type i s) (hf : levelsOf (descriptorAt m₁ a.type) i ≤ f)
    (ih : ∀ f', f = f' + 1 → LevelsPair e₁ e₂ m₁ m₂ a P f')
    (hu₁ : At38 e₁ m₁ a P lv w i s (used + min (dOf m₁ a - used) TD)
      (treeRef m₁ a i s base (dOf m₁ a - used) TD 0 0 acc₁).2 (treeRef m₁ a i s base (dOf m₁ a - used) TD 0 0 acc₁).1
      (dOf m₁ a - used) TD base u₁)
    (hu₂ : At38 e₂ m₂ a P lv w i s (used + min (dOf m₁ a - used) TD)
      (treeRef m₁ a i s base (dOf m₁ a - used) TD 0 0 acc₂).2 (treeRef m₁ a i s base (dOf m₁ a - used) TD 0 0 acc₂).1
      (dOf m₁ a - used) TD base u₂)
    (lvb : LvB lv u₁ u₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      OutP e₁ e₂ m₁ m₂ a P acc₁ acc₂ v₁ v₂
        (proofTree (descriptorAt m₁ a.type) m₁ f (refL m₁ a i s) (index m₁ a) (dOf m₁ a - used) base TD) := by
  have hv := pr.h₁.entry.1.1
  have hk := ValueLevelWalk.kind_ne_zero m₁ a.type hv
  have hsp := ValueLevelWalk.spineOk m₁ a.type hv
  have c := hu₁.cr
  have lp := CallSite.Bounds.levelsOf_pos hv c.st.level
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [proofTree_succ]
  generalize hr : treeLoop (subtreeRoot (descriptorAt m₁ a.type) m₁ (valueFuel (descriptorAt m₁ a.type)) (refL m₁ a i s))
    base (index m₁ a) (dOf m₁ a - used) TD 0 0 [] = r
  have er (acc : List ByteArray) : treeRef m₁ a i s base (dOf m₁ a - used) TD 0 0 acc = (r.1, acc ++ r.2) := by
    rw [← hr]
    have := treeLoop_acc (sibRoot m₁ a i s) base (index m₁ a) (dOf m₁ a - used) TD _ 0 0 acc [] rfl
    rw [List.append_nil] at this
    exact this
  rw [er] at hu₁ hu₂
  obtain ⟨v₁, v₂, T1, hcase⟩ := pr.seg38 hb₁ hb₂ sa hbig₁ hbig₂ hu₁ hu₂
  rcases hcase with ⟨hle, c₁, r₁, c₂, r₂⟩ | ⟨hlt, hpk, c₁, r₁, c₂, r₂⟩ | ⟨hlt, hpk, hcnt, c₁, r₁, c₂, r₂⟩ |
    ⟨hlt, ac₁, ac₂, hm, hq', K₁, K₂⟩
  · rw [if_pos hle]
    exact ⟨v₁, v₂, T1, Out.ok' (c₁.at70 r₁), Out.ok' (c₂.at70 r₂), trivial⟩
  · rw [if_neg (by omega), if_pos hpk]
    exact ⟨v₁, v₂, T1, Out.packed c₁.inv (pr.h₁.Cr_at c₁ r₁), Out.packed c₂.inv (pr.h₂.Cr_at c₂ r₂),
      Or.inr (Or.inl ⟨pr.h₁.Cr_at c₁ r₁, pr.h₂.Cr_at c₂ r₂⟩)⟩
  · rw [if_neg (by omega), if_neg hpk, if_pos hcnt]
    exact ⟨v₁, v₂, T1, Out.gap c₁.inv (pr.h₁.Cr_at c₁ r₁), Out.gap c₂.inv (pr.h₂.Cr_at c₂ r₂),
      Or.inr (Or.inr (Or.inl ⟨pr.h₁.Cr_at c₁ r₁, pr.h₂.Cr_at c₂ r₂⟩))⟩
  · have lvY := lvb.keep K₁ K₂
    obtain ⟨k₁, k₂, T2, af₁, af₂⟩ := pr.call_child hb₁ hb₂ sa lvY ac₁ ac₂
    obtain ⟨s₁, s₂, T3, hst⟩ := pr.status hb₁ hb₂ lvY ac₁ ac₂ af₁ af₂
    have hL : Ssz.Contract.L0.LevelOf (descriptorAt m₁ a.type) m₁ i s (refL m₁ a i s) :=
      ⟨c.st.level.1, Or.inl rfl⟩
    have hmo : (refL m₁ a i s).mode ≠ modePacked := ac₁.mode
    have hq : base + r.1 < (refL m₁ a i s).count := ac₁.qlt
    have cg : childGap (descriptorAt m₁ a.type) (levelAt (fun p => v₁.mem.read p) lv) (base + r.1) =
        childGap (descriptorAt m₁ a.type) (refL m₁ a i s) (base + r.1) := childGap_walk _ ac₁.cr.st.level.2 _
    rcases hst with ⟨gt, a₁, rx₁, i₁, a₂, rx₂, i₂⟩ | ⟨gf, af₁', af₂'⟩
    · rw [cg] at gt
      rw [if_neg (by omega), if_neg hmo, if_neg (by omega), if_pos gt]
      exact ⟨s₁, s₂, (T1.append T2).append T3, Out.gap1291 i₁ a₁ rx₁, Out.gap1291 i₂ a₂ rx₂,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨a₁, a₂⟩)))⟩
    · have lvl : levelAt (fun p => v₂.mem.read p) lv = levelAt (fun p => v₁.mem.read p) lv :=
        Frame.levelAt_same (fun j hj => lvY j hj)
      have gf₂ : childGap (descriptorAt m₂ a.type) (levelAt (fun p => v₂.mem.read p) lv) (base + r.1) = false := by
        rw [lvl, Frame.childGap_same pr.descSame]; exact gf
      obtain ⟨n₁, n₂, T4, at₁, at₂, lvN⟩ := pr.next hb₁ hb₂ hbig₁ hbig₂ ac₁ ac₂ af₁' af₂' gf gf₂ sa lvY
      have cs : ChildSlot.childSlot (descriptorAt m₁ a.type) m₁ (levelAt (fun p => v₁.mem.read p) lv) (base + r.1) =
          ChildSlot.childSlot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (base + r.1) :=
        childSlot_walk _ ac₁.cr.st.level.2 _
      dsimp only at at₁ at₂
      rw [cs] at at₁
      have cs₂ : ChildSlot.childSlot (descriptorAt m₂ a.type) m₂ (levelAt (fun p => v₂.mem.read p) lv) (base + r.1) =
          ChildSlot.childSlot (descriptorAt m₂ a.type) m₂ (refL m₂ a i s) (base + r.1) :=
        childSlot_walk _ ac₂.cr.st.level.2 _
      rw [cs₂, pr.refL_same sa] at at₂
      have slotSame : ChildSlot.childSlot (descriptorAt m₂ a.type) m₂ (refL m₁ a i s) (base + r.1) =
          ChildSlot.childSlot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) (base + r.1) :=
        Frame.childSlot_frame sa hL hq
      rw [cg] at gf
      have lt := CallSite.Measure.child_levels_lt m₁ a.type i s (refL m₁ a i s) (base + r.1) hv hL hmo hq gf
      have cl := (ChildPositions.child_slot_any m₁ a.type i s (refL m₁ a i s) (base + r.1) hv hL hmo hq gf).1
      have child := (Frame.child_agree sa hL hmo hq gf).1
      rw [slotSame] at at₂
      obtain ⟨z₁, z₂, T5, out⟩ := ih f' rfl (by omega) child hb₁ hb₂ hP hbig₁ hbig₂ at₁ at₂ lvN
      have ut : dOf m₁ a - (used + min (dOf m₁ a - used) TD) = dOf m₁ a - used - TD := by omega
      rw [ut] at out
      rw [if_neg (by omega), if_neg hmo, if_neg (by omega), if_neg (by rw [gf]; decide),
        ValueLevelWalk.childLevelWalk_eq _ hk hsp, cl]
      exact ⟨z₁, z₂, (((T1.append T2).append T3).append T4).append T5, OutP.map out⟩

end

end Ssz.X86_64.ssz_build_proof
