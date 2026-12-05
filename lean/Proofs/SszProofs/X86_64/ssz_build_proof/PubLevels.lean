import SszProofs.X86_64.ssz_build_proof.PubTrace
import SszProofs.X86_64.ssz_build_proof.PubLoop
import SszProofs.X86_64.ssz_build_proof.PubCallC
import SszProofs.X86_64.ssz_build_proof.PubNext
import SszProofs.X86_64.ssz_build_proof.Levels2
import SszProofs.Reference.FrameProof

/-! The two runs of the proof-building pass preserve the public level state at
each iteration and follow the same tree and mixin branches. -/
namespace Ssz.X86_64.ssz_build_proof

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

theorem Pr.tree_out {P f lv w i used : Nat} {s : SlotRef} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}
    (hP : P ≤ 1) (hb₁ : Big m₁ a) (hb₂ : Big m₂ a)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (sa : Frame.SlotAgree m₁ m₂ a.type i s) (hf : levelsOf (descriptorAt m₁ a.type) i ≤ f)
    (ih : ∀ f', f = f' + 1 → LevelsPair e₁ e₂ m₁ m₂ a P f')
    (c₁ : Cr e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Cr e₂ m₂ a P lv w i s used acc₂ u₂)
    (lvb : LvB lv u₁ u₂) (rip₁ : u₁.rip = pcAt e₁.link 443) (rip₂ : u₂.rip = pcAt e₂.link 443) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      Out e₁ m₁ a P acc₁ v₁
        (BuildProofWalk.treePart (descriptorAt m₁ a.type) m₁ f (refL m₁ a i s) (index m₁ a) (dOf m₁ a - used)) ∧
      Out e₂ m₂ a P acc₂ v₂
        (BuildProofWalk.treePart (descriptorAt m₁ a.type) m₁ f (refL m₁ a i s) (index m₁ a) (dOf m₁ a - used)) := by
  have hv := pr.h₁.entry.1.1
  have initial : Ssz.Contract.L0.LevelOf (descriptorAt m₁ a.type) m₁ i s (refL m₁ a i s) :=
    ⟨c₁.st.level.1, Or.inl rfl⟩
  have lp := CallSite.Bounds.levelsOf_pos hv c₁.st.level
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [treePart_succ]
  obtain ⟨x₁, x₂, tree, a₁, a₂, lvX⟩ := pr.tree_run hb₁ hb₂ hP hbig₁ hbig₂ sa c₁ c₂ lvb rip₁ rip₂
  generalize hTree : treeLoop (sibRoot m₁ a i s) (index m₁ a) (dOf m₁ a - used)
    (refL m₁ a i s).depth 0 0 [] = nodes
  have acc (xs : List ByteArray) : treeRef m₁ a i s (dOf m₁ a - used) 0 0 xs = (nodes.1, xs ++ nodes.2) := by
    rw [← hTree]
    have eq := treeLoop_acc (sibRoot m₁ a i s) (index m₁ a) (dOf m₁ a - used) (refL m₁ a i s).depth
      _ 0 0 xs [] rfl
    rw [List.append_nil] at eq
    exact eq
  rw [acc acc₁] at a₁
  rw [acc acc₂] at a₂
  obtain ⟨y₁, y₂, tail, cases⟩ := pr.seg38 hb₁ hb₂ sa hbig₁ hbig₂ a₁ a₂
  rcases cases with ⟨leDepth, s₁, pc₁, s₂, pc₂⟩ | ⟨ltDepth, packed, s₁, pc₁, s₂, pc₂⟩ |
    ⟨ltDepth, packed, count, s₁, pc₁, s₂, pc₂⟩ | ⟨ltDepth, call₁, call₂, packed, count, keep₁, keep₂⟩
  · rw [ite_eq_left leDepth]
    exact ⟨y₁, y₂, tree.append tail, Out.ok' (s₁.at70 pc₁), Out.ok' (s₂.at70 pc₂)⟩
  · rw [ite_eq_right (by omega), ite_eq_left packed]
    exact ⟨y₁, y₂, tree.append tail, Out.packed s₁.inv (pr.h₁.Cr_at s₁ pc₁),
      Out.packed s₂.inv (pr.h₂.Cr_at s₂ pc₂)⟩
  · rw [ite_eq_right (by omega), ite_eq_right packed, ite_eq_left count]
    exact ⟨y₁, y₂, tree.append tail, Out.gap s₁.inv (pr.h₁.Cr_at s₁ pc₁),
      Out.gap s₂.inv (pr.h₂.Cr_at s₂ pc₂)⟩
  · have lvY := lvX.keep keep₁ keep₂
    obtain ⟨k₁, k₂, call, after₁, after₂⟩ := pr.call_child hb₁ hb₂ sa lvY call₁ call₂
    obtain ⟨n₁, n₂, next, at₁, at₂, lvN⟩ := pr.next hb₁ hb₂ hbig₁ hbig₂ call₁ call₂ after₁ after₂ sa lvY
    have hq : nodes.1 < (refL m₁ a i s).count := by omega
    rw [childSlot_walk _ call₁.cr.st.level.2] at at₁
    rw [childSlot_walk _ call₂.cr.st.level.2] at at₂
    have slotSame : ChildSlot.childSlot (descriptorAt m₂ a.type) m₂
        (valueLevel (descriptorAt m₂ a.type) m₂ i s) nodes.1 =
        ChildSlot.childSlot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) nodes.1 := by
      change ChildSlot.childSlot (descriptorAt m₂ a.type) m₂ (refL m₂ a i s) nodes.1 = _
      rw [pr.refL_same sa]
      exact Frame.childSlot_frame sa initial hq
    simp only [Prod.fst, Prod.snd, slotSame] at at₂
    have lt := CallSite.Measure.child_levels_lt m₁ a.type i s (refL m₁ a i s) nodes.1 hv initial packed hq
    have cl := (ChildMain.child_slot m₁ a.type i s (refL m₁ a i s) nodes.1 hv initial packed hq).1
    have child := (Frame.child_agree sa initial packed hq).1
    obtain ⟨z₁, z₂, recurse, out₁, out₂⟩ :=
      ih f' rfl (by omega) child hb₁ hb₂ hP hbig₁ hbig₂ at₁ at₂ lvN
    have remaining : dOf m₁ a - (used + min (dOf m₁ a - used) (refL m₁ a i s).depth) =
        dOf m₁ a - used - (refL m₁ a i s).depth := by omega
    rw [remaining] at out₁ out₂
    rw [ite_eq_right (by omega), ite_eq_right packed, ite_eq_right count,
      ValueLevelWalk.childLevelWalk_eq _ (ValueLevelWalk.kind_ne_zero m₁ a.type hv), cl]
    exact ⟨z₁, z₂, (((tree.append tail).append call).append next).append recurse, Out.map out₁, Out.map out₂⟩

theorem Pr.level_step {P f : Nat} (ih : ∀ f', f = f' + 1 → LevelsPair e₁ e₂ m₁ m₂ a P f') :
    LevelsPair e₁ e₂ m₁ m₂ a P f := by
  intro lv w i s used acc₁ acc₂ u₁ u₂ hf sa hb₁ hb₂ pass hbig₁ hbig₂ entry₁ entry₂ lvEntry
  rw [BuildProofWalk.proofLevels_unfold]
  obtain ⟨v₁, v₂, before, c₁, c₂, lv, branches⟩ := pr.seg31 sa entry₁ entry₂ lvEntry
  rcases branches with ⟨done, pc₁, pc₂⟩ | ⟨active, mixin, pc₁, pc₂⟩ | ⟨active, mixin, pc₁, pc₂, rcx₁, rcx₂⟩
  · rw [ite_eq_left (show dOf m₁ a - used = 0 by omega)]
    exact ⟨v₁, v₂, before, Out.ok' (by simpa only [List.append_nil] using c₁.at70 pc₁),
      Out.ok' (by simpa only [List.append_nil] using c₂.at70 pc₂)⟩
  · rw [ite_eq_right (show dOf m₁ a - used ≠ 0 by omega), ite_eq_right (not_not_intro mixin)]
    obtain ⟨z₁, z₂, tree, out₁, out₂⟩ := pr.tree_out pass hb₁ hb₂ hbig₁ hbig₂ sa hf ih c₁ c₂ lv pc₁ pc₂
    exact ⟨z₁, z₂, before.append tree, out₁, out₂⟩
  · rw [ite_eq_right (show dOf m₁ a - used ≠ 0 by omega), ite_eq_left mixin]
    obtain ⟨w₁, w₂, head, h₁, h₂, p₁, p₂, arg₁, arg₂, lvH⟩ :=
      pr.mix_head c₁ c₂ lv pc₁ pc₂ rcx₁ rcx₂ active
    obtain ⟨x₁, x₂, test, t₁, t₂, bit, lvT⟩ := pr.mix_test h₁ h₂ lvH p₁ p₂ arg₁ arg₂
    let combined := (before.append head).append test
    rcases bit with ⟨left, pc₁, pc₂⟩ | ⟨right, pc₁, pc₂⟩
    · rw [ite_eq_right (by omega), show dOf m₁ a - used - 1 = dOf m₁ a - (used + 1) by omega]
      obtain ⟨y₁, y₂, piece, pc₁, pc₂, l₁, l₂, lvL⟩ :=
        pr.mix_left hb₁ hb₂ pass hbig₁ hbig₂ t₁ t₂ lvT pc₁ pc₂
      rw [pr.refL_same sa] at l₂
      obtain ⟨z₁, z₂, tree, out₁, out₂⟩ := pr.tree_out pass hb₁ hb₂ hbig₁ hbig₂ sa hf ih l₁ l₂ lvL pc₁ pc₂
      exact ⟨z₁, z₂, (combined.append piece).append tree, Out.cons out₁, Out.cons out₂⟩
    · rw [ite_eq_left right]
      obtain ⟨y₁, y₂, piece, exits⟩ := pr.mix_right hb₁ hb₂ pass hbig₁ hbig₂ sa t₁ t₂ lvT pc₁ pc₂
      rcases exits with ⟨remaining, out₁, inv₁, out₂, inv₂⟩ |
        ⟨remaining, rfl, out₁, out₂⟩ | ⟨remaining, rfl, call₁, call₂, lv⟩
      · rw [ite_eq_left remaining]
        exact ⟨y₁, y₂, combined.append piece, Out.mixin inv₁ out₁, Out.mixin inv₂ out₂⟩
      · rw [ite_eq_right (not_not_intro remaining)]
        exact ⟨y₁, y₂, combined.append piece,
          Out.ok' ⟨out₁.live, out₁.df, out₁.rip, out₁.rsp, out₁.rbx, out₁.rbp, out₁.r15, out₁.inv, out₁.pass, out₁.head,
            fun h => absurd h (by decide)⟩,
          Out.ok' ⟨out₂.live, out₂.df, out₂.rip, out₂.rsp, out₂.rbx, out₂.rbp, out₂.r15, out₂.inv, out₂.pass, out₂.head,
            fun h => absurd h (by decide)⟩⟩
      · rw [ite_eq_right (not_not_intro remaining)]
        obtain ⟨z₁, z₂, call, out₁, out₂⟩ := pr.mix_call hb₁ hb₂ sa lv call₁ call₂
        exact ⟨z₁, z₂, (combined.append piece).append call, Out.ok' out₁, Out.ok' out₂⟩

theorem Pr.levels (P f : Nat) : LevelsPair e₁ e₂ m₁ m₂ a P f := by
  induction f with
  | zero => exact pr.level_step (fun f' h => absurd h (by omega))
  | succ f ih => exact pr.level_step (fun f' h => Nat.succ.inj h ▸ ih)

end

theorem publicTrace : spec.PublicTrace machine :=
  publicTrace_of_levels fun pr => pr.levels

end Ssz.X86_64.ssz_build_proof
