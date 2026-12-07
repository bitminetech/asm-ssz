import SszProofs.X86_64.ssz_build_proof.Tree4

/-! **The tree loop** (label 36 to label 38): by induction on `T − step`, the loop gives
`treeLoop` (`Reference.BuildProofWalk`) with `sib` the subtree root of the level: `q` and the
nodes written; `tree_run` adds the entry from label 35. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

/-- `treeLoop` over the subtree roots of the level of node `i` in slot `s`. -/
abbrev treeRef (m : Bytes) (a : Args) (i : Nat) (s : SlotRef) (T step q : Nat) (acc : List ByteArray) :
    Nat × List ByteArray :=
  treeLoop (sibRoot m a i s) (index m a) T (refL m a i s).depth step q acc

/-- The step bound of one turn. -/
abbrev turnS (m : Bytes) (a : Args) (i : Nat) : Nat := 36 + subS (levelsOf (descriptorAt m a.type) i)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem tree_loop (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used0 T : Nat} (hP : P ≤ 1)
    (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch) :
    ∀ (k : Nat) {acc : List ByteArray} {step q : Nat} {u : Cpu}, T - step = k →
      At36 e m a P lv w i s used0 acc T step q u →
      ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ (T - step) * turnS m a i + 5 ∧
        At38 e m a P lv w i s (used0 + min T (refL m a i s).depth) (treeRef m a i s T step q acc).2
          (treeRef m a i s T step q acc).1 T v := by
  intro k
  induction k with
  | zero =>
    intro acc step q u hk c
    have sT := c.sT
    have hn : ¬(step < T ∧ step < (refL m a i s).depth) := by omega
    obtain ⟨tr, v, n, p, hn5, a38⟩ := h.tree_exit c hn
    have e1 : treeRef m a i s T step q acc = (q, acc) := by
      unfold treeRef; rw [treeLoop, if_neg hn]
    have e2 : used0 + min T (refL m a i s).depth = used0 + step := by have := c.sD; omega
    rw [e1, e2]
    exact ⟨_, _, _, p, by omega, a38⟩
  | succ k ih =>
    intro acc step q u hk c
    have sT := c.sT
    by_cases hd : step < (refL m a i s).depth
    · have hs : step < T := by omega
      obtain ⟨t1, v1, n1, p1, n1le, c1⟩ := h.tree_turn hb hP hbig c hs hd
      obtain ⟨t2, v2, n2, p2, n2le, a2⟩ := ih (by omega) c1
      have e1 : treeRef m a i s T step q acc = treeRef m a i s T (step + 1) (qNext m a T step q)
          (acc ++ [sibRoot m a i s (sibLo m a i s T step q) ((refL m a i s).depth - (step + 1))]) := by
        unfold treeRef; rw [treeLoop, if_pos ⟨hs, hd⟩]
      rw [e1]
      have e3 : T - step = (T - (step + 1)) + 1 := by omega
      refine ⟨_, _, _, p1.append p2, ?_, a2⟩
      have ts : turnS m a i = 36 + subS (levelsOf (descriptorAt m a.type) i) := rfl
      rw [e3, Nat.succ_mul]; omega
    · have hn : ¬(step < T ∧ step < (refL m a i s).depth) := fun q' => hd q'.2
      obtain ⟨tr, v, n, p, hn5, a38⟩ := h.tree_exit c hn
      have e1 : treeRef m a i s T step q acc = (q, acc) := by
        unfold treeRef; rw [treeLoop, if_neg hn]
      have e2 : used0 + min T (refL m a i s).depth = used0 + step := by have := c.sD; omega
      rw [e1, e2]
      exact ⟨_, _, _, p, by omega, a38⟩

/-- Label 35 to label 38: the whole tree of a level. -/
theorem tree_run (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hP : P ≤ 1) (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 443) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ (dOf m a - used) * turnS m a i + 12 ∧
      At38 e m a P lv w i s (used + min (dOf m a - used) (refL m a i s).depth)
        (treeRef m a i s (dOf m a - used) 0 0 acc).2 (treeRef m a i s (dOf m a - used) 0 0 acc).1
        (dOf m a - used) v := by
  obtain ⟨t1, v1, p1, -, c1⟩ := h.tree_entry hb hbig c rip
  obtain ⟨t2, v2, n2, p2, n2le, a2⟩ := h.tree_loop hb hP hbig _ rfl c1
  exact ⟨_, _, _, p1.append p2, by simp only [Nat.sub_zero] at n2le; omega, a2⟩

end Setup

end Ssz.X86_64.ssz_build_proof
