import SszProofs.X86_64.ssz_build_proof.SpineRight
import SszProofs.Reference.BuildProofWalk
import SszProofs.Reference.ChildMain
import SszProofs.Reference.CallSiteMeasure

/-! **The level induction** of `ssz_build_proof`, for both passes: from label 31 (`At31`) the
pass ends where `proofLevels` (`Reference.BuildProofWalk`) says, on the `Level` of the node
(`refL`, `valueLevel` of node `i` in slot `s`):
- `.ok rest`: label 70 (`At70`) with the nodes `acc ++ rest` (pass 1 writes them);
- `.error c`: the refusal label of `c` (1265, 1272, 1279) with `Inv`.
The induction is on the fuel `f` of `proofLevels` with `levelsOf D i ≤ f`; each child level
has fewer levels (`CallSite.Measure.child_levels_lt`), so `f` never runs out. The child
level of the reference (`childLevelWalk`) is `valueLevel` of the child slot
(`ValueLevelWalk.childLevelWalk_eq`, `ChildMain.child_slot`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

/-! ## Reference facts -/

/-- `treeLoop` from nodes `acc ++ b` gives `acc ++` the nodes from `b`, and the same `q`. -/
theorem treeLoop_acc (sib : Nat → Nat → ByteArray) (base index T TD : Nat) :
    ∀ n step q (acc b : List ByteArray), TD - step = n →
      treeLoop sib base index T TD step q (acc ++ b) =
        ((treeLoop sib base index T TD step q b).1, acc ++ (treeLoop sib base index T TD step q b).2)
  | 0, step, q, acc, b, hn => by
    have hc : ¬(step < T ∧ step < TD) := by omega
    conv_lhs => rw [treeLoop, if_neg hc]
    conv_rhs => rw [treeLoop, if_neg hc]
  | n + 1, step, q, acc, b, hn => by
    by_cases h : step < T ∧ step < TD
    · conv_lhs => rw [treeLoop, if_pos h]
      conv_rhs => rw [treeLoop, if_pos h]
      dsimp only
      rw [List.append_assoc]
      exact treeLoop_acc sib base index T TD n (step + 1) _ acc _ (by omega)
    · conv_lhs => rw [treeLoop, if_neg h]
      conv_rhs => rw [treeLoop, if_neg h]

/-- The child slot reads only the fields that `ssz_child_level` keeps. -/
theorem childSlot_walk (D : Descriptor) {m : Bytes} {W L : Level} (h : Ssz.Contract.L0.WalkOf m W L) (k : Nat) :
    ChildSlot.childSlot D m L k = ChildSlot.childSlot D m W k := by
  rcases h with rfl | ⟨_, _, _, rfl⟩ <;> rfl

theorem childGap_walk (D : Descriptor) {m : Bytes} {W L : Level} (h : Ssz.Contract.L0.WalkOf m W L) (k : Nat) :
    childGap D L k = childGap D W k := by
  rcases h with rfl | ⟨_, _, _, rfl⟩ <;> rfl

/-- `proofTree` at fuel `f + 1`. -/
theorem proofTree_succ (D : Descriptor) (m : Bytes) (f : Nat) (L : Level) (index t base T : Nat) :
    proofTree D m (f + 1) L index t base T =
      if t ≤ T then .ok (treeLoop (subtreeRoot D m (valueFuel D) L) base index t T 0 0 []).2
      else if L.mode = modePacked then .error Status.PATH_INTO_PACKED
      else if L.count ≤ base + (treeLoop (subtreeRoot D m (valueFuel D) L) base index t T 0 0 []).1 then
        .error Status.PATH_INTO_GAP
      else if childGap D L (base + (treeLoop (subtreeRoot D m (valueFuel D) L) base index t T 0 0 []).1) = true then
        .error Status.PATH_INTO_GAP
      else (proofLevels D m f
          (childLevelWalk D m L (base + (treeLoop (subtreeRoot D m (valueFuel D) L) base index t T 0 0 []).1)).1
          index (t - T)).map ((treeLoop (subtreeRoot D m (valueFuel D) L) base index t T 0 0 []).2 ++ ·) := by
  rw [proofTree]

/-! ## The end of a pass -/

/-- The end of a pass from a level with nodes `acc` written so far: label 70 with the nodes,
or a refusal: label 1265, 1272 or 1279 with `Inv`, label 1291 with `SSZ_PATH_INTO_GAP` in RAX (a layout
position with no field), or label 1286 (`SSZ_PATH_PAST_SPINE`). -/
def Out (e : Env) (m : Bytes) (a : Args) (P : Nat) (acc : List ByteArray) (v : Cpu) :
    Except Nat (List ByteArray) → Prop
  | .ok rest => At70 e m a P (acc ++ rest) v
  | .error c => Inv e m a v.mem ∧
      ((c = Status.PATH_INTO_MIXIN ∧ At e 1265 v) ∨ (c = Status.PATH_INTO_PACKED ∧ At e 1272 v) ∨
        (c = Status.PATH_INTO_GAP ∧ At e 1279 v) ∨
        (c = Status.PATH_INTO_GAP ∧ At e 1291 v ∧ (v.regs.get .rax).toNat = Status.PATH_INTO_GAP) ∨
        (c = Status.PATH_PAST_SPINE ∧ At e 1286 v))

section
variable {e : Env} {m : Bytes} {a : Args} {P : Nat} {acc : List ByteArray} {v : Cpu}

theorem Out.map {pre : List ByteArray} {X : Except Nat (List ByteArray)} (h : Out e m a P (acc ++ pre) v X) :
    Out e m a P acc v (X.map (pre ++ ·)) := by
  cases X with
  | ok rest => show At70 e m a P (acc ++ (pre ++ rest)) v; rw [← List.append_assoc]; exact h
  | error c => exact h

theorem Out.cons {x : ByteArray} {X : Except Nat (List ByteArray)} (h : Out e m a P (acc ++ [x]) v X) :
    Out e m a P acc v (X.map (x :: ·)) :=
  Out.map (pre := [x]) h

theorem Out.ok' {rest : List ByteArray} (h : At70 e m a P (acc ++ rest) v) : Out e m a P acc v (.ok rest) := h

theorem Out.mixin (i : Inv e m a v.mem) (h : At e 1265 v) : Out e m a P acc v (.error Status.PATH_INTO_MIXIN) :=
  show Inv e m a v.mem ∧ _ from ⟨i, Or.inl ⟨rfl, h⟩⟩

theorem Out.packed (i : Inv e m a v.mem) (h : At e 1272 v) : Out e m a P acc v (.error Status.PATH_INTO_PACKED) :=
  show Inv e m a v.mem ∧ _ from ⟨i, Or.inr (Or.inl ⟨rfl, h⟩)⟩

theorem Out.gap (i : Inv e m a v.mem) (h : At e 1279 v) : Out e m a P acc v (.error Status.PATH_INTO_GAP) :=
  show Inv e m a v.mem ∧ _ from ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩

theorem Out.gap1291 (i : Inv e m a v.mem) (h : At e 1291 v) (r : (v.regs.get .rax).toNat = Status.PATH_INTO_GAP) :
    Out e m a P acc v (.error Status.PATH_INTO_GAP) :=
  show Inv e m a v.mem ∧ _ from ⟨i, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h, r⟩)))⟩

theorem Out.past (i : Inv e m a v.mem) (h : At e 1286 v) : Out e m a P acc v (.error Status.PATH_PAST_SPINE) :=
  show Inv e m a v.mem ∧ _ from ⟨i, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))⟩

end

/-- The step bound of a spine turn. -/
def spT (m : Bytes) : Nat := 60 + subS 12 + progS 12

/-- The step bound of one level of a pass. -/
def lvS (m : Bytes) (a : Args) : Nat := 300 + 28 * 2 ^ 64 + subS 12 + 2 * progS 12 + dOf m a * spT m + 5 * index m a

/-- The pass from every level of at most `f` nesting levels. -/
def LevelsAt (e : Env) (m : Bytes) (a : Args) (P f : Nat) : Prop :=
  ∀ {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu},
    levelsOf (descriptorAt m a.type) i ≤ f → At31 e m a P lv w i s used acc u →
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ levelsOf (descriptorAt m a.type) i * lvS m a ∧
      Out e m a P acc v (proofLevels (descriptorAt m a.type) m f (refL m a i s) (index m a) (dOf m a - used))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Label 38 to the end of the pass: the tree part of `proofLevels` (`proofTree`). -/
theorem tree_out38 (hb : Big m a) {P f lv w i : Nat} {s : SlotRef} {used base TD : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (hf : levelsOf (descriptorAt m a.type) i ≤ f) (ih : ∀ f', f = f' + 1 → LevelsAt e m a P f')
    (hu : At38 e m a P lv w i s (used + min (dOf m a - used) TD)
      (treeRef m a i s base (dOf m a - used) TD 0 0 acc).2 (treeRef m a i s base (dOf m a - used) TD 0 0 acc).1
      (dOf m a - used) TD base u) :
    ∃ tr v n, BPiece e m a u v tr n ∧
      n ≤ 131 + 14 * 2 ^ 64 + 5 * index m a + (levelsOf (descriptorAt m a.type) i - 1) * lvS m a ∧
      Out e m a P acc v (proofTree (descriptorAt m a.type) m f (refL m a i s) (index m a) (dOf m a - used) base TD) := by
  have hv := h.entry.1.1
  have hk := ValueLevelWalk.kind_ne_zero m a.type hv
  have hsp := ValueLevelWalk.spineOk m a.type hv
  have c := hu.cr
  have lp := CallSite.Bounds.levelsOf_pos hv c.st.level
  have cl64 := count_lt64 c.st
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [proofTree_succ]
  generalize hr : treeLoop (subtreeRoot (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type)) (refL m a i s))
    base (index m a) (dOf m a - used) TD 0 0 [] = r
  have er : treeRef m a i s base (dOf m a - used) TD 0 0 acc = (r.1, acc ++ r.2) := by
    rw [← hr]
    have := treeLoop_acc (sibRoot m a i s) base (index m a) (dOf m a - used) TD _ 0 0 acc [] rfl
    rw [List.append_nil] at this
    exact this
  rw [er] at hu
  obtain ⟨tr1, v1, n1, p1, n1le, hcase⟩ := h.seg38 hb hbig hu
  rcases hcase with ⟨hle, c1, rip1⟩ | ⟨hlt, hpk, c1, rip1⟩ | ⟨hlt, hpk, hcnt, c1, rip1⟩ | ⟨hlt, ac, -⟩
  · rw [if_pos hle]
    exact ⟨_, _, _, p1, by omega, Out.ok' (c1.at70 rip1)⟩
  · rw [if_neg (by omega), if_pos hpk]
    exact ⟨_, _, _, p1, by omega, Out.packed c1.inv (h.Cr_at c1 rip1)⟩
  · rw [if_neg (by omega), if_neg hpk, if_pos hcnt]
    exact ⟨_, _, _, p1, by omega, Out.gap c1.inv (h.Cr_at c1 rip1)⟩
  · obtain ⟨tr2, f2, k2, k2le, p2, af, -⟩ := h.call_child hb v1 ac
    obtain ⟨tr3, v3, p3, hst⟩ := h.seg_status hb ac af
    have hm : (refL m a i s).mode ≠ modePacked := ac.mode
    have hq : base + r.1 < (refL m a i s).count := ac.qlt
    have hL : Ssz.Contract.L0.LevelOf (descriptorAt m a.type) m i s (refL m a i s) := ⟨c.st.level.1, Or.inl rfl⟩
    have cg : childGap (descriptorAt m a.type) (levelAt (fun p => v1.mem.read p) lv) (base + r.1) =
        childGap (descriptorAt m a.type) (refL m a i s) (base + r.1) := childGap_walk _ ac.cr.st.level.2 _
    rcases hst with ⟨gt, a99, rax, inv3⟩ | ⟨gf, af2⟩
    · rw [cg] at gt
      rw [if_neg (by omega), if_neg hm, if_neg (by omega), if_pos gt]
      exact ⟨_, _, _, (p1.append p2).append p3, by omega, Out.gap1291 inv3 a99 rax⟩
    · obtain ⟨tr4, v4, p4, a31⟩ := h.seg_next hb hbig ac af2 gf
      have cs : ChildSlot.childSlot (descriptorAt m a.type) m (levelAt (fun p => v1.mem.read p) lv) (base + r.1) =
          ChildSlot.childSlot (descriptorAt m a.type) m (refL m a i s) (base + r.1) :=
        childSlot_walk _ ac.cr.st.level.2 _
      rw [cs] at a31
      rw [cg] at gf
      have lt := CallSite.Measure.child_levels_lt m a.type i s (refL m a i s) (base + r.1) hv hL hm hq gf
      have cl := (ChildPositions.child_slot_any m a.type i s (refL m a i s) (base + r.1) hv hL hm hq gf).1
      obtain ⟨tr5, v5, n5, p5, n5le, o5⟩ := ih f' rfl (by omega) a31
      rw [if_neg (by omega), if_neg hm, if_neg (by omega), if_neg (by rw [gf]; decide),
        ValueLevelWalk.childLevelWalk_eq _ hk hsp, cl]
      have ut : dOf m a - (used + min (dOf m a - used) TD) =
          dOf m a - used - TD := by omega
      rw [ut] at o5
      refine ⟨_, _, _, (((p1.append p2).append p3).append p4).append p5, ?_, Out.map o5⟩
      have d0 : dOf m a ≠ 0 := by omega
      have i0 : index m a ≠ 0 := by intro h0; apply d0; unfold dOf; rw [h0]; rfl
      have pw : 2 ^ (dOf m a - used) ≤ index m a :=
        Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)) (Nat.log2_self_le i0)
      have cm := Nat.mul_le_mul_right (lvS m a) (show levelsOf (descriptorAt m a.type)
        (ChildSlot.childSlot (descriptorAt m a.type) m (refL m a i s) (base + r.1)).1 ≤
          levelsOf (descriptorAt m a.type) i - 1 by omega)
      omega

end Setup

end Ssz.X86_64.ssz_build_proof
