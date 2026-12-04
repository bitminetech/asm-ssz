import SszProofs.RISCV64.ssz_subtree_root.Main

/-! The joint induction of the three recursive Merkle helpers on RISC-V at tight stack bounds.

`MerkleRec.Joint` asks for the stack bound `rootStack l = 368 l + 576` at `ssz_level_root`. The
deepest call of the last level is `ssz_subtree_root` → `ssz_hash_pair` (128 + 576 bytes) below
`ssz_level_root` (144 bytes), so `368 l + 480` bytes are enough (`rootT`). `ssz_hash_tree_root`
calls `ssz_level_root` with `5024 − 128 = 4896 = rootT 12` bytes, below `rootStack 12 = 4992`;
this file re-runs the induction at the tight bounds:

- `rootT l = 368 l + 480`, `subT l = rootT l − 144`, `leafT l = subT l − 128`;
- `subStepT`: the step of `ssz_subtree_root` at `subT` (the proof of `MerkleRec.subStep`, which
  uses only `128 + 576 ≤ b`);
- `JointT n`, `jointT_succ`, `jointT_all`, `rootT_equal`. -/

namespace Ssz.RISCV64.ssz_hash_tree_root.Tight

open Ssz.Layout
open Ssz.Contract.L0
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf measure Fn)
open Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.Proofs.Reference.CallSite.LevelRootCall (stArgs)
open Ssz.RISCV64.MerkleRec

set_option maxRecDepth 100000

def rootT (l : Nat) : Nat := l * 368 + 480
def subT (l : Nat) : Nat := l * 368 + 336
def leafT (l : Nat) : Nat := l * 368 + 208

/-- The step of `ssz_subtree_root` at the tight bound. -/
def SubStepT : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args), Ssz.Contract.SubtreeRoot.entry m a →
    subT (lvS m a) ≤ b → b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a →
    (∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
      ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbLeaf (Leaf.machine (b - 128)) mc ac) →
    EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine b) m a

open Ssz.RISCV64.ssz_subtree_root Ssz.Contract.SubtreeRoot in
/-- The proof of `MerkleRec.subStep`, at the tight bound. -/
theorem subStepT : SubStepT := by
  intro b m a ent hb1 hb2 eqL e adm
  have adm' : Adm b e m a := adm
  obtain ⟨hl1, -⟩ := sub_stack .riscv64 ent
  have hb : 128 + 576 ≤ b := by
    have : Ssz.Contract.SubtreeRoot.D m a = descriptorAt m a.desc := rfl
    unfold lvS at hb1; unfold subT at hb1; rw [this] at hl1; omega
  have F := facts ent adm'
  obtain ⟨A0, R0⟩ := pre ent adm' (by omega)
  obtain ⟨s, g0, st⟩ := R0.1 adm'.placed e.cpu (st0 ent adm')
  have key : ∃ u A n cs, Seg e.base e.cpu.mem s 0 u 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n + 19 + 14 ≤ sbSub m a ∧ (∀ c ∈ cs, c ∈ Ssz.Contract.SubtreeRoot.spec.callees) ∧ AtFin b e m a u := by
    by_cases hle : cnt m a ≤ lo m a
    · obtain ⟨u, A, g, q, hu⟩ := pathZero ent adm' (by omega) hle st
      refine ⟨u, A, 13, [], g, q, ?_, fun c hc => absurd hc List.not_mem_nil, hu⟩
      show 13 + 19 + 14 ≤ subSteps consts KK (lvS m a)
      have e1 : consts.sub = 400 := rfl
      unfold subSteps; omega
    · have hlt : lo m a < cnt m a := by omega
      obtain ⟨u1, A1, n1, g1, q1', hn1, h1⟩ := pathSetup ent adm' (by omega) hlt st
      obtain ⟨u2, A2, n2, cs2, g2, q2', hn2, hc2, h2⟩ := leafLoopRun ent adm' hb hlt eqL (mm m a) 0 u1 (by omega) h1
      obtain ⟨u3, A3, g3, q3', h3⟩ := exitLoop ent adm' (by omega) hlt h2
      obtain ⟨u4, p, A4, n4, cs4, g4, q4', hn4, hc4, h4⟩ := closeLoop ent adm' hb hlt (dp m a) 0 false u3 (by omega) h3
      obtain ⟨u5, A5, n5, g5, q5', hn5, h5, hroot⟩ := pathEnd ent adm' (by omega) h4
      refine ⟨u5, A1 ++ A2 ++ A3 ++ A4 ++ A5, n1 + n2 + 3 + n4 + n5, [] ++ cs2 ++ [] ++ cs4 ++ [],
        (((g1.trans g2).trans g3).trans g4).trans g5, ?_, ?_, ?_, ⟨h5.pc, h5.sp, h5.r8, h5.r27, h5.slots, h5.auth,
        h5.chg, ?_⟩⟩
      · intro x hx
        simp only [List.mem_append] at hx
        rcases hx with (((hx | hx) | hx) | hx) | hx
        · exact q1' x hx
        · exact q2' x hx
        · exact q3' x hx
        · exact q4' x hx
        · exact q5' x hx
      · have hT : turnSteps m a ≤ leafSteps consts KK (lvS m a) + (64 * (ssz_hash_pair.steps + 64) + 400) := by
          unfold turnSteps; omega
        have hs := steps_le (mm m a) (turnSteps m a) (leafSteps consts KK (lvS m a)) (dp m a) ssz_hash_pair.steps
          (by have := mm_lt ent; omega) hT F.d64
        show n1 + n2 + 3 + n4 + n5 + 19 + 14 ≤ subSteps consts KK (lvS m a)
        have e1 : consts.sub = 400 := rfl
        have e2 : consts.loop = 64 * (ssz_hash_pair.steps + 64) + 400 := rfl
        have e3 : consts.hp = ssz_hash_pair.steps := rfl
        have e4 : consts.hash = 64 := rfl
        have e5 : KK = 2 ^ 64 := rfl
        unfold subSteps
        generalize leafSteps consts KK (lvS m a) = L at hs ⊢
        rw [e1, e2, e3, e4, e5]
        have hn2' : n2 ≤ mm m a * turnSteps m a := by simpa using hn2
        have hn4' : n4 ≤ dp m a * (19 + ssz_hash_pair.steps) := by simpa using hn4
        omega
      · intro c hc
        simp only [List.mem_append, List.nil_append, List.append_nil] at hc
        rcases hc with hc | hc
        · exact hc2 c hc
        · exact hc4 c hc
      · refine (Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.result_iff_walk m a 0 _ (Fm m a u1.mem)
          (Hm m a u1.mem)).mpr ⟨rfl, ?_, h5.walk, h5.ws⟩
        rw [hroot]
        exact (res_walk hlt h2.inv h4.inv).symm
  obtain ⟨u, A, n, cs, g, q, hn, hc, hu⟩ := key
  obtain ⟨t, d, qf, E, chg⟩ := finish adm' (by omega) hu
  have D := ((g0.trans g).done d)
  refine Ssz.RISCV64.MerkleRec.equalAt_of_done adm' D ?_ ?_ ?_ E.res ?_ chg hb2 ⟨E.pc, E.sp, E.saved⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact R0.2 x hx
    · exact q x hx
    · exact qf x hx
  · omega
  · intro c hcm
    simp only [List.nil_append, List.append_nil] at hcm
    exact hc c hcm
  · exact E.res.1

/-- The joint statement below measure `n`, at the tight bounds. -/
def JointT (n : Nat) : Prop :=
  (∀ m a b, Ssz.Contract.LevelRoot.entry m a → muR m a < n → rootT (lvR m a) ≤ b →
      b ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a →
      EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbRoot (Root.machine b) m a) ∧
  (∀ m a b, Ssz.Contract.SubtreeRoot.entry m a → muS m a < n → subT (lvS m a) ≤ b →
      b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine b) m a) ∧
  (∀ m a b, Ssz.Contract.LevelLeaf.entry m a → muL m a < n → leafT (lvL m a) ≤ b →
      b ≤ Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a →
      EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbLeaf (Leaf.machine b) m a)

set_option maxHeartbeats 1000000 in
/-- **The joint induction step at the tight bounds.** -/
theorem jointT_succ (n : Nat) (ih : JointT n) : JointT (n + 1) := by
  obtain ⟨ihR, ihS, ihL⟩ := ih
  refine ⟨?_, ?_, ?_⟩
  · -- ssz_level_root
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := root_stack .riscv64 ent
    have eD : Ssz.Contract.LevelRoot.D m a = descriptorAt m a.desc := rfl
    rw [eD] at hl1
    have hv := ent.1.1
    refine ssz_level_root.step ent (by unfold lvR rootT at hb1; omega) hb2
      (sbS := sbSub) (fun mc r he hag => ?_) (fun mc r hag => ?_)
    · have hw := Ssz.RISCV64.MerkleRec.workNeed_agree hv hag a.node
      have hlv := Ssz.RISCV64.MerkleRec.levelsOf_agree hv hag a.node
      refine ihS mc _ _ he ?_ ?_ ?_
      · show measure (descriptorAt mc a.desc) a.node .subtree < n
        unfold muR at hmu
        simp only [Ssz.Proofs.Reference.CallSite.Measure.measure, Ssz.Proofs.Reference.CallSite.Measure.rank] at hmu ⊢
        rw [hw]; omega
      · show subT (levelsOf (descriptorAt mc a.desc) a.node) ≤ b - 144
        rw [hlv]; unfold lvR rootT at hb1; unfold subT; omega
      · have e1 : Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 mc (stArgs a r) =
            Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    · show 51 + subSteps consts KK (levelsOf (descriptorAt mc a.desc) a.node) + ssz_hash_pair.steps ≤
        rootSteps consts KK (levelsOf (descriptorAt m a.desc) a.node)
      rw [Ssz.RISCV64.MerkleRec.levelsOf_agree hv hag a.node]
      have := steps_root_sub consts KK (levelsOf (descriptorAt m a.desc) a.node)
      simp only [consts] at this ⊢; omega
  · -- ssz_subtree_root
    intro m a b ent hmu hb1 hb2
    have hv := ent.1.1
    refine subStepT b m a ent hb1 hb2 (fun mc ac he hd hn hag => ?_)
    obtain ⟨hl1, -⟩ := sub_stack .riscv64 ent
    have hw := Ssz.RISCV64.MerkleRec.workNeed_agree hv hag a.node
    have hlv := Ssz.RISCV64.MerkleRec.levelsOf_agree hv hag a.node
    refine ihL mc ac _ he ?_ ?_ ?_
    · show measure (descriptorAt mc ac.desc) ac.node .leaf < n
      rw [hd, hn]
      unfold muS at hmu
      simp only [Ssz.Proofs.Reference.CallSite.Measure.measure, Ssz.Proofs.Reference.CallSite.Measure.rank] at hmu ⊢
      rw [hw]; omega
    · show leafT (levelsOf (descriptorAt mc ac.desc) ac.node) ≤ b - 128
      rw [hd, hn, hlv]; unfold lvS subT at hb1; unfold leafT; omega
    · have e1 : Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 mc ac =
          Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a := rfl
      rw [e1]; omega
  · -- ssz_level_leaf
    intro m a b ent hmu hb1 hb2
    obtain ⟨hl1, -⟩ := leaf_stack .riscv64 ent
    have eD : Ssz.Contract.LevelLeaf.D m a = descriptorAt m a.desc := rfl
    rw [eD] at hl1
    have hv := ent.1.1
    have hL := ent.2.1
    have hk := ent.2.2.2.2.2.2.1
    refine ssz_level_leaf.step ent (by unfold lvL leafT at hb1; omega) hb2
      (sbR := sbRoot) (K := rootSteps consts KK (lvL m a - 1)) (fun hm mc he hag => ?_) (fun hm mc hag => ?_) ?_
    · have hcl := Ssz.Proofs.Reference.CallSite.Measure.child_levels_lt m a.desc a.node a.slot _ _ hv hL hm hk
      have hmeas := Ssz.Proofs.Reference.CallSite.Measure.measure_leaf_root m a.desc a.node a.slot _ _ hv hL hm hk
      have hw := Ssz.RISCV64.MerkleRec.workNeed_agree hv hag (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1
      have hlv := Ssz.RISCV64.MerkleRec.levelsOf_agree hv hag (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1
      refine ihR mc _ _ he ?_ ?_ ?_
      · show measure (descriptorAt mc a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 .root < n
        unfold muL at hmu
        simp only [Ssz.Proofs.Reference.CallSite.Measure.measure, Ssz.Proofs.Reference.CallSite.Measure.rank] at hmu hmeas ⊢
        rw [hw]
        have : (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 =
          (Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m a.desc) m (Ssz.Contract.LevelLeaf.L m a)
            (Ssz.Contract.LevelLeaf.idx m a)).1 := rfl
        rw [this]; omega
      · show rootT (levelsOf (descriptorAt mc a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1) ≤ b - 96
        have ec : (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 =
          (Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m a.desc) m (Ssz.Contract.LevelLeaf.L m a)
            (Ssz.Contract.LevelLeaf.idx m a)).1 := rfl
        rw [hlv, ec]; unfold lvL leafT at hb1; unfold rootT
        rw [← ec] at hcl ⊢
        generalize levelsOf (descriptorAt m a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 = l' at hcl ⊢
        generalize levelsOf (descriptorAt m a.desc) a.node = l at hcl hb1
        have : (l' + 1) * 368 ≤ l * 368 := Nat.mul_le_mul_right _ hcl
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · have e1 : Ssz.Contract.LevelRoot.spec.stackBound .riscv64 mc (ssz_level_leaf.rootArgs m a) =
            Ssz.Contract.LevelLeaf.spec.stackBound .riscv64 m a := rfl
        rw [e1]; omega
    · have hcl := Ssz.Proofs.Reference.CallSite.Measure.child_levels_lt m a.desc a.node a.slot _ _ hv hL hm hk
      unfold sbRoot lvR
      have en : (ssz_level_leaf.rootArgs m a).node = (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 := by
        simp only [ssz_level_leaf.rootArgs, Ssz.Proofs.Reference.CallSite.LeafCall.lrArgs]
      have ed : (ssz_level_leaf.rootArgs m a).desc = a.desc := by
        simp only [ssz_level_leaf.rootArgs, Ssz.Proofs.Reference.CallSite.LeafCall.lrArgs]
      rw [en, ed]
      have ec2 : (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 =
          (Ssz.Proofs.Reference.ChildSlot.childSlot (descriptorAt m a.desc) m (Ssz.Contract.LevelLeaf.L m a)
            (Ssz.Contract.LevelLeaf.idx m a)).1 := rfl
      rw [Ssz.RISCV64.MerkleRec.levelsOf_agree hv hag, ec2]
      apply Ssz.RISCV64.MerkleRec.rootSteps_mono'
      unfold lvL; omega
    · unfold sbLeaf lvL
      obtain ⟨l, hl⟩ : ∃ l, levelsOf (descriptorAt m a.desc) a.node = l + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hl1).symm⟩
      rw [hl, Nat.add_sub_cancel]
      simp only [leafSteps, consts]
      omega

theorem jointT_all : ∀ n, JointT n
  | 0 => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => jointT_succ n (jointT_all n)

/-- `ssz_level_root` at every stack bound from `rootT` of its nesting to the contract's bound. -/
theorem rootT_equal {m : Bytes} {a : Ssz.Contract.LevelRoot.Args} {b : Nat} (ent : Ssz.Contract.LevelRoot.entry m a)
    (hb1 : rootT (lvR m a) ≤ b) (hb2 : b ≤ Ssz.Contract.LevelRoot.spec.stackBound .riscv64 m a) :
    EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbRoot (Root.machine b) m a :=
  (jointT_all (muR m a + 1)).1 m a b ent (Nat.lt_succ_self _) hb1 hb2

/-- `ssz_subtree_root` at every stack bound from `subT` of its nesting to the contract's bound. -/
theorem subT_equal {m : Bytes} {a : Ssz.Contract.SubtreeRoot.Args} {b : Nat} (ent : Ssz.Contract.SubtreeRoot.entry m a)
    (hb1 : subT (lvS m a) ≤ b) (hb2 : b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a) :
    EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbSub (Sub.machine b) m a :=
  (jointT_all (muS m a + 1)).2.1 m a b ent (Nat.lt_succ_self _) hb1 hb2

end Ssz.RISCV64.ssz_hash_tree_root.Tight
