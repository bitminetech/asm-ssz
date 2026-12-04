import SszProofs.X86_64.ssz_subtree_root.Step
import SszProofs.X86_64.ssz_level_root.Step
import SszProofs.X86_64.ssz_level_leaf.Step
import SszProofs.Reference.CallSiteBounds
import SszProofs.Reference.FrameMerkle

/-! The bounds of the joint induction of `ssz_level_leaf`, `ssz_subtree_root` and
`ssz_level_root` on x86-64, as functions of the nesting `ℓ = levelsOf D node`:
- stack: `rootStack`, `subStack`, `leafStack` (CallSiteBounds.lean) of `ℓ`;
- steps: `leafS ℓ`, `subS ℓ`, `rootS ℓ`, from the step bounds of the three step theorems with
  every leaf count and leaf index bounded by 2^64 (they are 64-bit words). -/
namespace Ssz.X86_64.MerkleRec

open Ssz.Contract Ssz.Contract.L0 Ssz.Layout Ssz.Proofs.Reference.CallSite.Measure
  Ssz.Proofs.Reference.CallSite.Bounds

/-- Step bound of `ssz_level_leaf` of nesting `ℓ`. -/
def leafS : Nat → Nat
  | 0 => ssz_level_leaf.stepsWith (2 ^ 64) 0
  | l + 1 => ssz_level_leaf.stepsWith (2 ^ 64)
      (ssz_level_root.stepsWith (ssz_subtree_root.stepsWith (2 ^ 64) (leafS l)))

/-- Step bound of `ssz_subtree_root` of nesting `ℓ`. -/
def subS (l : Nat) : Nat := ssz_subtree_root.stepsWith (2 ^ 64) (leafS l)

/-- Step bound of `ssz_level_root` of nesting `ℓ`. -/
def rootS (l : Nat) : Nat := ssz_level_root.stepsWith (subS l)

theorem sub_mono_T (k : Nat) {T T' : Nat} (h : T ≤ T') :
    ssz_subtree_root.stepsWith k T ≤ ssz_subtree_root.stepsWith k T' := by
  unfold ssz_subtree_root.stepsWith ssz_subtree_root.stepsTo ssz_subtree_root.turnSteps
  have := Nat.mul_le_mul_left k (show 30 + T + 64 * ssz_subtree_root.mergeTurn ≤
    30 + T' + 64 * ssz_subtree_root.mergeTurn by omega)
  omega

theorem sub_mono_k {k k' : Nat} (T : Nat) (h : k ≤ k') :
    ssz_subtree_root.stepsWith k T ≤ ssz_subtree_root.stepsWith k' T := by
  unfold ssz_subtree_root.stepsWith ssz_subtree_root.stepsTo
  have := Nat.mul_le_mul_right (ssz_subtree_root.turnSteps T) h
  omega

theorem leafS_succ (l : Nat) : leafS l ≤ leafS (l + 1) := by
  induction l with
  | zero =>
    show ssz_level_leaf.stepsWith (2 ^ 64) 0 ≤ ssz_level_leaf.stepsWith (2 ^ 64) _
    unfold ssz_level_leaf.stepsWith; omega
  | succ l ih =>
    show ssz_level_leaf.stepsWith (2 ^ 64) (ssz_level_root.stepsWith (ssz_subtree_root.stepsWith (2 ^ 64) (leafS l))) ≤
      ssz_level_leaf.stepsWith (2 ^ 64) (ssz_level_root.stepsWith (ssz_subtree_root.stepsWith (2 ^ 64) (leafS (l + 1))))
    have := sub_mono_T (2 ^ 64) ih
    unfold ssz_level_leaf.stepsWith ssz_level_root.stepsWith; omega

theorem leafS_mono {l l' : Nat} (h : l ≤ l') : leafS l ≤ leafS l' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (leafS_succ _)

theorem rootS_mono {l l' : Nat} (h : l ≤ l') : rootS l ≤ rootS l' := by
  unfold rootS subS ssz_level_root.stepsWith
  have := sub_mono_T (2 ^ 64) (leafS_mono h)
  omega

/-- `leafS (ℓ + 1)` from `rootS ℓ`. -/
theorem leafS_succ_eq (l : Nat) : leafS (l + 1) = ssz_level_leaf.stepsWith (2 ^ 64) (rootS l) := rfl

/-! ## Stack numbers on x86-64 -/

theorem rootStack_eq (l : Nat) : rootStack .x86_64 l = l * 304 + 576 := by
  simp [rootStack, cycleFrame, deepestCall]

theorem subStack_eq (l : Nat) : subStack .x86_64 l = l * 304 + 464 := by
  unfold subStack; rw [rootStack_eq]; simp [frameRoot]

theorem leafStack_eq (l : Nat) : leafStack .x86_64 l = l * 304 + 336 := by
  unfold leafStack; rw [subStack_eq]; simp [frameSub]

/-! ## Nesting under descriptor agreement -/

theorem levelsOf_same {D D' : Descriptor} (hD : Ssz.Proofs.Reference.Frame.DescSame D D') (i : Nat) :
    levelsOf D' i = levelsOf D i := by
  unfold levelsOf; rw [Ssz.Proofs.Reference.Frame.info_same hD, Ssz.Proofs.Reference.Frame.fuel_same hD]

theorem measure_same {D D' : Descriptor} (hD : Ssz.Proofs.Reference.Frame.DescSame D D') (i : Nat) (f : Fn) :
    Ssz.Proofs.Reference.CallSite.Measure.measure D' i f = Ssz.Proofs.Reference.CallSite.Measure.measure D i f := by
  unfold Ssz.Proofs.Reference.CallSite.Measure.measure; rw [Ssz.Proofs.Reference.Frame.workNeed_same hD]

end Ssz.X86_64.MerkleRec
