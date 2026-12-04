import SszProofs.Reference.BuildProofWalk

/-!
The two passes of `ssz_build_proof`:

- `qLoop_eq`: pass 0's `q` is pass 1's `q`;
- `check_eq`: pass 0 (`checkLevels`) is pass 1 (`proofLevels`) with the nodes dropped:
  the same tests in the same order, so the same refusal;
- `write_pass_ok`: once pass 0 passes, pass 1 gives nodes and refuses nothing, so every
  refusal and every `BUFFER_TOO_SMALL` comes before the first write to `branch`;
- `passes_eq`: the two-pass reference is `buildProofWalk`.
-/
namespace Ssz.Proofs.Reference.BuildProofWalk

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

theorem qLoop_eq (sib : Nat → Nat → ByteArray) (base index T TD : Nat) :
    ∀ n step q acc, TD - step = n → (treeLoop sib base index T TD step q acc).1 = qLoop index T TD step q
  | 0, step, q, acc, hn => by
    rw [treeLoop, qLoop, if_neg (show ¬(step < T ∧ step < TD) by omega),
      if_neg (show ¬(step < T ∧ step < TD) by omega)]
  | n + 1, step, q, acc, hn => by
    rw [treeLoop, qLoop]
    by_cases h : step < T ∧ step < TD
    · rw [if_pos h, if_pos h]
      exact qLoop_eq sib base index T TD n (step + 1) _ _ (by omega)
    · rw [if_neg h, if_neg h]

/-- Pass 0 on one level, as a statement about all smaller fuels. -/
def ChecksEq (D : Descriptor) (m : Memory) (fuel : Nat) : Prop :=
  ∀ L index t, checkLevels D m fuel L index t = (proofLevels D m fuel L index t).map (fun _ => ())

theorem checkTree_eq (D : Descriptor) (m : Memory) (fuel : Nat) (hprev : ∀ f, fuel = f + 1 → ChecksEq D m f)
    (L : Level) (index t base TD : Nat) :
    checkTree D m fuel L index t base TD = (proofTree D m fuel L index t base TD).map (fun _ => ()) := by
  unfold checkTree proofTree
  dsimp only
  rw [qLoop_eq _ base index t TD _ 0 0 [] rfl]
  split; · rfl
  cases fuel with
  | zero => rfl
  | succ f =>
    simp only
    split; · rfl
    split; · rfl
    split; · rfl
    rw [hprev f rfl, map_map]

theorem checkSpine_eq (D : Descriptor) (m : Memory) (fuel : Nat) (hprev : ∀ f, fuel = f + 1 → ChecksEq D m f)
    (L : Level) (index : Nat) :
    ∀ t lo d, checkSpine D m fuel L index t lo d = (proofSpine D m fuel L index t lo d).map (fun _ => ()) := by
  intro t
  induction t with
  | zero => intro lo d; rw [checkSpine, proofSpine]; rfl
  | succ t ih =>
    intro lo d
    rw [checkSpine, proofSpine]
    by_cases hc : L.count ≤ lo
    · rw [if_pos hc, if_pos hc]; rfl
    rw [if_neg hc, if_neg hc]
    by_cases hr : idxBit index t = 1
    · rw [if_pos hr, if_pos hr, ih, map_map]
    · rw [if_neg hr, if_neg hr, checkTree_eq D m fuel hprev, map_map]

theorem checkData_eq (D : Descriptor) (m : Memory) (fuel : Nat) (hprev : ∀ f, fuel = f + 1 → ChecksEq D m f)
    (L : Level) (index t : Nat) :
    checkData D m fuel L index t = (proofData D m fuel L index t).map (fun _ => ()) := by
  rw [checkData, proofData]
  by_cases hd : L.depth = depthSpine
  · rw [if_pos hd, if_pos hd]; exact checkSpine_eq D m fuel hprev L index _ _ _
  · rw [if_neg hd, if_neg hd]; exact checkTree_eq D m fuel hprev L index _ _ _

theorem checks_step (D : Descriptor) (m : Memory) (fuel : Nat) (hprev : ∀ f, fuel = f + 1 → ChecksEq D m f) :
    ChecksEq D m fuel := by
  intro L index t
  rw [checkLevels, proofLevels]
  by_cases h0 : t = 0
  · simp [h0, Except.map]
  rw [if_neg h0, if_neg h0]
  by_cases hm : L.mixin ≠ mixinNone
  · rw [if_pos hm, if_pos hm]
    by_cases hr : idxBit index (t - 1) = 1
    · rw [if_pos hr, if_pos hr]
      split <;> rfl
    · rw [if_neg hr, if_neg hr, checkData_eq D m fuel hprev, map_map]
  · rw [if_neg hm, if_neg hm, checkData_eq D m fuel hprev]

/-- Pass 0 is pass 1 with the nodes dropped. -/
theorem check_eq (D : Descriptor) (m : Memory) :
    ∀ fuel L index t, checkLevels D m fuel L index t = (proofLevels D m fuel L index t).map (fun _ => ()) := by
  intro fuel
  induction fuel with
  | zero => exact checks_step D m 0 (fun f h => absurd h (by omega))
  | succ f ih => exact checks_step D m (f + 1) (fun f' h => by cases h; exact ih)

/-- Once pass 0 passes, pass 1 gives its nodes: it refuses nothing. -/
theorem write_pass_ok (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (index t : Nat)
    (h : checkLevels D m fuel L index t = .ok ()) : ∃ nodes, proofLevels D m fuel L index t = .ok nodes := by
  rw [check_eq] at h
  cases hp : proofLevels D m fuel L index t with
  | ok nodes => exact ⟨nodes, rfl⟩
  | error c => rw [hp] at h; cases h

/-- The two-pass reference is `buildProofWalk`. -/
theorem passes_eq (D : Descriptor) (m : Memory) (L : Level) (index : Nat) (scratchOk : Bool) (branchSize : Nat) :
    buildProofPasses D m L index scratchOk branchSize = buildProofWalk D m L index scratchOk branchSize := by
  unfold buildProofPasses buildProofWalk
  split; · rfl
  split; · rfl
  split; · rfl
  rw [check_eq]
  cases proofLevels D m (valueFuel D) L index (Nat.log2 index) with
  | error c => rfl
  | ok nodes =>
    simp only [Except.map]
    try (split <;> rfl)

end Ssz.Proofs.Reference.BuildProofWalk
