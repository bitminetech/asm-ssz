import SszProofs.ARM64.ssz_get_generalized_index.Model
import SszReference.Reference.GindexWalk

/-!
The index and overflow registers of the model against the index and overflow
flag of the node walk `Ssz.Reference.gindexStep`.

`MRel x1 x15 i o`: X1 is zero exactly when the walk has no overflow, and then
X15 holds the walk's index. When the overflow flag is set the walk's index is
not used, and X15 may differ from it: at a tree depth of 64 the assembly's
`lslv` shifts by 0 (the amount is taken modulo 64), where the walk shifts by 64.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64

set_option maxRecDepth 100000

def MRel (x1 x15 : BitVec 64) (i : Nat) (o : Bool) : Prop :=
  (x1 = 0#64 ↔ o = false) ∧ (o = false → x15 = BitVec.ofNat 64 i)

/-- The list shift of `gindexStep`. -/
def nstep1 (list : Bool) (i : Nat) (o : Bool) : Nat × Bool :=
  if list then (i * 2 % 2 ^ 64, o || decide (2 ^ 63 ≤ i)) else (i, o)

/-- The depth splice of `gindexStep`. -/
def nstep2 (depth leaf : Nat) (io : Nat × Bool) : Nat × Bool :=
  if depth = 0 then io else ((io.1 <<< depth) % 2 ^ 64 ||| leaf, io.2 || decide (io.1 >>> (64 - depth) ≠ 0))

theorem lsr_zero_iff (i k : Nat) (hi : i < 2 ^ 64) :
    shift64 (BitVec.ofNat 64 i) .LSR k = 0#64 ↔ i >>> (k % 64) = 0 := by
  simp only [shift64, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
    Nat.zero_mod]

theorem lsl_ofNat (i k : Nat) (hi : i < 2 ^ 64) :
    shift64 (BitVec.ofNat 64 i) .LSL k = BitVec.ofNat 64 ((i <<< (k % 64)) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [shift64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_mod]

theorem lsl_toNat (v : BitVec 64) (k : Nat) : (shift64 v .LSL k).toNat = (v.toNat <<< (k % 64)) % 2 ^ 64 := by
  simp only [shift64, BitVec.toNat_shiftLeft]

theorem rel_list (x1 x15 : BitVec 64) (i : Nat) (o : Bool) (hi : i < 2 ^ 64) (h : MRel x1 x15 i o) (list : Bool) :
    MRel (t51 list x1 x15).2.1 (t51 list x1 x15).2.2 (nstep1 list i o).1 (nstep1 list i o).2 := by
  cases list
  · simpa [t51, nstep1] using h
  simp only [t51, nstep1, ite_true]
  obtain ⟨h1, h2⟩ := h
  cases o
  · have e := h2 rfl
    subst e
    have x1z := h1.mpr rfl
    subst x1z
    refine ⟨?_, ?_⟩
    · rw [BitVec.or_eq_zero_iff, lsr_zero_iff _ _ hi, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
      simp only [true_and, Bool.false_or, decide_eq_false_iff_not, Nat.reduceMod]
      omega
    · intro _
      rw [show (BitVec.ofNat 64 i) <<< 1 = shift64 (BitVec.ofNat 64 i) .LSL 1 from rfl, lsl_ofNat _ _ hi]
      simp only [Nat.reduceMod, Nat.shiftLeft_eq, Nat.pow_one]
  · refine ⟨?_, fun h => by simp at h⟩
    have : x1 ≠ 0#64 := fun z => by simpa using h1.mp z
    simp only [Bool.true_or, BitVec.or_eq_zero_iff]
    constructor
    · intro z; exact absurd z.1 this
    · intro z; simp at z

/-- The depth splice keeps the relation, for a depth of at most 64. -/
theorem rel_depth (x1 x15 x8 : BitVec 64) (i : Nat) (o : Bool) (hi : i < 2 ^ 64) (h : MRel x1 x15 i o)
    (d leaf : Nat) (hd : d ≤ 64) (hl : leaf < 2 ^ 64) (h8 : x8 = BitVec.ofNat 64 leaf) :
    MRel (t52 (BitVec.ofNat 64 d) x8 x1 x15).2.1 (t52 (BitVec.ofNat 64 d) x8 x1 x15).2.2
      (nstep2 d leaf (i, o)).1 (nstep2 d leaf (i, o)).2 := by
  have hdn : (BitVec.ofNat 64 d).toNat = d := by simp; omega
  by_cases z : d = 0
  · subst z; simpa [t52, nstep2] using h
  have z' : BitVec.ofNat 64 d ≠ 0#64 := by
    intro e; have := congrArg BitVec.toNat e; rw [hdn] at this; simp at this; omega
  simp only [t52, nstep2, z, z', ite_false]
  obtain ⟨h1, h2⟩ := h
  have sub : (64#64 - BitVec.ofNat 64 d).toNat = 64 - d := by
    rw [BitVec.toNat_sub, hdn]; simp; omega
  cases o
  · have e := h2 rfl
    subst e
    have x1z := h1.mpr rfl
    subst x1z
    have amt : (64 - d) % 64 = 64 - d ∨ d = 64 := by omega
    refine ⟨?_, ?_⟩
    · rw [BitVec.or_eq_zero_iff, sub]
      simp only [eq_self_iff_true, true_and, Bool.false_or, decide_eq_false_iff_not, not_not]
      by_cases q : shift64 (BitVec.ofNat 64 i) .LSR (64 - d) = 0#64
      · rw [if_pos q]; simp only [true_iff]
        rw [lsr_zero_iff _ _ hi] at q
        rcases amt with a | a
        · rwa [a] at q
        · subst a; simpa using q
      · rw [if_neg q]
        rw [lsr_zero_iff _ _ hi] at q
        have q' : ¬ i >>> (64 - d) = 0 := by
          rcases amt with a | a
          · rwa [a] at q
          · subst a; simpa using q
        exact ⟨fun e => absurd e (by decide), fun e => absurd e q'⟩
    · intro hz
      simp only [Bool.false_or, decide_eq_false_iff_not, not_not] at hz
      rw [h8, hdn]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, lsl_toNat]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hl]
      by_cases e64 : d = 64
      · subst e64
        simp only [Nat.sub_self, Nat.shiftRight_zero] at hz
        subst hz
        simp only [Nat.zero_shiftLeft, Nat.zero_mod, Nat.zero_or]
        exact (Nat.mod_eq_of_lt hl).symm
      · rw [Nat.mod_eq_of_lt (show d < 64 by omega)]
        rw [Nat.mod_eq_of_lt (a := (i <<< d) % 2 ^ 64 ||| leaf)]
        apply Nat.or_lt_two_pow
        · exact Nat.mod_lt _ (by positivity)
        · exact hl
  · refine ⟨?_, fun h => by simp at h⟩
    have : x1 ≠ 0#64 := fun z => by simpa using h1.mp z
    simp only [Bool.true_or, BitVec.or_eq_zero_iff]
    constructor
    · intro z; exact absurd z.1 this
    · intro z; simp at z

end Ssz.ARM64.ssz_get_generalized_index
