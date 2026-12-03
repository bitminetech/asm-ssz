import SszProofs.ARM64.MerkleRecDefs

/-!
Bridges between the machine and the contracts for the three Merkle functions:
the measure and the nesting under descriptor agreement, `Apart` from pointwise
disjointness, and the bytes of a caller's frame as stack bytes.
-/

namespace Ssz.ARM64.MerkleRec

open Crypto.Baseline Ssz.Layout Ssz.Contract Ssz.Contract.L0 Ssz.ARM64.Contract
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Measure

theorem levelsOf_agree {m m' : Memory} {d : Nat} (hv : DescriptorValid m d)
    (ha : AgreeOn (descriptorBytes m d) m m') (i : Nat) :
    levelsOf (descriptorAt m' d) i = levelsOf (descriptorAt m d) i := by
  have hD := descSame_of_agree hv ha
  unfold levelsOf; rw [fuel_same hD, info_same hD]

theorem workNeed_agree {m m' : Memory} {d : Nat} (hv : DescriptorValid m d)
    (ha : AgreeOn (descriptorBytes m d) m m') (i : Nat) :
    workNeed (descriptorAt m' d) i = workNeed (descriptorAt m d) i := by
  have hD := descSame_of_agree hv ha
  unfold workNeed; rw [fuel_same hD, info_same hD]

theorem measure_agree {m m' : Memory} {d : Nat} (hv : DescriptorValid m d)
    (ha : AgreeOn (descriptorBytes m d) m m') (i : Nat) (f : Fn) :
    Ssz.Proofs.Reference.CallSite.Measure.measure (descriptorAt m' d) i f =
      Ssz.Proofs.Reference.CallSite.Measure.measure (descriptorAt m d) i f := by
  unfold Ssz.Proofs.Reference.CallSite.Measure.measure; rw [workNeed_agree hv ha]

/-- Two non-empty ranges below 2^64 with no common byte are apart. -/
theorem apart_of_disjoint {a n b k : Nat} (fa : a + n ≤ 2 ^ 64) (fb : b + k ≤ 2 ^ 64) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ p : Crypto.Baseline.Address, Ssz.Layout.Within a n p → Ssz.Layout.Within b k p → False) :
    Ssz.Layout.Apart a n b k := by
  unfold Ssz.Layout.Apart
  by_cases h1 : a + n ≤ b
  · exact Or.inl h1
  by_cases h2 : b + k ≤ a
  · exact Or.inr h2
  exfalso
  have hm : max a b < 2 ^ 64 := by omega
  apply h (BitVec.ofNat 64 (max a b)) <;> unfold Ssz.Layout.Within <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] <;> omega

end Ssz.ARM64.MerkleRec
