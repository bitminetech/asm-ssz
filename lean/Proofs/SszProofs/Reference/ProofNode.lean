import SszProofs.Reference.MerkleLinks
import SszProofs.Reference.Composition
import SszReference.Reference.BuildProof

/-!
One tree node of a level, read through the L0 references: `nodeLevel` walks the
turns of a generalized index as `walkLevel` does and gives the node it reaches.
The facts here place that node inside the tree of the level by arithmetic on the
index, the form EthLib's `boundedNode` uses.
-/
namespace Ssz.Proofs.Reference.ProofNode

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

theorem mod_pow_succ_bit (j t : Nat) :
    j % 2 ^ (t + 1) = j % 2 ^ t + (if j.testBit t then 2 ^ t else 0) := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  have h2 : j / 2 ^ t % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : j / 2 ^ t % 2 = 1
  · simp [h]
  · have h0 : j / 2 ^ t % 2 = 0 := by omega
    simp [h0]

mutual

/-- The node at the last `t` turns of `index` from level `L`. -/
def nodeLevel (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Except Nat ByteArray
  | fuel, L, index, t =>
    if L.mixin ≠ mixinNone then
      if turnRight index (t - 1) then
        if t - 1 ≠ 0 then .error Status.PATH_INTO_MIXIN else .ok (walkMixinWord D L)
      else nodeData D m fuel L index (t - 1)
    else nodeData D m fuel L index t
termination_by fuel => (fuel, 3, 0)

/-- The node at the last `t` turns of `index` in the data tree of `L`: its spine when its
depth is 64, else its bounded tree. -/
def nodeData (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Except Nat ByteArray
  | fuel, L, index, t =>
    if L.depth = depthSpine then nodeSpine D m fuel L index t 0 0
    else nodeTree D m fuel L index t 0 L.depth
termination_by fuel => (fuel, 2, 0)

/-- The node at the last `t` turns of `index` on the spine of `L`, from the spine level of
depth `d` whose first leaf is `lo`: a spine node when the turns end on the spine. -/
def nodeSpine (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Nat → Nat → Except Nat ByteArray
  | _, L, _, 0, lo, d => .ok (proofSpineRoot D m L lo d)
  | fuel, L, index, t + 1, lo, d =>
    if L.count ≤ lo then .error Status.PATH_PAST_SPINE
    else if turnRight index t then nodeSpine D m fuel L index t (lo + 2 ^ d) (d + 2)
    else nodeTree D m fuel L index t lo d
termination_by fuel _ _ t _ _ => (fuel, 1, t)

/-- The node at the last `t` turns of `index`, from the subtree of depth `dd` whose
first leaf is `lo`. -/
def nodeTree (D : Descriptor) (m : Memory) : Nat → Level → Nat → Nat → Nat → Nat → Except Nat ByteArray
  | _, L, _, 0, lo, dd => .ok (subtreeRoot D m (valueFuel D) L lo dd)
  | 0, _, _, _ + 1, _, 0 => .error noCode
  | fuel + 1, L, index, t + 1, lo, 0 =>
    if L.mode = modePacked then .error Status.PATH_INTO_PACKED
    else if L.count ≤ lo then .error Status.PATH_INTO_GAP
    else if childGap D L lo then .error Status.PATH_INTO_GAP
    else nodeLevel D m fuel (childLevel D m L lo).1 index (t + 1)
  | fuel, L, index, t + 1, lo, dd + 1 =>
    if turnRight index t then nodeTree D m fuel L index t (lo + 2 ^ dd) dd
    else nodeTree D m fuel L index t lo dd
termination_by fuel _ _ _ _ dd => (fuel, 0, dd)

end

/-- Turns that stop inside the tree reach the subtree root the index's low bits name. -/
theorem nodeTree_inside (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (j : Nat) :
    ∀ t lo dd, t ≤ dd →
      nodeTree D m fuel L j t lo dd = .ok (subtreeRoot D m (valueFuel D) L (lo + (j % 2 ^ t) * 2 ^ (dd - t)) (dd - t))
  | 0, lo, dd, _ => by
    rw [nodeTree]; simp [Nat.mod_one]
  | t + 1, lo, 0, h => absurd h (by omega)
  | t + 1, lo, dd + 1, h => by
    rw [nodeTree]
    have hp : 2 ^ t * 2 ^ (dd - t) = 2 ^ dd := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hd : dd + 1 - (t + 1) = dd - t := by omega
    rw [hd, mod_pow_succ_bit]
    unfold turnRight
    by_cases hb : j.testBit t
    · simp only [hb, if_true]
      rw [nodeTree_inside D m fuel L j t (lo + 2 ^ dd) dd (by omega), Nat.add_mul, hp]
      rw [show lo + 2 ^ dd + j % 2 ^ t * 2 ^ (dd - t) = lo + (j % 2 ^ t * 2 ^ (dd - t) + 2 ^ dd) by omega]
    · simp only [hb, if_false, Bool.false_eq_true, Nat.add_zero]
      rw [nodeTree_inside D m fuel L j t lo dd (by omega)]

/-- Turns past the bottom of the tree reach the leaf the index's high bits name. -/
theorem nodeTree_below (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level) (j : Nat) :
    ∀ dd lo t, dd ≤ t →
      nodeTree D m fuel L j t lo dd = nodeTree D m fuel L j (t - dd) (lo + (j >>> (t - dd)) % 2 ^ dd) 0
  | 0, lo, t, _ => by simp [Nat.mod_one]
  | dd + 1, lo, 0, h => absurd h (by omega)
  | dd + 1, lo, t + 1, h => by
    rw [nodeTree]
    have hs : t + 1 - (dd + 1) = t - dd := by omega
    rw [hs, mod_pow_succ_bit, Nat.testBit_shiftRight, Nat.sub_add_cancel (by omega : dd ≤ t)]
    unfold turnRight
    by_cases hb : j.testBit t
    · simp only [hb, if_true]
      rw [nodeTree_below D m fuel L j dd (lo + 2 ^ dd) t (by omega)]
      rw [show lo + 2 ^ dd + j >>> (t - dd) % 2 ^ dd = lo + (j >>> (t - dd) % 2 ^ dd + 2 ^ dd) by omega]
    · simp only [hb, if_false, Bool.false_eq_true, Nat.add_zero]
      rw [nodeTree_below D m fuel L j dd lo t (by omega)]

end Ssz.Proofs.Reference.ProofNode
