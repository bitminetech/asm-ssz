import SszProofs.X86_64.Straight
import SszProofs.X86_64.Bridge

/-! A memory that holds the linked code: the asm-ssz text (with the zero hash table)
at `link.base` and the asm-crypto SHA-256 image at `link.sha`, over any data memory.
Used to show that the admissible entry assumptions can hold. -/
namespace Ssz.X86_64
open X86

/-- Write the `n` bytes `f 0, …, f (n - 1)` from `b`. -/
def writeSeg (m : Mem) (b : Val) (f : Nat → BitVec 8) : Nat → Mem
  | 0 => m
  | n + 1 => (writeSeg m b f n).write (b + BitVec.ofNat 64 n) (f n)

theorem writeSeg_zero (m : Mem) (b : Val) (f : Nat → BitVec 8) : writeSeg m b f 0 = m := rfl
theorem writeSeg_succ (m : Mem) (b : Val) (f : Nat → BitVec 8) (n : Nat) :
    writeSeg m b f (n + 1) = (writeSeg m b f n).write (b + BitVec.ofNat 64 n) (f n) := rfl

attribute [irreducible] writeSeg

theorem writeSeg_outside (m : Mem) (b : Val) (f : Nat → BitVec 8) :
    ∀ (n : Nat) (p : Val), n ≤ (p - b).toNat → (writeSeg m b f n).read p = m.read p
  | 0, _, _ => by rw [writeSeg_zero]
  | n + 1, p, h => by
    rw [writeSeg_succ]
    rw [Mem.read_write_ne _ _ _ _ ?_, writeSeg_outside m b f n p (by omega)]
    intro e
    rw [e, BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by have := (p - b).isLt; omega)] at h
    omega

theorem writeSeg_inside (m : Mem) (b : Val) (f : Nat → BitVec 8) :
    ∀ (n k : Nat), k < n → n ≤ 2 ^ 64 → (writeSeg m b f n).read (b + BitVec.ofNat 64 k) = f k
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, k, hk, hn => by
    rw [writeSeg_succ]
    by_cases e : k = n
    · subst e; exact Mem.read_write_same _ _ _
    · rw [Mem.read_write_ne _ _ _ _ ?_, writeSeg_inside m b f n k (by omega) (by omega)]
      intro c
      have h2 : (b + BitVec.ofNat 64 k - b).toNat = (b + BitVec.ofNat 64 n - b).toNat := by rw [c]
      rw [BitVec.add_comm b, BitVec.add_sub_cancel, BitVec.add_comm b, BitVec.add_sub_cancel,
        toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at h2
      exact e h2

theorem canonical_of_lt (v : Val) (h : v.toNat < 2 ^ 47) : canonical v = true := by
  have : v >>> 47 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    show v.toNat / 2 ^ 47 = 0
    exact Nat.div_eq_of_lt h
  simp [canonical, this]

theorem routines_sorted : routines.Pairwise (fun x y => x.offset + x.bytes.size ≤ y.offset) := by
  decide +kernel

/-- Each routine is the routine at each of its offsets. -/
theorem routineAt_member {r : Routine} (member : r ∈ routines) (j : Nat) (hj : j < r.bytes.size) :
    routineAt (r.offset + j) = some r := by
  obtain ⟨as, bs, split⟩ := List.append_of_mem member
  have sorted := routines_sorted
  rw [split, List.pairwise_append] at sorted
  exact routineAt_eq r as bs split (fun x hx => sorted.2.2 x hx r (by simp)) j hj

theorem routines_before_zero : ∀ r ∈ routines, r.offset + r.bytes.size ≤ zeroHashesOffset := by decide +kernel
theorem zero_fits : zeroHashesOffset + zeroHashes.size ≤ textSize := by decide +kernel
theorem fields_before_zero : ∀ f ∈ shaFields, f + 4 ≤ zeroHashesOffset := by decide

/-- The text byte at offset `k`: a routine byte, a zero-table byte, or 0. -/
def textByte (k : Nat) : UInt8 :=
  ((routineAt k).map (fun r => r.bytes[k - r.offset]!)).getD
    (if zeroHashesOffset ≤ k then zeroHashes[k - zeroHashesOffset]! else 0)

/-- The linked code over a data memory. -/
def linkedMem (link : Link) (data : Mem) : Mem :=
  writeSeg (writeSeg data link.base (fun k => loadedByte link k (textByte k)) textSize) link.sha
    (fun i => Crypto.X86_64.image[i]!.toBitVec) Crypto.X86_64.image.size

theorem linked_loaded (link : Link) (valid : link.Valid) (data : Mem) : Loaded link (linkedMem link data) := by
  have tv := valid.text
  have sv := valid.sha
  have ap := valid.apart
  have bl := link.base.isLt
  have sl := link.sha.isLt
  have textOff (k : Nat) (hk : k < textSize) :
      Crypto.X86_64.image.size ≤ (link.base + BitVec.ofNat 64 k - link.sha).toNat := by
    have ts : textSize = 0x2dc0 := rfl
    rw [delta_toNat, BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (a := link.base.toNat + k) (by omega)]
    rcases ap with c | c
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show 2 ^ 64 - link.sha.toNat + (link.base.toNat + k) = (link.base.toNat + k - link.sha.toNat) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro r member j hj
    have e := routines_end r member
    unfold linkedMem
    rw [writeSeg_outside _ _ _ _ _ (textOff _ (by omega))]
    have ts : textSize ≤ 2 ^ 64 := by unfold textSize; omega
    have hk : r.offset + j < textSize := by omega
    have := writeSeg_inside data link.base (fun k => loadedByte link k (textByte k)) textSize (r.offset + j) hk ts
    refine this.trans ?_
    have tb : textByte (r.offset + j) = r.bytes[j]! := by
      rw [textByte, routineAt_member member j hj, Option.map_some, Option.getD_some, Nat.add_sub_cancel_left]
    simp only [tb]
  · intro j hj
    have z := zero_fits
    unfold linkedMem
    rw [writeSeg_outside _ _ _ _ _ (textOff _ (by omega))]
    have ts : textSize ≤ 2 ^ 64 := by unfold textSize; omega
    have hk : zeroHashesOffset + j < textSize := by omega
    have := writeSeg_inside data link.base (fun k => loadedByte link k (textByte k)) textSize _ hk ts
    refine this.trans ?_
    have hnone : routineAt (zeroHashesOffset + j) = none := by
      unfold routineAt
      rw [List.find?_eq_none]
      intro r hr
      have := routines_before_zero r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt]
      omega
    have plainByte : loadedByte link (zeroHashesOffset + j) (textByte (zeroHashesOffset + j)) =
        (textByte (zeroHashesOffset + j)).toBitVec := by
      unfold loadedByte
      have : shaFields.find? (fun f => f ≤ zeroHashesOffset + j && zeroHashesOffset + j < f + 4) = none := by
        rw [List.find?_eq_none]
        intro f hf
        have := fields_before_zero f hf
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt]
        omega
      rw [this]
    have tb : textByte (zeroHashesOffset + j) = zeroHashes[j]! := by
      rw [textByte, hnone, Option.map_none, Option.getD_none, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    show loadedByte link (zeroHashesOffset + j) (textByte (zeroHashesOffset + j)) = _
    rw [plainByte, tb]
  · intro i hi
    unfold linkedMem
    rw [writeSeg_inside _ _ _ _ _ hi (by omega)]

end Ssz.X86_64
