import SszProofs.ARM64.ssz_active_fields_word.Call
import SszReference.Progressive.ActiveFields
import SszReference.Layout.Buffers

/-!
The memory the call of `ssz_active_fields_word` leaves, bit by bit: `clearOut` zeroes the 32 bytes at
`O`, `orAll` sets for each `flags` word the bit `p mod 8` of byte `p / 8` (`p = flags >> 8`).
`word_read` is the bit `j` of byte `b` of `out` after the call: it is set exactly when `8 b + j` is
one of the positions. `root_of_bits` ties these bits to `Reference.activeWordOf`.
-/

namespace Ssz.ARM64.ssz_active_fields_word

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.Reference (activeWordOf setActiveBit zeroNode ubit foldl_bits ubit_zero uint8_ext_bits)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem read8_write64_zero (m : Memory) (a p : BitVec 64) :
    (m.write64 a 0#64).read8 p = if (p - a).toNat < 8 then 0#8 else m.read8 p := by
  by_cases h : (p - a).toNat < 8
  · rw [if_pos h]
    obtain ⟨k, hk, hpk⟩ : ∃ k, k < 8 ∧ p = a + BitVec.ofNat 64 k :=
      ⟨(p - a).toNat, h, by rw [ofNat_toNat64']; bv_omega⟩
    subst hpk
    rw [read8_write64_at m a 0#64 k hk]
    first | simp | (interval_cases k <;> decide)
  · rw [if_neg h]
    exact read8_write64_out m a p 0#64 h

theorem clearOut_read (m : Memory) (O p : BitVec 64) :
    (clearOut m O).read8 p = if (p - O).toNat < 32 then 0#8 else m.read8 p := by
  unfold clearOut
  simp only [read8_write64_zero]
  split_ifs <;> first | (exfalso; bv_omega) | rfl

theorem idx_toNat (f : BitVec 64) : (idxOf f).toNat = (f >>> 8).toNat / 8 := by
  show ((f >>> 8) >>> 3).toNat = _
  first
    | (simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; done)
    | (simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega)

theorem r_toNat (f : BitVec 64) : (rOf f).toNat = (f >>> 8).toNat % 8 := by
  show ((f >>> 8) &&& 7#64).toNat = _
  rw [BitVec.toNat_and]
  have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
  rw [h7, Nat.and_two_pow_sub_one_eq_mod]
  try norm_num

theorem bit_table' : ∀ r j : Nat, r < 8 → j < 8 → (1#8 <<< r).getLsbD j = decide (j = r) := by
  have table : ∀ r : Fin 8, ∀ j : Fin 8, (1#8 <<< r.val).getLsbD j.val = decide (j.val = r.val) := by
    decide +kernel
  intro r j hr hj
  exact table ⟨r, hr⟩ ⟨j, hj⟩

theorem bitOf_get (f : BitVec 64) (j : Nat) (hj : j < 8) :
    (bitOf f).getLsbD j = decide (j = (f >>> 8).toNat % 8) := by
  show (1#8 <<< (rOf f).toNat).getLsbD j = _
  rw [bit_table' _ j (r_lt f) hj, r_toNat]

theorem orByte_read (M : Memory) (O f : BitVec 64) (i : Nat) (hi : i < 32) :
    (orByte M O f).read8 (O + BitVec.ofNat 64 i) =
      if (f >>> 8).toNat / 8 = i then M.read8 (O + BitVec.ofNat 64 i) ||| bitOf f
      else M.read8 (O + BitVec.ofNat 64 i) := by
  unfold orByte
  rw [read8_write8]
  have key : (O + BitVec.ofNat 64 i = addrOf O f) ↔ (f >>> 8).toNat / 8 = i := by
    constructor
    · intro h
      have h' : BitVec.ofNat 64 i = idxOf f := by
        have h2 : O + BitVec.ofNat 64 i = O + idxOf f := by
          rw [h]; unfold addrOf; rw [BitVec.shiftLeft_zero]
        exact (BitVec.add_right_inj O).mp h2
      have h3 := congrArg BitVec.toNat h'
      rw [idx_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h3
      omega
    · intro h
      have h' : idxOf f = BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        rw [idx_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact h
      unfold addrOf
      rw [BitVec.shiftLeft_zero, h']
  by_cases hc : (f >>> 8).toNat / 8 = i
  · have e := key.mpr hc
    rw [if_pos e, if_pos hc, ← e]
  · have e : ¬ (O + BitVec.ofNat 64 i = addrOf O f) := fun h => hc (key.mp h)
    rw [if_neg e, if_neg hc]

theorem orAll_read (O : BitVec 64) :
    ∀ (fl : List (BitVec 64)) (M : Memory), (∀ f ∈ fl, (f >>> 8).toNat < 256) → ∀ i j, i < 32 → j < 8 →
      ((orAll O M fl).read8 (O + BitVec.ofNat 64 i)).getLsbD j =
        ((M.read8 (O + BitVec.ofNat 64 i)).getLsbD j ||
          decide (i * 8 + j ∈ fl.map (fun f : BitVec 64 => (f >>> 8).toNat))) := by
  intro fl
  induction fl with
  | nil => intro M _ i j _ _; simp [orAll]
  | cons f rest ih =>
    intro M h i j hi hj
    have hr : ∀ g ∈ rest, (g >>> 8).toNat < 256 := fun g hg => h g (by simp [hg])
    rw [orAll, ih _ hr i j hi hj, orByte_read M O f i hi]
    by_cases hc : (f >>> 8).toNat / 8 = i
    · rw [if_pos hc, BitVec.getLsbD_or, bitOf_get f j hj]
      have e : (i * 8 + j = (f >>> 8).toNat) ↔ (j = (f >>> 8).toNat % 8) := by omega
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.map_cons, List.mem_cons]
      tauto
    · rw [if_neg hc]
      have e : ¬ (i * 8 + j = (f >>> 8).toNat) := by omega
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.map_cons, List.mem_cons]
      tauto

theorem word_read (m0 : Memory) (O : BitVec 64) (fl : List (BitVec 64)) (h : ∀ f ∈ fl, (f >>> 8).toNat < 256)
    (b j : Nat) (hb : b < 32) (hj : j < 8) :
    ((orAll O (clearOut m0 O) fl).read8 (O + BitVec.ofNat 64 b)).getLsbD j =
      decide (b * 8 + j ∈ fl.map (fun f : BitVec 64 => (f >>> 8).toNat)) := by
  have hin : (O + BitVec.ofNat 64 b - O).toNat < 32 := by bv_omega
  rw [orAll_read O fl _ h b j hb hj, clearOut_read, if_pos hin]
  simp

/-! ## The bits of `activeWordOf` -/

theorem word_bits (ps : List Nat) (hs : ∀ p ∈ ps, p < 256) :
    (activeWordOf ps).size = 32 ∧
      ∀ b i, b < 32 → i < 8 → ubit ((activeWordOf ps).get! b) i = decide (b * 8 + i ∈ ps) := by
  obtain ⟨hsz, hb⟩ := foldl_bits ps hs zeroNode (by simp [zeroNode, ByteArray.size])
  refine ⟨hsz, fun b i hb' hi => ?_⟩
  have h4 := hb b i hb' hi
  have h6 : ubit (zeroNode.get! b) i = false := by
    have : zeroNode.get! b = 0 := by
      have hb32 : b < (Array.replicate 32 (0 : UInt8)).size := by simp; omega
      simp only [zeroNode, ByteArray.get!]
      rw [getElem!_pos (Array.replicate 32 (0 : UInt8)) b hb32]
      simp
    rw [this, ubit_zero]
  unfold activeWordOf
  rw [h4, h6]
  simp

theorem root_of_bits (m' : Crypto.Baseline.Memory) (out : Nat) (ps : List Nat) (hs : ∀ p ∈ ps, p < 256)
    (h : ∀ b j, b < 32 → j < 8 →
      (m' (Ssz.Layout.addr (out + b))).getLsbD j = decide (b * 8 + j ∈ ps)) :
    Ssz.Layout.rootAt m' out = activeWordOf ps := by
  obtain ⟨hsz, hb⟩ := word_bits ps hs
  generalize activeWordOf ps = W at hsz hb ⊢
  cases W with
  | mk wd =>
    have hsz' : wd.size = 32 := hsz
    unfold Ssz.Layout.rootAt Ssz.Layout.bytesAt
    refine congrArg ByteArray.mk (Array.ext ?_ ?_)
    · simp [hsz']
    · intro b h1 h2
      have h3 : b < 32 := by simpa using h1
      have h5 : (ByteArray.mk wd).get! b = wd[b]'h2 := by
        simp only [ByteArray.get!]
        exact getElem!_pos wd b h2
      simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
      apply uint8_ext_bits
      intro i hi
      have h4 := hb b i h3 hi
      rw [h5] at h4
      rw [h4]
      exact h b i h3 hi

end Ssz.ARM64.ssz_active_fields_word
