import SszProofs.RISCV64.MerkleRecRun
import SszReference.Reference.LevelWalk

/-! Byte facts of the recursive Merkle helpers: the 32-byte length word that
`ssz_level_root` builds on its stack is `mixinBytes length`. -/

namespace Ssz.RISCV64.MerkleRec

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference (mixinBytes)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Machine (Bytes Address)

local notation "ofN" => BitVec.ofNat 64

theorem rootAt_mixin {m : Bytes} {x len : Nat}
    (h : ∀ t, t < 32 → m (ofN (x + t)) = if t < 8 then BitVec.ofNat 8 (len / 256 ^ t) else 0) :
    rootAt m x = mixinBytes len := by
  unfold rootAt bytesAt mixinBytes
  congr 2
  apply List.map_congr_left
  intro t ht
  simp only [List.mem_range] at ht
  unfold byteAt
  rw [h t ht]
  split <;> rfl

/-- The bytes of a 64-bit store. -/
theorem read8_write64_byte (M : Memory) (a v : Addr) {t : Nat} (ht : t < 8) :
    (M.write64 a v).read8 (a + ofN t) = BitVec.ofNat 8 (v.toNat / 256 ^ t) := by
  rw [Ssz.RISCV64.Bytes.read8_write64, Ssz.RISCV64.Bytes.offset_toNat a (by omega), if_pos ht]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    show 256 ^ t = 2 ^ (8 * t) by rw [Nat.pow_mul]]

/-- Four stores of `len, 0, 0, 0` at `x` give the length word. -/
theorem rootAt_mixin_writes (M : Memory) (W : List (Addr × Addr)) {x len : Nat} (hx : x + 32 ≤ 2 ^ 64)
    (hl : len < 2 ^ 64) :
    rootAt (fun p => (writes M (W ++ [(ofN x, ofN len), (ofN x + ofN 8, 0), (ofN x + ofN 16, 0), (ofN x + ofN 24, 0)])).read8 p) x =
      mixinBytes len := by
  apply rootAt_mixin
  intro t ht
  simp only [Ssz.RISCV64.Mem.writes_append, Ssz.RISCV64.Mem.writes_cons, Ssz.RISCV64.Mem.writes_nil]
  generalize writes M W = M0
  have hx' : ∀ k, k < 32 → ofN (x + k) = ofN x + ofN k := fun k _ => BitVec.ofNat_add x k
  rw [hx' t ht]
  have nb : ∀ (k : Nat), k ≤ 24 → k + 8 ≤ t ∨ t < k → 8 ≤ (ofN x + ofN t - (ofN x + ofN k)).toNat := by
    intro k hk h; bv_omega
  by_cases h8 : t < 8
  · rw [if_pos h8]
    rw [Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (by have := nb 24 (by omega) (Or.inr (by omega)); exact this),
      Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (by have := nb 16 (by omega) (Or.inr (by omega)); exact this),
      Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (by have := nb 8 (by omega) (Or.inr (by omega)); exact this),
      read8_write64_byte _ _ _ h8, toNat_of hl]
  · rw [if_neg h8]
    have z : ∀ (M' : Memory) (k : Nat), k ≤ 24 → k ≤ t → t < k + 8 →
        (M'.write64 (ofN x + ofN k) 0).read8 (ofN x + ofN t) = 0 := by
      intro M' k hk h1 h2
      have e : ofN x + ofN t = (ofN x + ofN k) + ofN (t - k) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add k, Nat.add_sub_cancel' h1]
      rw [e, read8_write64_byte _ _ _ (by omega)]; simp
    by_cases h16 : t < 16
    · rw [Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (nb 24 (by omega) (Or.inr (by omega))),
        Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (nb 16 (by omega) (Or.inr (by omega)))]
      exact z _ 8 (by omega) (by omega) (by omega)
    · by_cases h24 : t < 24
      · rw [Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (nb 24 (by omega) (Or.inr (by omega)))]
        exact z _ 16 (by omega) (by omega) (by omega)
      · exact z _ 24 (by omega) (by omega) (by omega)

theorem rootAt_mixin_writes' (M : Memory) (W : List (Addr × Addr)) {x len : Nat} (hx : x + 32 ≤ 2 ^ 64)
    (hl : len < 2 ^ 64) {A0 A1 A2 A3 : Addr} (h0 : A0 = ofN x) (h1 : A1 = ofN x + ofN 8) (h2 : A2 = ofN x + ofN 16)
    (h3 : A3 = ofN x + ofN 24) :
    rootAt (fun p => (writes M (W ++ [(A0, ofN len), (A1, 0), (A2, 0), (A3, 0)])).read8 p) x = mixinBytes len := by
  subst h0 h1 h2 h3; exact rootAt_mixin_writes M W hx hl

theorem rootAt_mixin_nested (M : Memory) {x len : Nat} (hx : x + 32 ≤ 2 ^ 64)
    (hl : len < 2 ^ 64) {A0 A1 A2 A3 : Addr} (h0 : A0 = ofN x) (h1 : A1 = ofN x + ofN 8) (h2 : A2 = ofN x + ofN 16)
    (h3 : A3 = ofN x + ofN 24) :
    rootAt (fun p => (writes M ([] ++ [(A0, ofN len)] ++ [(A1, 0)] ++ [(A2, 0)] ++ [(A3, 0)])).read8 p) x =
      mixinBytes len := by
  have e : ([] ++ [(A0, ofN len)] ++ [(A1, 0)] ++ [(A2, 0)] ++ [(A3, 0)] : List (Addr × Addr)) =
      [] ++ [(A0, ofN len), (A1, 0), (A2, 0), (A3, 0)] := by simp
  rw [e]; exact rootAt_mixin_writes' M [] hx hl h0 h1 h2 h3

theorem rootAt_eq_of {m : Bytes} {x : Nat} {f : Nat → UInt8} (h : ∀ t, t < 32 → byteAt m (x + t) = f t) :
    rootAt m x = ⟨((List.range 32).map f).toArray⟩ := by
  unfold rootAt bytesAt
  congr 2
  apply List.map_congr_left
  intro t ht
  exact h t (List.mem_range.mp ht)

end Ssz.RISCV64.MerkleRec
