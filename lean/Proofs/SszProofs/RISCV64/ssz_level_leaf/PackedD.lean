import SszProofs.RISCV64.ssz_level_leaf.PackedC

/-! `ssz_level_leaf` on a packed level: the bytes of `out` after the copy. -/

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (packedCopyCount packedLeafWalk leafWalk leafWalkFields)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)

local notation "ofN" => BitVec.ofNat 64

theorem far8 (o : Addr) {t k : Nat} (ht : t < 32) (hk : k ≤ 24) (h : k + 8 ≤ t ∨ t < k) :
    8 ≤ (o + ofN t - (o + ofN k)).toNat := by bv_omega

theorem near8 (o : Addr) {t k : Nat} (ht : t < 32) (hk : k ≤ 24) (h1 : k ≤ t) (h2 : t < k + 8) :
    (o + ofN t - (o + ofN k)).toNat < 8 := by bv_omega

theorem zero_byte (M : Memory) (o : Addr) {t : Nat} (ht : t < 32) :
    ((((M.write64 (o + 0x0) 0).write64 (o + 0x8) 0).write64 (o + 0x10) 0).write64 (o + 0x18) 0).read8 (o + ofN t) = 0 := by
  have c : ∀ (M' : Memory) (k : Nat), k ≤ 24 → k ≤ t → t < k + 8 → (M'.write64 (o + ofN k) 0).read8 (o + ofN t) = 0 := by
    intro M' k hk h1 h2
    rw [Ssz.RISCV64.Bytes.read8_write64, if_pos (near8 o ht hk h1 h2)]; simp
  have f : ∀ (M' : Memory) (k : Nat) (v : Addr), k ≤ 24 → (k + 8 ≤ t ∨ t < k) →
      (M'.write64 (o + ofN k) v).read8 (o + ofN t) = M'.read8 (o + ofN t) := fun M' k v hk h =>
    Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (far8 o ht hk h)
  show ((((M.write64 (o + ofN 0) 0).write64 (o + ofN 8) 0).write64 (o + ofN 16) 0).write64 (o + ofN 24) 0).read8 (o + ofN t) = 0
  by_cases h24 : 24 ≤ t
  · exact c _ 24 (by omega) h24 (by omega)
  · rw [f _ 24 _ (by omega) (Or.inr (by omega))]
    by_cases h16 : 16 ≤ t
    · exact c _ 16 (by omega) h16 (by omega)
    · rw [f _ 16 _ (by omega) (Or.inr (by omega))]
      by_cases h8 : 8 ≤ t
      · exact c _ 8 (by omega) h8 (by omega)
      · rw [f _ 8 _ (by omega) (Or.inr (by omega))]
        exact c _ 0 (by omega) (by omega) (by omega)

theorem wz_read_out (c : CPU) (out : Nat) {t : Nat} (ht : t < 32) :
    (writes c.mem (Wz c out)).read8 (ofN out + ofN t) = 0 := by
  unfold Wz
  simp only [Ssz.RISCV64.Mem.writes_append, Ssz.RISCV64.Mem.writes_cons, Ssz.RISCV64.Mem.writes_nil]
  exact zero_byte _ _ ht

end Ssz.RISCV64.ssz_level_leaf

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (packedCopyCount packedLeafWalk leafWalk leafWalkFields)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)

local notation "ofN" => BitVec.ofNat 64

theorem cpyAcc_mem {base src dst : Addr} : ∀ r j x, x ∈ cpyAcc base src dst j r →
    (∃ ad k, x = .fetch ad k) ∨ ∃ i, j ≤ i ∧ i < j + r ∧ (x = .read (src + ofN i) .byte ∨ x = .write (dst + ofN i) .byte)
  | 0, j, x, h => by simp [cpyAcc] at h; exact Or.inl ⟨_, _, h⟩
  | r + 1, j, x, h => by
    simp only [cpyAcc, List.cons_append, List.nil_append, List.mem_cons] at h
    rcases h with h | h | h | h | h | h | h | h | h | h
    · exact Or.inl ⟨_, _, h⟩
    · exact Or.inl ⟨_, _, h⟩
    · exact Or.inr ⟨j, le_refl _, by omega, Or.inl h⟩
    · exact Or.inl ⟨_, _, h⟩
    · exact Or.inr ⟨j, le_refl _, by omega, Or.inr h⟩
    · exact Or.inl ⟨_, _, h⟩
    · exact Or.inl ⟨_, _, h⟩
    · exact Or.inl ⟨_, _, h⟩
    · exact Or.inl ⟨_, _, h⟩
    · rcases cpyAcc_mem r (j + 1) x h with h' | ⟨i, h1, h2, h3⟩
      · exact Or.inl h'
      · exact Or.inr ⟨i, by omega, by omega, h3⟩

end Ssz.RISCV64.ssz_level_leaf
