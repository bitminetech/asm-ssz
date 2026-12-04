import SszProofs.RISCV64.ssz_subtree_root.Fin
import SszProofs.RISCV64.Copy32

/-! `ssz_subtree_root`: a COPY32 of 32 bytes from `S` to `D` (`copyStep`), checked against the
footprint, keeping `Chg`, with the copied root. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Copy32 (copyAcc copyWrites Apart32)

local notation "ofN" => BitVec.ofNat 64

theorem addr3 {S : Nat} (hS : S + 32 ≤ 2 ^ 64) (k : Addr) (hk : k.toNat ≤ 24) {i : Nat} (hi : i < 8) :
    (ofN S + k + ofN i).toNat = S + k.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_add, toNat_of (by omega), toNat_of (by omega)]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem addr2 {S : Nat} (hS : S + 32 ≤ 2 ^ 64) {i : Nat} (hi : i < 32) : (ofN S + ofN i).toNat = S + i := by
  rw [BitVec.toNat_add, toNat_of (by omega), toNat_of (by omega), Nat.mod_eq_of_lt (by omega)]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- **A COPY32.** -/
theorem copyStep (adm : Adm b e m a) {s : CPU} {N : Nat} (pc : s.pc = e.base + ofN N) (hN : N + 32 ≤ imageSpan)
    (even : N % 2 = 0) {src dst : Reg} (srcOk : src ≠ 16 ∧ src ≠ 17) (dstOk : dst ≠ 16 ∧ dst ≠ 17)
    (l0 : localAt N = some (.base (.scalar ⟨.load .double 16 src 0, 4⟩)))
    (l1 : localAt (N + 4) = some (.base (.scalar ⟨.load .double 17 src 8, 4⟩)))
    (l2 : localAt (N + 8) = some (.base (.scalar ⟨.store .double 16 dst 0, 4⟩)))
    (l3 : localAt (N + 12) = some (.base (.scalar ⟨.store .double 17 dst 8, 4⟩)))
    (l4 : localAt (N + 16) = some (.base (.scalar ⟨.load .double 16 src 16, 4⟩)))
    (l5 : localAt (N + 20) = some (.base (.scalar ⟨.load .double 17 src 24, 4⟩)))
    (l6 : localAt (N + 24) = some (.base (.scalar ⟨.store .double 16 dst 16, 4⟩)))
    (l7 : localAt (N + 28) = some (.base (.scalar ⟨.store .double 17 dst 24, 4⟩)))
    {S D : Nat} (rs : s.reg src = ofN S) (rd : s.reg dst = ofN D) (sF : S + 32 ≤ 2 ^ 64) (dF : D + 32 ≤ 2 ^ 64)
    (sA : S % 8 = 0) (dA : D % 8 = 0) (ap : S + 32 ≤ D ∨ D + 32 ≤ S)
    (hS : ∀ p, Within S 32 p → readable m a p ∨ writable m a p) (hD : ∀ p, Within D 32 p → writable m a p)
    (au : Auth e.cpu.mem s.mem) (chg : Chg b e (writable m a) m s.mem) :
    ∃ t A, Seg e.base e.cpu.mem s 0 t 0 A 8 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ t.pc = e.base + ofN (N + 32) ∧
      (∀ x, x ≠ 16 → x ≠ 17 → t.reg x = s.reg x) ∧ Auth e.cpu.mem t.mem ∧ Chg b e (writable m a) m t.mem ∧
      (∀ p, ¬Within D 32 p → t.mem.read8 p = s.mem.read8 p) ∧
      rootAt (fun p => t.mem.read8 p) D = rootAt (fun p => s.mem.read8 p) S := by
  have inS : ∀ (k : Addr), k.toNat ≤ 24 → ∀ i < 8, Within S 32 (ofN S + k + ofN i) := by
    intro k hk i hi; unfold Within; rw [addr3 sF k hk hi]; omega
  have inD : ∀ (k : Addr), k.toNat ≤ 24 → ∀ i < 8, Within D 32 (ofN D + k + ofN i) := by
    intro k hk i hi; unfold Within; rw [addr3 dF k hk hi]; omega
  have ap32 : Apart32 (s.reg src) (s.reg dst) := by
    rw [rs, rd]; unfold Apart32; rw [toNat_of (by omega), toNat_of (by omega)]; omega
  have canR : ∀ i < 32, e.cpu.mem.canRead (s.reg src + ofN i) 1 = true := by
    intro i hi
    have hw : Within S 32 (ofN S + ofN i) := by unfold Within; rw [addr2 sF hi]; omega
    rw [rs]
    rcases hS _ hw with h | h
    · exact adm.readPerm _ h
    · exact (adm.writePerm _ h).1
  have canW : ∀ i < 32, e.cpu.mem.canWrite (s.reg dst + ofN i) 1 = true := by
    intro i hi
    have hw : Within D 32 (ofN D + ofN i) := by unfold Within; rw [addr2 dF hi]; omega
    rw [rd]; exact (adm.writePerm _ (hD _ hw)).2
  obtain ⟨t, g, tpc, treg, tmem⟩ := Ssz.RISCV64.Copy32.copy32 0 adm.placed au pc hN even srcOk dstOk l0 l1 l2 l3 l4 l5
    l6 l7 ap32 (by rw [rs, toNat_of (by omega)]; exact sA) (by rw [rd, toNat_of (by omega)]; exact dA) canR canW
  rw [rs, rd] at g tmem
  refine ⟨t, _, g, ?_, tpc, treg, g.auth, ?_, ?_, ?_⟩
  · intro x hx
    simp only [copyAcc, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Footprint.ok_fetch _ _
      | (apply Footprint.ok_read; intro i hi _ _; exact hS _ (inS _ (by decide) i hi))
      | (apply Footprint.ok_write; intro i hi _ _; exact hD _ (inD _ (by decide) i hi))
  · rw [tmem]
    apply Chg.writesW chg
    intro w hw i hi
    simp only [copyWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact Or.inr (hD _ (inD _ (by decide) i hi))
  · intro p hp
    rw [tmem]
    apply Ssz.RISCV64.Copy32.copy_read8_out _ _ _ _ (by rw [toNat_of (by omega)]; omega)
    rw [toNat_of (by omega)]
    exact hp
  · rw [Ssz.RISCV64.MerkleRec.rootAt_eq_of (f := fun t => byteAt (fun p => s.mem.read8 p) (S + t)) (fun i hi => ?_)]
    · exact (Ssz.RISCV64.MerkleRec.rootAt_eq_of (fun _ _ => rfl)).symm
    · unfold byteAt addr
      simp only [BitVec.ofNat_add]
      rw [tmem, Ssz.RISCV64.Copy32.copy_read8_in _ _ _ (by rw [toNat_of (by omega)]; omega) hi]

end

end Ssz.RISCV64.ssz_subtree_root
