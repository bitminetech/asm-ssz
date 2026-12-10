import SszProofs.RISCV64.ssz_level_root.Pre

/-! `ssz_level_root` at offset 0x48a: `li a0, SSZ_OK` and LEAVE 48. -/

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_root.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc)

local notation "ofN" => BitVec.ofNat 64

theorem listed_leave : ∀ k, k < 11 → localAt (0x48c + 2 * k) =
    some (.base (.scalar ⟨.load .double (savedReg k) 2 (BitVec.ofNat 64 (144 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_7c
  | 1, _ => exact at_7e
  | 2, _ => exact at_80
  | 3, _ => exact at_82
  | 4, _ => exact at_84
  | 5, _ => exact at_86
  | 6, _ => exact at_88
  | 7, _ => exact at_8a
  | 8, _ => exact at_8c
  | 9, _ => exact at_8e
  | 10, _ => exact at_90

/-- The accesses of the end. -/
def finAcc (base : Addr) (sp : Addr) : List Access :=
  [.fetch (base + ofN 0x48a) 2] ++ leaveAcc base 0x48c sp

theorem fin {base : Addr} {m0 : Memory} (placed : Placed base m0) {u : CPU} (auth : Auth m0 u.mem)
    (pc : u.pc = base + ofN 0x48a) (sp : Addr) (spNow : u.reg 2 = sp + -(ofN 144)) (big : 144 ≤ sp.toNat)
    (spA : sp.toNat % 16 = 0) (canR : ∀ j, 0 < j → j ≤ 96 → m0.canRead (sp - BitVec.ofNat 64 j) 1 = true) :
    ∃ t, Done base u t (finAcc base sp) 14 [] ∧ t.pc = u.mem.read64 (slot sp 0) &&& ~~~(1 : Addr) ∧
      t.reg 2 = sp ∧ (∀ k, k < 11 → t.reg (savedReg k) = u.mem.read64 (slot sp k)) ∧ t.reg 10 = 0 ∧
      (∀ x, x ≠ 2 → x ≠ 10 → (∀ k, k < 11 → x ≠ savedReg k) → t.reg x = u.reg x) ∧ t.mem = u.mem := by
  obtain ⟨u1, g1, p1, r1, m1⟩ := Ssz.RISCV64.Ops.addi 0 placed auth pc (by imgR) (by decide) at_7a
  have u12 : u1.reg 2 = u.reg 2 := by rw [r1]; rfl
  obtain ⟨t, g, pt, t2, tk, tx, tm⟩ := Ssz.RISCV64.FrameMacros.leave (F := 144) sp placed g1.auth p1 (by imgR)
    (by decide) (by decide) (by decide) (by omega) spA (by rw [u12, spNow]) listed_leave at_92 at_94 canR
  refine ⟨t, (g1.done g).cast rfl rfl rfl, ?_, t2, ?_, ?_, ?_, by rw [tm, m1]⟩
  · rw [pt, m1]
  · intro k hk; rw [tk k hk, m1]
  · have ne : ∀ k, k < 11 → (10 : Reg) ≠ savedReg k := by decide
    rw [tx 10 (by decide) ne, r1]; simp [CPU.reg]
  · intro x h2 h10 hs
    rw [tx x h2 hs, r1, if_neg h10]
    split
    · next z => subst z; simp [CPU.reg]
    · rfl

end Ssz.RISCV64.ssz_level_root
