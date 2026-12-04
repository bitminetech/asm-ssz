import SszProofs.RISCV64.ssz_serialize.Pre
import SszProofs.RISCV64.ssz_serialize_size.Fin

/-! The two ends of `ssz_serialize`: `BUFFER_TOO_SMALL` (linked 0x4da) and `SSZ_OK` after
the second call (0x4d6), both through LEAVE 48. -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_serialize.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc)

local notation "ofN" => BitVec.ofNat 64

theorem listed_leave : ∀ k, k < 11 → localAt (0x4dc + 2 * k) =
    some (.base (.scalar ⟨.load .double (savedReg k) 2 (BitVec.ofNat 64 (144 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_dc
  | 1, _ => exact at_de
  | 2, _ => exact at_e0
  | 3, _ => exact at_e2
  | 4, _ => exact at_e4
  | 5, _ => exact at_e6
  | 6, _ => exact at_e8
  | 7, _ => exact at_ea
  | 8, _ => exact at_ec
  | 9, _ => exact at_ee
  | 10, _ => exact at_f0

/-- The `BUFFER_TOO_SMALL` end: `li a0, 1` and LEAVE. -/
theorem finSmall {base : Addr} {m0 : Memory} (placed : Placed base m0) {u : CPU} (auth : Auth m0 u.mem)
    (pc : u.pc = base + ofN 0x4da) (sp : Addr) (spNow : u.reg 2 = sp + -(ofN 144)) (big : 144 ≤ sp.toNat)
    (spA : sp.toNat % 16 = 0) (canR : ∀ j, 0 < j → j ≤ 96 → m0.canRead (sp - BitVec.ofNat 64 j) 1 = true) :
    ∃ t, Done base u t ([.fetch (base + ofN 0x4da) 2] ++ leaveAcc base 0x4dc sp) 14 [] ∧
      t.pc = u.mem.read64 (slot sp 0) &&& ~~~(1 : Addr) ∧
      t.reg 2 = sp ∧ (∀ k, k < 11 → t.reg (savedReg k) = u.mem.read64 (slot sp k)) ∧ t.reg 10 = 1 ∧
      (∀ x, x ≠ 2 → x ≠ 10 → (∀ k, k < 11 → x ≠ savedReg k) → t.reg x = u.reg x) ∧ t.mem = u.mem := by
  obtain ⟨u1, g1, p1, r1, m1⟩ := Ssz.RISCV64.Ops.addi 0 placed auth pc (by imgT) (by decide) at_da
  have u12 : u1.reg 2 = u.reg 2 := by rw [r1]; rfl
  obtain ⟨t, g, pt, t2, tk, tx, tm⟩ := Ssz.RISCV64.FrameMacros.leave (F := 144) sp placed g1.auth p1 (by imgT)
    (by decide) (by decide) (by decide) (by omega) spA (by rw [u12, spNow]) listed_leave at_f2 at_f4 canR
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

/-- The `SSZ_OK` end after the second call: `li a0, 0`, the jump and LEAVE. -/
theorem finOk {base : Addr} {m0 : Memory} (placed : Placed base m0) {u : CPU} (auth : Auth m0 u.mem)
    (pc : u.pc = base + ofN 0x4d6) (sp : Addr) (spNow : u.reg 2 = sp + -(ofN 144)) (big : 144 ≤ sp.toNat)
    (spA : sp.toNat % 16 = 0) (canR : ∀ j, 0 < j → j ≤ 96 → m0.canRead (sp - BitVec.ofNat 64 j) 1 = true) :
    ∃ t, Done base u t ([.fetch (base + ofN 0x4d6) 2, .fetch (base + ofN 0x4d8) 2] ++ leaveAcc base 0x4dc sp) 15 [] ∧
      t.pc = u.mem.read64 (slot sp 0) &&& ~~~(1 : Addr) ∧
      t.reg 2 = sp ∧ (∀ k, k < 11 → t.reg (savedReg k) = u.mem.read64 (slot sp k)) ∧ t.reg 10 = 0 ∧
      (∀ x, x ≠ 2 → x ≠ 10 → (∀ k, k < 11 → x ≠ savedReg k) → t.reg x = u.reg x) ∧ t.mem = u.mem := by
  obtain ⟨u1, g1, p1, r1, m1⟩ := Ssz.RISCV64.Ops.addi 0 placed auth pc (by imgT) (by decide) at_d6
  obtain ⟨u2, g2, p2, r2, m2⟩ := ssz_serialize_size.jmp (T := 0x4dc) placed g1.auth p1 (by imgT) (by decide) at_d8
    (by decide)
  have u2_2 : u2.reg 2 = u.reg 2 := by rw [r2, r1]; rfl
  obtain ⟨t, g, pt, t2, tk, tx, tm⟩ := Ssz.RISCV64.FrameMacros.leave (F := 144) sp placed g2.auth p2 (by imgT)
    (by decide) (by decide) (by decide) (by omega) spA (by rw [u2_2, spNow]) listed_leave at_f2 at_f4 canR
  refine ⟨t, ((g1.trans g2).done g).cast rfl rfl rfl, ?_, t2, ?_, ?_, ?_, by rw [tm, m2, m1]⟩
  · rw [pt, m2, m1]
  · intro k hk; rw [tk k hk, m2, m1]
  · have ne : ∀ k, k < 11 → (10 : Reg) ≠ savedReg k := by decide
    rw [tx 10 (by decide) ne, r2, r1]; simp [CPU.reg]
  · intro x h2 h10 hs
    rw [tx x h2 hs, r2, r1, if_neg h10]
    split
    · next z => subst z; simp [CPU.reg]
    · rfl

end Ssz.RISCV64.ssz_serialize
