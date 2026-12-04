import SszProofs.RISCV64.ssz_child_level.ToCall

/-! After the call of `ssz_value_level` (offset 0x314): `li a0, SSZ_OK`, the jump over the gap status and LEAVE 32; and the gap exit (offset 0x318): `li a0, SSZ_PATH_INTO_GAP` and LEAVE 32. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.RISCV64
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_child_level.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc)

local notation "ofN" => BitVec.ofNat 64

theorem listed_leave : ∀ k, k < 11 → localAt (0x31a + 2 * k) =
    some (.base (.scalar ⟨.load .double (savedReg k) 2 (BitVec.ofNat 64 (128 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_fa
  | 1, _ => exact at_fc
  | 2, _ => exact at_fe
  | 3, _ => exact at_100
  | 4, _ => exact at_102
  | 5, _ => exact at_104
  | 6, _ => exact at_106
  | 7, _ => exact at_108
  | 8, _ => exact at_10a
  | 9, _ => exact at_10c
  | 10, _ => exact at_10e

/-- `j imm`. -/
theorem jmp {base : Addr} {m0 : Memory} {s : CPU} {N k T : Nat} {imm : Addr} (placed : Placed base m0)
    (auth : Auth m0 s.mem) (pc : s.pc = base + BitVec.ofNat 64 N) (hN : N + k ≤ imageSpan) (even : N % 2 = 0)
    (listed : localAt N = some (.base (.scalar ⟨.jump imm, k⟩))) (ht : BitVec.ofNat 64 N + imm = BitVec.ofNat 64 T) :
    ∃ t, Seg base m0 s 0 t 0 [.fetch (base + BitVec.ofNat 64 N) k] 1 [] ∧
      t.pc = base + BitVec.ofNat 64 T ∧ (∀ x, t.reg x = s.reg x) ∧ t.mem = s.mem := by
  have e : (Ssz.RISCV64.Op.base (.scalar ⟨.jump imm, k⟩)).accesses s = [.fetch s.pc k] := rfl
  have g := Seg.plain (base := base) 0 auth (by
    rw [pc, Ssz.RISCV64.Ops.off_toNat base (by have := Ssz.RISCV64.Ops.span_small placed; omega)]; exact listed)
    (by rw [e, pc]; simp [Ssz.RISCV64.Ops.fetch_ok placed hN even]) rfl
  rw [e, pc] at g
  refine ⟨_, g, ?_, fun x => rfl, rfl⟩
  show s.pc + imm = _
  rw [pc, BitVec.add_assoc, ht]

/-- The accesses after the call. -/
def finAcc (base : Addr) (sp : Addr) : List Access :=
  [.fetch (base + ofN 0x314) 2, .fetch (base + ofN 0x316) 2] ++ leaveAcc base 0x31a sp

theorem fin {base : Addr} {m0 : Memory} (placed : Placed base m0) {u : CPU} (auth : Auth m0 u.mem)
    (pc : u.pc = base + ofN 0x314) (sp : Addr) (spNow : u.reg 2 = sp + -(ofN 128)) (big : 128 ≤ sp.toNat)
    (spA : sp.toNat % 16 = 0) (canR : ∀ j, 0 < j → j ≤ 96 → m0.canRead (sp - BitVec.ofNat 64 j) 1 = true) :
    ∃ t, Done base u t (finAcc base sp) 15 [] ∧ t.pc = u.mem.read64 (slot sp 0) &&& ~~~(1 : Addr) ∧
      t.reg 2 = sp ∧ (∀ k, k < 11 → t.reg (savedReg k) = u.mem.read64 (slot sp k)) ∧ t.reg 10 = 0 ∧
      (∀ x, x ≠ 2 → x ≠ 10 → (∀ k, k < 11 → x ≠ savedReg k) → t.reg x = u.reg x) ∧ t.mem = u.mem := by
  obtain ⟨u1, g1, p1, r1, m1⟩ := Ssz.RISCV64.Ops.addi 0 placed auth pc (by img) (by decide) at_f4
  obtain ⟨u2, g2, p2, r2, m2⟩ := jmp (T := 0x31a) placed g1.auth p1 (by img) (by decide) at_f6 (by decide)
  have u2_2 : u2.reg 2 = u.reg 2 := by rw [r2, r1]; rfl
  obtain ⟨t, g, pt, t2, tk, tx, tm⟩ := Ssz.RISCV64.FrameMacros.leave (F := 128) sp placed g2.auth p2 (by img)
    (by decide) (by decide) (by decide) (by omega) spA (by rw [u2_2, spNow]) listed_leave at_110 at_112 canR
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

/-- The accesses of the gap exit. -/
def finGapAcc (base : Addr) (sp : Addr) : List Access :=
  [.fetch (base + ofN 0x318) 2] ++ leaveAcc base 0x31a sp

/-- The gap exit: `li a0, SSZ_PATH_INTO_GAP` and LEAVE. -/
theorem finGap {base : Addr} {m0 : Memory} (placed : Placed base m0) {u : CPU} (auth : Auth m0 u.mem)
    (pc : u.pc = base + ofN 0x318) (sp : Addr) (spNow : u.reg 2 = sp + -(ofN 128)) (big : 128 ≤ sp.toNat)
    (spA : sp.toNat % 16 = 0) (canR : ∀ j, 0 < j → j ≤ 96 → m0.canRead (sp - BitVec.ofNat 64 j) 1 = true) :
    ∃ t, Done base u t (finGapAcc base sp) 14 [] ∧ t.pc = u.mem.read64 (slot sp 0) &&& ~~~(1 : Addr) ∧
      t.reg 2 = sp ∧ (∀ k, k < 11 → t.reg (savedReg k) = u.mem.read64 (slot sp k)) ∧ t.reg 10 = 0x1b ∧
      (∀ x, x ≠ 2 → x ≠ 10 → (∀ k, k < 11 → x ≠ savedReg k) → t.reg x = u.reg x) ∧ t.mem = u.mem := by
  obtain ⟨u1, g1, p1, r1, m1⟩ := Ssz.RISCV64.Ops.addi 0 placed auth pc (by img) (by decide) at_f8
  have u12 : u1.reg 2 = u.reg 2 := by rw [r1]; rfl
  obtain ⟨t, g, pt, t2, tk, tx, tm⟩ := Ssz.RISCV64.FrameMacros.leave (F := 128) sp placed g1.auth p1 (by img)
    (by decide) (by decide) (by decide) (by omega) spA (by rw [u12, spNow]) listed_leave at_110 at_112 canR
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

end Ssz.RISCV64.ssz_child_level
