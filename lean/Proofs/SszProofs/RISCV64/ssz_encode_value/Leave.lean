import SszProofs.RISCV64.ssz_encode_value.Elems60

/-! Label 90 of `ssz_encode_value` (0x310): `li a0, 0` and LEAVE 48. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc)
open Ssz.RISCV64.ssz_encode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

theorem listed_leave : ∀ k, k < 11 → localAt (0x312 + 2 * k) =
    some (.base (.scalar ⟨.load .double (savedReg k) 2 (BitVec.ofNat 64 (144 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_312
  | 1, _ => exact at_314
  | 2, _ => exact at_316
  | 3, _ => exact at_318
  | 4, _ => exact at_31a
  | 5, _ => exact at_31c
  | 6, _ => exact at_31e
  | 7, _ => exact at_320
  | 8, _ => exact at_322
  | 9, _ => exact at_324
  | 10, _ => exact at_326

theorem aligned_ret (addr : Addr) (even : addr.toNat % 2 = 0) : addr &&& ~~~(1 : Addr) = addr := by
  have bit0 : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [ones, BitVec.and_allOnes]

/-- The state at the return. -/
structure Ends (e : Env) (t : CPU) : Prop where
  pc : t.pc = e.cpu.reg 1
  sp : t.reg 2 = e.cpu.reg 2
  saved : ∀ r ∈ Machine.calleeSaved, t.reg r = e.cpu.reg r

theorem saved_regs {e : Env} {t : CPU} {M : Memory}
    (hk : ∀ k, k < 11 → t.reg (savedReg k) = M.read64 (slot (e.cpu.reg 2) k))
    (hM : ∀ k, k < 11 → M.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k))
    (h8 : t.reg 8 = e.cpu.reg 8) (h27 : t.reg 27 = e.cpu.reg 27) :
    ∀ r ∈ Machine.calleeSaved, t.reg r = e.cpu.reg r := by
  intro r hr
  simp only [Machine.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h8
  · rw [show (9 : Reg) = savedReg 1 from rfl, hk 1 (by omega), hM 1 (by omega)]
  · rw [show (18 : Reg) = savedReg 2 from rfl, hk 2 (by omega), hM 2 (by omega)]
  · rw [show (19 : Reg) = savedReg 3 from rfl, hk 3 (by omega), hM 3 (by omega)]
  · rw [show (20 : Reg) = savedReg 4 from rfl, hk 4 (by omega), hM 4 (by omega)]
  · rw [show (21 : Reg) = savedReg 5 from rfl, hk 5 (by omega), hM 5 (by omega)]
  · rw [show (22 : Reg) = savedReg 6 from rfl, hk 6 (by omega), hM 6 (by omega)]
  · rw [show (23 : Reg) = savedReg 7 from rfl, hk 7 (by omega), hM 7 (by omega)]
  · rw [show (24 : Reg) = savedReg 8 from rfl, hk 8 (by omega), hM 8 (by omega)]
  · rw [show (25 : Reg) = savedReg 9 from rfl, hk 9 (by omega), hM 9 (by omega)]
  · rw [show (26 : Reg) = savedReg 10 from rfl, hk 10 (by omega), hM 10 (by omega)]
  · exact h27

/-- `li a0, 0` and LEAVE 48 from label 90 to the return. -/
theorem finish {C : Call} {e : Env} {m' : Bytes} (g : Good C e m') {W : ByteArray} {H : Nat → Prop}
    (pl : Placed C.base e.cpu.mem) {s : CPU}
    (st : E.St C.base e.cpu.mem 0x310 (viewEnd C e m') (Inv C e m' W H) s) :
    ∃ t, Done C.base s t (.fetch (C.base + ofN 0x310) 2 :: leaveAcc C.base 0x312 C.sp) 14 [] ∧
      t.reg 10 = 0 ∧ Ends e t ∧ t.mem = s.mem := by
  have big := g.big
  have hB := g.hB
  have sp := span_ge
  obtain ⟨u, gu, pu, ru, mu⟩ := Ssz.RISCV64.Ops.addi 0 pl st.auth st.pc (by omega) (by decide) at_310
  have u2 : u.reg 2 = C.sp + -(ofN 144) := by
    rw [ru, if_neg (by decide), if_neg (by decide)]; exact st.known 2 _ rfl
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (C.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    refine (g.adm.stackPerm _ ?_).1
    unfold Machine.stack; rw [g.sp]; generalize C.sp = sp at *; bv_omega
  obtain ⟨t, dT, tpc, t2, tk, tx, tm⟩ := Ssz.RISCV64.FrameMacros.leave (N := 0x312) (F := 144) C.sp pl gu.auth
    (pu.trans (by congr 2)) (by omega) (by decide) (by decide) (by decide) (by omega) big.2 u2 listed_leave
    at_328 at_32a canR
  have D0 := gu.done dT
  have hM : ∀ k, k < 11 → u.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k) := by
    intro k hk; rw [mu, g.sp]; exact st.mem.fr k hk
  refine ⟨t, D0.cast rfl rfl rfl, ?_, ⟨?_, by rw [t2, g.sp], ?_⟩, by rw [tm, mu]⟩
  · rw [tx 10 (by decide) (fun k hk => by
      have : ∀ k < 11, (10 : Reg) ≠ savedReg k := by decide
      exact this k hk), ru]; simp [CPU.reg]
  · rw [tpc, ← g.sp, hM 0 (by omega)]; exact aligned_ret _ g.adm.raEven
  · refine saved_regs (fun k hk => by rw [tk k hk, g.sp]) hM ?_ ?_
    · rw [tx 8 (by decide) (fun k hk => by
        have : ∀ k < 11, (8 : Reg) ≠ savedReg k := by decide
        exact this k hk), ru, if_neg (by decide), if_neg (by decide)]
      exact st.known 8 _ rfl
    · rw [tx 27 (by decide) (fun k hk => by
        have : ∀ k < 11, (27 : Reg) ≠ savedReg k := by decide
        exact this k hk), ru, if_neg (by decide), if_neg (by decide)]
      exact st.known 27 _ rfl

end Ssz.RISCV64.ssz_encode_value
