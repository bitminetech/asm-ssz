import SszProofs.RISCV64.ssz_encode_value.Elems60

/-! Label 90 of `ssz_encode_value` (0x1340): `li a0, 0` and LEAVE 48. -/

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
open Ssz.RISCV64.ssz_child_level (regsOf)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

theorem listed_leave : ∀ k, k < 11 → localAt (0x134c + 2 * k) =
    some (.base (.scalar ⟨.load .double (savedReg k) 2 (BitVec.ofNat 64 (144 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_33c
  | 1, _ => exact at_33e
  | 2, _ => exact at_340
  | 3, _ => exact at_342
  | 4, _ => exact at_344
  | 5, _ => exact at_346
  | 6, _ => exact at_348
  | 7, _ => exact at_34a
  | 8, _ => exact at_34c
  | 9, _ => exact at_34e
  | 10, _ => exact at_350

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

/-- LEAVE 48 from label 299 to the return, with `a0 = v`. -/
theorem finish {C : Call} {e : Env} {m' : Bytes} (g : Good C e m') {W : ByteArray} {H : Nat → Prop} {v : Nat}
    (pl : Placed C.base e.cpu.mem) {s : CPU}
    (st : E.St C.base e.cpu.mem exitN (viewF C v e m') (Inv C e m' W H) s) :
    ∃ t, Done C.base s t (leaveAcc C.base 0x134c C.sp) 13 [] ∧
      t.reg 10 = ofN v ∧ Ends e t ∧ t.mem = s.mem := by
  have big := g.big
  have hB := g.hB
  have sp := span_ge
  have s2 : s.reg 2 = C.sp + -(ofN 144) := st.known 2 _ (by simp [viewF, regsOf]; rfl)
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (C.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    refine (g.adm.stackPerm _ ?_).1
    unfold Machine.stack; rw [g.sp]; generalize C.sp = sp at *; bv_omega
  obtain ⟨t, dT, tpc, t2, tk, tx, tm⟩ := Ssz.RISCV64.FrameMacros.leave (N := 0x134c) (F := 144) C.sp pl st.auth
    st.pc (by omega) (by decide) (by decide) (by decide) (by omega) big.2 s2 listed_leave
    at_352 at_354 canR
  have hM : ∀ k, k < 11 → s.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k) := by
    intro k hk; rw [g.sp]; exact st.mem.fr k hk
  refine ⟨t, ?_, ?_, ⟨?_, by rw [t2, g.sp], ?_⟩, by rw [tm]⟩
  · exact dT
  · rw [tx 10 (by decide) (fun k hk => by
      have : ∀ k < 11, (10 : Reg) ≠ savedReg k := by decide
      exact this k hk)]
    exact st.known 10 _ (by simp [viewF, regsOf]; rfl)
  · rw [tpc, ← g.sp, hM 0 (by omega)]; exact aligned_ret _ g.adm.raEven
  · refine saved_regs (fun k hk => by rw [tk k hk, g.sp]) hM ?_ ?_
    · rw [tx 8 (by decide) (fun k hk => by
        have : ∀ k < 11, (8 : Reg) ≠ savedReg k := by decide
        exact this k hk)]
      exact st.known 8 _ (by simp [viewF, regsOf]; rfl)
    · rw [tx 27 (by decide) (fun k hk => by
        have : ∀ k < 11, (27 : Reg) ≠ savedReg k := by decide
        exact this k hk)]
      exact st.known 27 _ (by simp [viewF, regsOf]; rfl)

/-- Label 90: `li a0, 0` and the jump to `LEAVE`. -/
theorem okExit {C : Call} {M : Mp} : RunG C 0x1340 (viewEnd C) M exitN (viewF C 0) M 2 := by
  have sp := span_ge
  have S := (G.li at_330 (by omega) (by decide) (by decide) (C := C) (R := viewEnd C) (M := M) (dst := 10) (imm := 0)).trans
    (G.jump at_332 (by omega) (by decide) (T := exitN) (by decide))
  refine (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun e m' _ x v hx => ?_)
    (fun _ _ _ _ h => h)).le (by omega)
  by_cases x10 : x = 10
  · subst x10; simp [viewF, regsOf, List.lookup] at hx; simp [upd, ← hx]
  · simp only [upd, Function.update_of_ne x10]
    obtain ⟨p, hp, rfl, rfl⟩ := regsOf_cases hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl x10 | rfl | (simp (config := {decide := true}) [viewEnd, coreL, regsOf, List.lookup] <;> first | rfl | decide)

end Ssz.RISCV64.ssz_encode_value
