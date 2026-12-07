import SszProofs.ARM64.ssz_decode_value.SelfCall3
import SszProofs.ARM64.ssz_decode_value.PubDef

/-!
Public trace, group C (label 20), part 1: `DE_CHILD` before its BL with the segment and the events written
out (`de_str` and `de_setup` of SelfCall3 give only `Core`, which is cumulative; the two-run proof needs the
segment from the state at `o` to the state at `o + 36` and its events).

- `deEv base sp0 S o`: the nine events of `DE_CHILD` before the BL.
- `de_str_x`, `de_setup_x`: copies of `de_str`, `de_setup` with the segment and the events.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At SlotRef)
open Ssz.Reference (DState)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The nine events of `DE_CHILD` before its BL at `o + 36`. -/
def deEv (base sp0 S : BitVec 64) (o : Nat) : List Event :=
  [aev base o sp0 true (S + BitVec.ofNat 64 96), aev base (o + 4) sp0 true (S + BitVec.ofNat 64 104),
    pev base (o + 8) sp0, aev base (o + 12) sp0 true (S + BitVec.ofNat 64 112),
    aev base (o + 16) sp0 true (S + BitVec.ofNat 64 120), pev base (o + 20) sp0, pev base (o + 24) sp0,
    pev base (o + 28) sp0, pev base (o + 32) sp0]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- `de_str` with the segment. -/
theorem de_str_x (A : Adm e m a) {u : State} {evs : List Event} (core : Core e m a u evs) {o c : Nat} {r : BitVec 5}
    (hc : 96 ≤ c ∧ c + 8 ≤ 128) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .X64 (.gpr r) (.Offset .sp (BitVec.ofNat 64 c)))) :
    ∃ v, Core e m a v (evs ++ [aev e.base o (T0 e).sp true (S0 e.state + BitVec.ofNat 64 c)]) ∧
      Seg e.base e.sha (ret e) u v [aev e.base o (T0 e).sp true (S0 e.state + BitVec.ofNat 64 c)] ∧
      v.pc = e.base + BitVec.ofNat 64 (o + 4) ∧
      v.mem = u.mem.write64 (S0 e.state + BitVec.ofNat 64 c) (u.readReg64 (.gpr r)) ∧
      (∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) := by
  have usp : u.sp = S0 e.state := by rw [core.ctx.sp, sp_T0]
  obtain ⟨s1N, s2N, s3N⟩ := s0_nat A
  have al : u.sp.toNat % 16 = 0 := by rw [usp]; exact s3N
  obtain ⟨v, q, cv, pv, mv, rv, _⟩ := step_str_sp (ret := ret e) core.ctx pc ho code al
    (by rw [usp]; exact canWrite_range _ _ 192 c 8 (by omega) (fun k hk => fr_cw A core.ctx hk))
    (fun p hp => by
      rw [usp] at hp
      refine Or.inr ⟨within_frame A (by omega) hp, fun hw => ?_⟩
      unfold Within at hp hw
      unfold S0 at hp hw
      bv_omega)
  rw [usp] at q mv
  refine ⟨v, core.ext q cv (fr_good A (by omega) o true) (fun j _ => rv j) (fun p hp => ?_), q, pv, mv, rv⟩
  rw [mv]
  apply read8_write64_out
  unfold Within at hp ⊢
  bv_omega

/-- `de_setup` with the segment and the events. -/
theorem de_setup_x (A : Adm e m a) {u : State} {evs : List Event} (core : Core e m a u evs) {o : Nat}
    {rp rb rs rn : BitVec 5} {f : BitVec 16} (dc : DeCode o rp rb f rs rn)
    (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o) (ho' : Plain (o + 36))
    (hs17 : rs ≠ 17#5) (hn0 : rn ≠ 0#5) (hn17 : rn ≠ 17#5) :
    ∃ v, Core e m a v (evs ++ deEv e.base (T0 e).sp (S0 e.state) o) ∧
      Seg e.base e.sha (ret e) u v (deEv e.base (T0 e).sp (S0 e.state) o) ∧
      v.pc = e.base + BitVec.ofNat 64 (o + 36) ∧
      v.readReg64 (.gpr 0#5) = u.readReg64 (.gpr 19#5) ∧
      v.readReg64 (.gpr 1#5) = u.readReg64 (.gpr rn) ∧
      v.readReg64 (.gpr 2#5) = S0 e.state + 96#64 ∧
      v.readReg64 (.gpr 3#5) = u.readReg64 (.gpr 21#5) ∧
      v.mem.read64 (S0 e.state + 96#64) = u.readReg64 (.gpr rp) ∧
      v.mem.read64 (S0 e.state + 96#64 + 8#64) = u.readReg64 (.gpr rb) ∧
      v.mem.read64 (S0 e.state + 96#64 + 16#64) = f.zeroExtend 64 ∧
      v.mem.read64 (S0 e.state + 96#64 + 24#64) = u.readReg64 (.gpr rs) ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 17#5 →
        v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      (∀ p, ¬Within (S0 e.state + 96#64) 32 p → v.mem.read8 p = u.mem.read8 p) := by
  have P := fun k (hk : k ≤ 9) => de_plain ho ho' hk
  have usp : u.sp = S0 e.state := by rw [core.ctx.sp, sp_T0]
  obtain ⟨v1, cr1, s1, p1, m1, r1⟩ := de_str_x A core (c := 96) (by omega) pc ho dc.c0
  obtain ⟨v2, cr2, s2, p2, m2, r2⟩ := de_str_x A cr1 (c := 104) (by omega) p1 (P 1 (by omega)) dc.c1
  obtain ⟨v3, q3, c3, o3⟩ := step_movz (ret := ret e) cr2.ctx p2 (P 2 (by omega)) dc.c2 (by decide) (by decide)
  have cr3 := cr2.ext q3 c3 (good_pev1 A _) (fun j hj => o3.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o3.mem])
  obtain ⟨v4, cr4, s4, p4, m4, r4⟩ := de_str_x A cr3 (c := 112) (by omega) o3.pc (P 3 (by omega)) dc.c3
  obtain ⟨v5, cr5, s5, p5, m5, r5⟩ := de_str_x A cr4 (c := 120) (by omega) p4 (P 4 (by omega)) dc.c4
  obtain ⟨v6, q6, c6, o6⟩ := step_mov (ret := ret e) cr5.ctx p5 (P 5 (by omega)) dc.c5 (by decide) (by decide)
  have cr6 := cr5.ext q6 c6 (good_pev1 A _) (fun j hj => o6.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o6.mem])
  obtain ⟨v7, q7, c7, o7⟩ := step_mov (ret := ret e) cr6.ctx o6.pc (P 6 (by omega)) dc.c6 (by decide) (by decide)
  have cr7 := cr6.ext q7 c7 (good_pev1 A _) (fun j hj => o7.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o7.mem])
  obtain ⟨v8, q8, c8, o8⟩ := step_addi (ret := ret e) cr7.ctx o7.pc (P 7 (by omega)) dc.c7 (by decide) (by decide)
  have cr8 := cr7.ext q8 c8 (good_pev1 A _) (fun j hj => o8.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o8.mem])
  obtain ⟨v9, q9, c9, o9⟩ := step_mov (ret := ret e) cr8.ctx o8.pc (P 8 (by omega)) dc.c8 (by decide) (by decide)
  have cr9 := cr8.ext q9 c9 (good_pev1 A _) (fun j hj => o9.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o9.mem])
  have sg : Seg e.base e.sha (ret e) u v9 (deEv e.base (T0 e).sp (S0 e.state) o) := by
    have := ((((((s1.trans s2).trans q3).trans s4).trans s5).trans q6).trans q7).trans q8 |>.trans q9
    simpa only [deEv, List.append_assoc, List.cons_append, List.nil_append,
      show o + 4 * 1 = o + 4 from rfl] using this
  -- registers
  have rk : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 17#5 →
      v9.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h0 h1 h2 h3 h17
    rw [o9.other _ h3, o8.other _ h2, o7.other _ h1, o6.other _ h0, r5, r4, o3.other _ h17, r2, r1]
  have mem9 : v9.mem = (((u.mem.write64 (S0 e.state + BitVec.ofNat 64 96) (u.readReg64 (.gpr rp))).write64
      (S0 e.state + BitVec.ofNat 64 104) (u.readReg64 (.gpr rb))).write64 (S0 e.state + BitVec.ofNat 64 112)
      (f.zeroExtend 64)).write64 (S0 e.state + BitVec.ofNat 64 120) (u.readReg64 (.gpr rs)) := by
    rw [o9.mem, o8.mem, o7.mem, o6.mem, m5, m4, o3.mem, m2, m1, r4, o3.val, r1, o3.other _ hs17, r2, r1]
  refine ⟨v9, by simpa only [sp_T0, deEv, List.append_assoc, List.cons_append, List.nil_append] using cr9, sg, by rw [o9.pc], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rk, ?_⟩
  · rw [o9.other _ (by decide), o8.other _ (by decide), o7.other _ (by decide), o6.val, r5, r4, o3.other _ (by decide),
      r2, r1]
  · rw [o9.other _ (by decide), o8.other _ (by decide), o7.val, o6.other _ hn0, r5, r4, o3.other _ hn17, r2, r1]
  · rw [o9.other _ (by decide), o8.val]
    show v7.sp + (0x060#12 : BitVec 12).zeroExtend 64 = S0 e.state + 96#64
    rw [c7.sp, sp_T0]; rfl
  · rw [o9.val, o8.other _ (by decide), o7.other _ (by decide), o6.other _ (by decide), r5, r4,
      o3.other _ (by decide), r2, r1]
  · rw [mem9, read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega), read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega),
      read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega), read64_write64_same]
  · rw [show S0 e.state + 96#64 + 8#64 = S0 e.state + BitVec.ofNat 64 104 by bv_omega, mem9,
      read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega), read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega),
      read64_write64_same]
  · rw [show S0 e.state + 96#64 + 16#64 = S0 e.state + BitVec.ofNat 64 112 by bv_omega, mem9,
      read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega), read64_write64_same]
  · rw [show S0 e.state + 96#64 + 24#64 = S0 e.state + BitVec.ofNat 64 120 by bv_omega, mem9, read64_write64_same]
  · intro p hp
    unfold Within at hp
    rw [mem9, read8_write64_out _ _ _ _ (by unfold Within; bv_omega), read8_write64_out _ _ _ _ (by unfold Within; bv_omega),
      read8_write64_out _ _ _ _ (by unfold Within; bv_omega), read8_write64_out _ _ _ _ (by unfold Within; bv_omega)]

end

end Ssz.ARM64.ssz_decode_value.Pub
