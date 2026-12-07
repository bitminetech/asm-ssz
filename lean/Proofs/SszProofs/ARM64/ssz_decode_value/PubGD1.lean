import SszProofs.ARM64.ssz_decode_value.PubGD0
import SszProofs.ARM64.ssz_decode_value.PathD3

/-!
Public trace, group D, one run before the call: label 30 for a variable-size container in place
(5572 to the BL at 5620) with the events written out, so that two runs can be compared.

- `deEvD`: the nine events of `DE_CHILD` before its BL.
- `de_str_d`, `de_setup_ev`: `de_str`, `de_setup` with the segment and its events.
- `dFrontEv`, `d_notc`: 5572 and 5576 when the node is not a container: to label 31.
- `dPreEv`, `d_pre`: 5572 to 5620 when the node is a container: the state at the BL.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At SlotRef)
open Ssz.Reference (DState)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The nine events of `DE_CHILD` before its BL at `o + 36`. -/
def deEvD (b sp S : BitVec 64) (o : Nat) : List Event :=
  [aev b o sp true (S + BitVec.ofNat 64 96), aev b (o + 4) sp true (S + BitVec.ofNat 64 104), pev b (o + 8) sp,
    aev b (o + 12) sp true (S + BitVec.ofNat 64 112), aev b (o + 16) sp true (S + BitVec.ofNat 64 120),
    pev b (o + 20) sp, pev b (o + 24) sp, pev b (o + 28) sp, pev b (o + 32) sp]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- `de_str` with the segment. -/
theorem de_str_d (A : Adm e m a) {u : State} {evs : List Event} (core : Core e m a u evs) {o c : Nat} {r : BitVec 5}
    (hc : 96 ≤ c ∧ c + 8 ≤ 128) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .X64 (.gpr r) (.Offset .sp (BitVec.ofNat 64 c)))) :
    ∃ v, Seg e.base e.sha (ret e) u v [aev e.base o (T0 e).sp true (S0 e.state + BitVec.ofNat 64 c)] ∧
      Core e m a v (evs ++ [aev e.base o (T0 e).sp true (S0 e.state + BitVec.ofNat 64 c)]) ∧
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
  refine ⟨v, q, core.ext q cv (fr_good A (by omega) o true) (fun j _ => rv j) (fun p hp => ?_), pv, mv, rv⟩
  rw [mv]
  apply read8_write64_out
  unfold Within at hp ⊢
  bv_omega

/-- `de_setup` with the segment and its events. -/
theorem de_setup_ev (A : Adm e m a) {u : State} {evs : List Event} (core : Core e m a u evs) {o : Nat}
    {rp rb rs rn : BitVec 5} {f : BitVec 16} (dc : DeCode o rp rb f rs rn)
    (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o) (ho' : Plain (o + 36))
    (hs17 : rs ≠ 17#5) (hn0 : rn ≠ 0#5) (hn17 : rn ≠ 17#5) :
    ∃ v, Seg e.base e.sha (ret e) u v (deEvD e.base (T0 e).sp (S0 e.state) o) ∧
      Core e m a v (evs ++ deEvD e.base (T0 e).sp (S0 e.state) o) ∧ v.pc = e.base + BitVec.ofNat 64 (o + 36) ∧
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
  obtain ⟨v1, q1, cr1, p1, m1, r1⟩ := de_str_d A core (c := 96) (by omega) pc ho dc.c0
  obtain ⟨v2, q2, cr2, p2, m2, r2⟩ := de_str_d A cr1 (c := 104) (by omega) p1 (P 1 (by omega)) dc.c1
  obtain ⟨v3, q3, c3, o3⟩ := step_movz (ret := ret e) cr2.ctx p2 (P 2 (by omega)) dc.c2 (by decide) (by decide)
  have cr3 := cr2.ext q3 c3 (good_pev1 A _) (fun j hj => o3.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o3.mem])
  obtain ⟨v4, q4, cr4, p4, m4, r4⟩ := de_str_d A cr3 (c := 112) (by omega) o3.pc (P 3 (by omega)) dc.c3
  obtain ⟨v5, q5, cr5, p5, m5, r5⟩ := de_str_d A cr4 (c := 120) (by omega) p4 (P 4 (by omega)) dc.c4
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
  have rk : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 17#5 →
      v9.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h0 h1 h2 h3 h17
    rw [o9.other _ h3, o8.other _ h2, o7.other _ h1, o6.other _ h0, r5, r4, o3.other _ h17, r2, r1]
  have mem9 : v9.mem = (((u.mem.write64 (S0 e.state + BitVec.ofNat 64 96) (u.readReg64 (.gpr rp))).write64
      (S0 e.state + BitVec.ofNat 64 104) (u.readReg64 (.gpr rb))).write64 (S0 e.state + BitVec.ofNat 64 112)
      (f.zeroExtend 64)).write64 (S0 e.state + BitVec.ofNat 64 120) (u.readReg64 (.gpr rs)) := by
    rw [o9.mem, o8.mem, o7.mem, o6.mem, m5, m4, o3.mem, m2, m1, r4, o3.val, r1, o3.other _ hs17, r2, r1]
  have sg : Seg e.base e.sha (ret e) u v9 (deEvD e.base (T0 e).sp (S0 e.state) o) :=
    q1.trans (q2.trans (q3.trans (q4.trans (q5.trans (q6.trans (q7.trans (q8.trans q9)))))))
  refine ⟨v9, sg, by simpa only [deEvD, List.append_assoc, List.cons_append, List.nil_append] using cr9, by rw [o9.pc],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rk, ?_⟩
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

/-! ## 5572 and 5576 -/

/-- The events of 5572 and 5576. -/
def dFrontEv (b sp : BitVec 64) : List Event := [pev b 5572 sp, pev b 5576 sp]

/-- 5572 and 5576 when the node is not a container: to label 31 (5656). -/
theorem d_notc (A : Adm e m a) {u : State} {evs : List Event} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 5572) {r b : Nat} (pr : PartRegs m a u r b)
    (hk : (nd m a).kind ≠ Ssz.Layout.kindContainer) {stp : DState} (cur : CurAt m a u stp)
    (klt : (nd m a).kind < 2 ^ 64) :
    ∃ v, Seg e.base e.sha (ret e) u v (dFrontEv e.base (T0 e).sp) ∧
      AtPart e m a v (evs ++ dFrontEv e.base (T0 e).sp) 5656 r b stp := by
  obtain ⟨u1, q1, c1, f1⟩ := step_cmpi (ret := ret e) core.ctx pc (by decide) i5572
  obtain ⟨u2, q2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 5656) c1 f1.pc (by decide) i5576 (by decide)
    (by rw [f1.pstate, ne_iff', pr.x24]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro h
        exact hk ((ofNat_eq_iff klt (by decide)).mp h))
  have kk : ∀ j, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
  have hm : u2.mem = u.mem := by rw [j2.mem, f1.mem]
  have sg : Seg e.base e.sha (ret e) u u2 (dFrontEv e.base (T0 e).sp) := q1.trans q2
  have core2 := core.ext sg c2 ((good_pev1 A 5572).append (good_pev1 A 5576)) (fun j _ => kk _)
    (fun p _ => by rw [hm])
  exact ⟨u2, sg, core2, j2.pc, ⟨by rw [kk]; exact pr.x22, by rw [kk]; exact pr.x23, by rw [kk]; exact pr.x24,
    by rw [kk]; exact pr.x25⟩, g_cur cur hm⟩

/-! ## 5572 to the BL at 5620 -/

/-- The events from 5572 to the BL (exclusive) of a container: 5572, 5576, the load of `cursor.next`, `DE_CHILD`. -/
def dPreEv (b sp S : BitVec 64) (cursor : Nat) : List Event :=
  pev b 5572 sp :: pev b 5576 sp :: aev b 5580 sp false (BitVec.ofNat 64 cursor + BitVec.ofNat 64 8) ::
    deEvD b sp S 5584

/-- A container in place, 5572 to the BL at 5620: the segment, the state at the BL. -/
theorem d_pre (he : entry m a) (A : Adm e m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    {u : State} {evs : List Event} (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 5572)
    (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b) (cur : CurAt m a u (st0 m a)) :
    ∃ v, Seg e.base e.sha (ret e) u v (dPreEv e.base (T0 e).sp (S0 e.state) a.cursor) ∧
      Core e m a v (evs ++ dPreEv e.base (T0 e).sp (S0 e.state) a.cursor) ∧
      v.pc = e.base + BitVec.ofNat 64 5620 ∧
      v.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx ∧
      v.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nodeIndex m a)) ∧
      v.readReg64 (.gpr 2#5) = S0 e.state + 96#64 ∧
      v.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor ∧
      v.mem.read64 (S0 e.state + 96#64) = BitVec.ofNat 64 (next m a) ∧
      v.mem.read64 (S0 e.state + 96#64 + 8#64) = BitVec.ofNat 64 (next m a) ∧
      v.mem.read64 (S0 e.state + 96#64 + 16#64) = BitVec.ofNat 64 Ssz.Layout.formNested ∧
      v.mem.read64 (S0 e.state + 96#64 + 24#64) = BitVec.ofNat 64 (scope m a) ∧
      CurAt m a v (st0 m a) ∧
      v.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p ∧
      v.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).b ∧
      v.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (next m a) := by
  have hn64 := Ssz.Proofs.Reference.DecodeEntry3.next_lt m a
  have hcf : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have klt : (nd m a).kind < 2 ^ 64 := by rw [nd, (node_of he).2.2]; exact u64_lt m _
  -- 5572, 5576
  obtain ⟨u1, q1, c1, f1⟩ := step_cmpi (ret := ret e) core.ctx pc (by decide) i5572
  obtain ⟨u2, q2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i5576
    (by rw [f1.pstate, ne_iff', pr.x24, hk]; decide)
  have kk2 : ∀ j, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
  have hm2 : u2.mem = u.mem := by rw [j2.mem, f1.mem]
  have sg2 : Seg e.base e.sha (ret e) u u2 [pev e.base 5572 (T0 e).sp, pev e.base 5576 (T0 e).sp] := q1.trans q2
  have core2 := core.ext sg2 c2 ((good_pev1 A 5572).append (good_pev1 A 5576)) (fun j _ => kk2 _)
    (fun p _ => by rw [hm2])
  have cur2 : CurAt m a u2 (st0 m a) := g_cur cur hm2
  -- 5580: x26 = cursor.next
  have crd : ∀ k, k < 16 → u2.mem.canRead (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k) 1 = true := fun k hk => by
    have := (core2.ctx.keep _).1 (cur_rd_T0 he A hk); rwa [BitVec.add_zero] at this
  obtain ⟨u3, q3, c3, r3⟩ := step_ldr (ret := ret e) core2.ctx j2.pc (by decide) i5580 (by decide) (by decide)
    (by rw [core2.x21]; exact canRead_range _ _ 16 8 8 (by omega) crd)
  have nx : u2.mem.read64 (BitVec.ofNat 64 a.cursor + 0x8#64) = BitVec.ofNat 64 (next m a) := by
    have h := cur2.next
    rw [u64At_read64 _ u2.mem (fun _ => rfl)] at h
    rw [show BitVec.ofNat 64 a.cursor + 0x8#64 = BitVec.ofNat 64 (a.cursor + 8) from (ofNat_add _ _)]
    apply BitVec.eq_of_toNat_eq
    rw [h, BitVec.toNat_ofNat]; rfl
  have x26 : u3.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (next m a) := by rw [r3.val, core2.x21, nx]
  rw [core2.x21] at q3
  have core3 := core2.ext q3 c3 (good_cur he A (c := 8) (by omega) 5580 false)
    (fun j hj => r3.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r3.mem])
  have k3 : ∀ j : BitVec 5, j ≠ 26#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [r3.other j hj, kk2]
  -- DE_CHILD
  obtain ⟨v, sgv, cv, pcv, x0v, x1v, x2v, x3v, wpv, wbv, wfv, wsv, kv, mv⟩ :=
    de_setup_ev A core3 dc5584 r3.pc (by decide) (by decide) (by decide) (by decide) (by decide)
  have slotSt : ∀ q, Within (S0 e.state + 96#64) 32 q → Contract.stack e q := fun q hq =>
    in_frame A (by unfold Within at hq; unfold S0 at hq ⊢; bv_omega)
  have cur3 : CurAt m a u3 (st0 m a) := g_cur cur2 r3.mem
  have curv : CurAt m a v (st0 m a) :=
    curAt_keep he A cur3 (storesIn_nil m a _ _) (fun q hq => mv q (fun hw => hq (slotSt q hw)))
  have sg : Seg e.base e.sha (ret e) u v (dPreEv e.base (T0 e).sp (S0 e.state) a.cursor) :=
    sg2.trans (q3.trans sgv)
  refine ⟨v, sg, by simpa only [dPreEv, List.append_assoc, List.cons_append, List.nil_append] using cv,
    by rw [pcv], by rw [x0v, core3.x19], by rw [x1v, core3.x20, (node_of he).2.1], x2v, by rw [x3v, core3.x21],
    by rw [wpv, x26], by rw [wbv, x26],
    by rw [wfv]; show (1#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formNested; decide,
    by rw [wsv, k3 _ (by decide), pr.x25], curv,
    by rw [kv _ (by decide) (by decide) (by decide) (by decide) (by decide), k3 _ (by decide), pr.x22],
    by rw [kv _ (by decide) (by decide) (by decide) (by decide) (by decide), k3 _ (by decide), pr.x23],
    by rw [kv _ (by decide) (by decide) (by decide) (by decide) (by decide), x26]⟩

end

end Ssz.ARM64.ssz_decode_value.Pub
