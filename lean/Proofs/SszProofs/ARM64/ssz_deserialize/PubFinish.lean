import SszProofs.ARM64.ssz_deserialize.WriteFinish
import SszProofs.ARM64.ssz_deserialize.Top

/-! The status checks and returns following the second decoder call. -/

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags pc_next flags_z)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop} {P : Event → Prop}

def trailHeadEvents (base sp context : BitVec 64) : List Event :=
  [aev base 9584 sp false (sp + 128#64), aev base 9588 sp false (context + 24#64),
    pev base 9592 sp, pev base 9596 sp, pev base 9600 sp]

def writeTrailEvents (base sp context : BitVec 64) (consumed : Prop) [Decidable consumed] : List Event :=
  trailHeadEvents base sp context ++ if consumed then [pev base 9604 sp] else []

def variableReturnHeadEvents (base sp : BitVec 64) : List Event :=
  [pev base 9556 sp, aev base 9560 sp false (sp + 136#64), pev base 9564 sp, pev base 9568 sp]

def variableReturnEvents (base sp context kind : BitVec 64) (consumed : Prop) [Decidable consumed] : List Event :=
  variableReturnHeadEvents base sp ++ [pev base 9572 sp] ++
    if kind = 4#64 then [pev base 9604 sp] else
      [pev base 9576 sp, pev base 9580 sp] ++
        if kind = 6#64 then [pev base 9604 sp] else writeTrailEvents base sp context consumed

def fixedReturnEvents (base sp context node : BitVec 64) (consumed : Prop) [Decidable consumed] : List Event :=
  [pev base 9516 sp, aev base 9520 sp false (node + 32#64), pev base 9524 sp] ++ writeTrailEvents base sp context consumed

theorem write_trail_trace {v : State} (c : Ctx base sha (s0 s) F18 W v) (pcv : v.pc = base + BitVec.ofNat 64 9584)
    (spv : v.sp = S0 s) (x19 : v.readReg64 (.gpr 19#5) = cA s) (al : (S0 s).toNat % 16 = 0)
    (rdc : v.mem.canRead (S0 s + 0x80#64) 8 = true) (rde : v.mem.canRead (cA s + 0x18#64) 8 = true)
    (hp : ∀ o, P (pev base o (S0 s)))
    (h1 : P (aev base 9584 (S0 s) false (S0 s + 0x80#64))) (h2 : P (aev base 9588 (S0 s) false (cA s + 0x18#64))) :
    ∃ t, PcTrace base sha ret P 6 v t (writeTrailEvents base (S0 s) (cA s) (v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64))) ∧ Ctx base sha (s0 s) F18 W t ∧ t.pc = base + BitVec.ofNat 64 9608 ∧
      t.mem = v.mem ∧ t.sp = S0 s ∧ Keep89 v t ∧
      t.readReg64 (.gpr 0#5) = (if v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64) then
        (0x0000#16 : BitVec 16).zeroExtend 64 else (0x0006#16 : BitVec 16).zeroExtend 64) := by
  obtain ⟨u1, s1, c1, r1⟩ := qstep_ldr_sp (ret := ret) c pcv (by decide) i9584 (by decide) (by decide)
    (by rw [spv]; exact al) (by rw [spv]; exact rdc)
  rw [spv] at s1 r1
  have x19_1 : u1.readReg64 (.gpr 19#5) = cA s := by rw [r1.other 19#5 (by decide), x19]
  obtain ⟨u2, s2, c2, r2⟩ := qstep_ldr (ret := ret) c1 r1.pc (by decide) i9588 (by decide) (by decide)
    (by rw [x19_1, r1.mem]; exact rde)
  rw [x19_1] at s2 r2
  obtain ⟨u3, s3, c3, f3⟩ := qstep_cmp (ret := ret) c2 r2.pc (by decide) i9592
  obtain ⟨u4, s4, c4, r4⟩ := qstep_movz (ret := ret) c3 f3.pc (by decide) i9596 (by decide) (by decide)
  have fl : u4.pstate = subFlags (v.mem.read64 (S0 s + 0x80#64)) (v.mem.read64 (cA s + 0x18#64)) := by
    rw [r4.pstate, f3.pstate, r2.other 13#5 (by decide), r1.val, r2.val, r1.mem]
  have g4 : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 13#5 → j ≠ 14#5 → u4.readReg64 (.gpr j) = v.readReg64 (.gpr j) :=
    fun j h0 h13 h14 => by rw [r4.other j h0, f3.regs, r2.other j h14, r1.other j h13]
  have mem4 : u4.mem = v.mem := by rw [r4.mem, f3.mem, r2.mem, r1.mem]
  have p4 :=
    (((PcTrace.one s1 h1).trans (PcTrace.one s2 h2)).trans (PcTrace.one s3 (hp _))).trans (PcTrace.one s4 (hp _))
  have kp : ∀ (t : State), (∀ j : BitVec 5, j ≠ 0#5 → t.readReg64 (.gpr j) = u4.readReg64 (.gpr j)) → Keep89 v t :=
    fun t h j h1 h2 => by
      rw [h j (by intro e; rw [e] at h1; simp at h1),
        g4 j (by intro e; rw [e] at h1; simp at h1) (by intro e; rw [e] at h1; simp at h1)
          (by intro e; rw [e] at h1; simp at h1)]
  by_cases eq : v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64)
  · obtain ⟨u5, s5, c5, j5⟩ := qstep_bcond_next (ret := ret) c4 r4.pc (by decide) i9600
      (by rw [fl, qne_iff, eq]; simp)
    obtain ⟨u6, s6, c6, r6⟩ := qstep_movz (ret := ret) c5 j5.pc (by decide) i9604 (by decide) (by decide)
    have trace : PcTrace base sha ret P 6 v u6 (writeTrailEvents base (S0 s) (cA s) (v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64))) := by
      simpa only [writeTrailEvents, trailHeadEvents, if_pos eq, List.cons_append, List.nil_append]
        using (p4.trans (PcTrace.one s5 (hp _))).trans (PcTrace.one s6 (hp _))
    refine ⟨u6, trace, c6, r6.pc,
      by rw [r6.mem, j5.mem, mem4], c6.sp, kp u6 (fun j h => by rw [r6.other j h, j5.regs]), ?_⟩
    rw [r6.val, if_pos eq]
  · obtain ⟨u5, s5, c5, j5⟩ := qstep_bcond_taken (ret := ret) (d := 9608) c4 r4.pc (by decide) i9600 (by decide)
      (by rw [fl, qne_iff]; simp [eq])
    have trace : PcTrace base sha ret P 6 v u5 (writeTrailEvents base (S0 s) (cA s) (v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64))) := by
      simpa only [writeTrailEvents, trailHeadEvents, if_neg eq, List.cons_append, List.nil_append]
        using (p4.trans (PcTrace.one s5 (hp _))).mono (by decide : 5 ≤ 6)
    refine ⟨u5, trace, c5, j5.pc, by rw [j5.mem, mem4], c5.sp,
      kp u5 (fun j _ => by rw [j5.regs]), ?_⟩
    rw [j5.regs, r4.val, if_neg eq]

theorem variable_write_status_trace {v : State} (c : Ctx base sha (s0 s) F18 W v) (pcv : v.pc = base + BitVec.ofNat 64 9556)
    (spv : v.sp = S0 s) (x19 : v.readReg64 (.gpr 19#5) = cA s) (x24 : v.readReg64 (.gpr 24#5) = kindW s)
    (x25 : v.readReg64 (.gpr 25#5) = rZ s)
    (al : (S0 s).toNat % 16 = 0)
    (rdn : v.mem.canRead (S0 s + 0x88#64) 8 = true)
    (rdc : v.mem.canRead (S0 s + 0x80#64) 8 = true) (rde : v.mem.canRead (cA s + 0x18#64) 8 = true)
    (hp : ∀ o, P (pev base o (S0 s))) (h0 : P (aev base 9560 (S0 s) false (S0 s + 0x88#64)))
    (h1 : P (aev base 9584 (S0 s) false (S0 s + 0x80#64))) (h2 : P (aev base 9588 (S0 s) false (cA s + 0x18#64)))
    (z : v.readReg64 (.gpr 0#5) = 0#64) :
    ∃ t, PcTrace base sha ret P 13 v t (variableReturnEvents base (S0 s) (cA s) (kindW s) (v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64))) ∧ Ctx base sha (s0 s) F18 W t ∧
      AtWriteExit base s v t (if kindW s = 4#64 ∨ kindW s = 6#64 then (0x0000#16 : BitVec 16).zeroExtend 64
        else if v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64) then
        (0x0000#16 : BitVec 16).zeroExtend 64 else (0x0006#16 : BitVec 16).zeroExtend 64) ∧
      t.readReg64 (.gpr 26#5) = writeNext v s := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_cbnz_next (ret := ret) c pcv (by decide) i9556 z
  obtain ⟨u2, s2, c2, r2⟩ := qstep_ldr_sp (ret := ret) c1 j1.pc (by decide) i9560 (by decide) (by decide)
    (by rw [c1.sp]; exact al) (by rw [c1.sp, j1.mem]; exact rdn)
  rw [c1.sp, j1.mem] at r2
  rw [c1.sp] at s2
  obtain ⟨u3, s3, c3, r3⟩ := qstep_subr (ret := ret) c2 r2.pc (by decide) i9564 (by decide) (by decide)
  have x26_3 : u3.readReg64 (.gpr 26#5) = writeNext v s := by
    rw [r3.val, r2.val, r2.other 25#5 (by decide), j1.regs, x25]
  have g3 : ∀ j : BitVec 5, j ≠ 26#5 → u3.readReg64 (.gpr j) = v.readReg64 (.gpr j) := fun j h => by
    rw [r3.other j h, r2.other j h, j1.regs]
  have m3 : u3.mem = v.mem := by rw [r3.mem, r2.mem, j1.mem]
  obtain ⟨u4, s4, c4, f4⟩ := qstep_cmpi (ret := ret) c3 r3.pc (by decide) i9568
  have p4 :=
    (((PcTrace.one s1 (hp _)).trans (PcTrace.one s2 h0)).trans (PcTrace.one s3 (hp _))).trans (PcTrace.one s4 (hp _))
  have x24_3 : u3.readReg64 (.gpr 24#5) = kindW s := by rw [g3 _ (by decide), x24]
  -- the byte or bit list: X0 := 0 at 9604
  have list_end : ∀ {w : State}, Ctx base sha (s0 s) F18 W w → w.pc = base + BitVec.ofNat 64 9604 →
      w.mem = v.mem → (∀ j, w.readReg64 (.gpr j) = u3.readReg64 (.gpr j)) →
      ∃ t, PcTrace base sha ret P 1 w t [pev base 9604 (S0 s)] ∧ Ctx base sha (s0 s) F18 W t ∧
        AtWriteExit base s v t ((0x0000#16 : BitVec 16).zeroExtend 64) ∧ t.readReg64 (.gpr 26#5) = writeNext v s := by
    intro w cw pw mw rw'
    obtain ⟨u6, s6, c6, r6⟩ := qstep_movz (ret := ret) cw pw (by decide) i9604 (by decide) (by decide)
    exact ⟨u6, PcTrace.one s6 (hp _), c6, ⟨r6.pc, by rw [r6.mem, mw], c6.sp,
      fun j h1 h2 h3 => by
        rw [r6.other j (by intro e; rw [e] at h1; simp at h1), rw', g3 j h3], r6.val⟩,
      by rw [r6.other 26#5 (by decide), rw', x26_3]⟩
  by_cases k4 : kindW s = 4#64
  · obtain ⟨u5, s5, c5, j5⟩ := qstep_bcond_taken (ret := ret) (d := 9604) c4 f4.pc (by decide) i9572 (by decide)
      (by rw [f4.pstate, qeq_iff, x24_3, four, k4]; rfl)
    obtain ⟨t, pt, ct, at89, t26⟩ := list_end c5 j5.pc (by rw [j5.mem, f4.mem, m3])
      (fun j => by rw [j5.regs, f4.regs])
    have trace : PcTrace base sha ret P 13 v t (variableReturnEvents base (S0 s) (cA s) (kindW s) (v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64))) := by
      simpa only [variableReturnEvents, variableReturnHeadEvents, if_pos k4, List.cons_append, List.nil_append]
        using ((p4.trans (PcTrace.one s5 (hp _))).trans pt).mono (by decide : 6 ≤ 13)
    refine ⟨t, trace, ct, ?_, t26⟩
    rw [if_pos (Or.inl k4)]; exact at89
  obtain ⟨u5, s5, c5, j5⟩ := qstep_bcond_next (ret := ret) c4 f4.pc (by decide) i9572
    (by rw [f4.pstate, qeq_iff, x24_3, four]; exact decide_eq_false k4)
  obtain ⟨u6, s6, c6, f6⟩ := qstep_cmpi (ret := ret) c5 j5.pc (by decide) i9576
  have x24_5 : u5.readReg64 (.gpr 24#5) = kindW s := by rw [j5.regs, f4.regs, x24_3]
  have p6 := (p4.trans (PcTrace.one s5 (hp _))).trans (PcTrace.one s6 (hp _))
  by_cases k6 : kindW s = 6#64
  · obtain ⟨u7, s7, c7, j7⟩ := qstep_bcond_taken (ret := ret) (d := 9604) c6 f6.pc (by decide) i9580 (by decide)
      (by rw [f6.pstate, qeq_iff, x24_5, six, k6]; rfl)
    obtain ⟨t, pt, ct, at89, t26⟩ := list_end c7 j7.pc (by rw [j7.mem, f6.mem, j5.mem, f4.mem, m3])
      (fun j => by rw [j7.regs, f6.regs, j5.regs, f4.regs])
    have trace : PcTrace base sha ret P 13 v t (variableReturnEvents base (S0 s) (cA s) (kindW s) (v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64))) := by
      simpa only [variableReturnEvents, variableReturnHeadEvents, if_neg k4, if_pos k6, List.cons_append, List.nil_append]
        using ((p6.trans (PcTrace.one s7 (hp _))).trans pt).mono (by decide : 8 ≤ 13)
    refine ⟨t, trace, ct, ?_, t26⟩
    rw [if_pos (Or.inr k6)]; exact at89
  obtain ⟨u7, s7, c7, j7⟩ := qstep_bcond_next (ret := ret) c6 f6.pc (by decide) i9580
    (by rw [f6.pstate, qeq_iff, x24_5, six]; exact decide_eq_false k6)
  have g7 : ∀ j, u7.readReg64 (.gpr j) = u3.readReg64 (.gpr j) := fun j => by
    rw [j7.regs, f6.regs, j5.regs, f4.regs]
  have m7 : u7.mem = v.mem := by rw [j7.mem, f6.mem, j5.mem, f4.mem, m3]
  obtain ⟨t, pt, ct, tpc, tm, tsp, tk, tx⟩ := write_trail_trace (ret := ret) c7 j7.pc c7.sp
    (by rw [g7, g3 _ (by decide), x19]) al (by rw [m7]; exact rdc) (by rw [m7]; exact rde) hp h1 h2
  rw [m7] at tx pt
  have trace : PcTrace base sha ret P 13 v t (variableReturnEvents base (S0 s) (cA s) (kindW s) (v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64))) := by
    simpa only [variableReturnEvents, variableReturnHeadEvents, if_neg k4, if_neg k6, List.cons_append, List.nil_append]
      using (p6.trans (PcTrace.one s7 (hp _))).trans pt
  refine ⟨t, trace, ct,
    ⟨tpc, by rw [tm, m7], tsp, fun j h1 h2 h3 => by rw [tk j h1 h2, g7, g3 j h3], ?_⟩, ?_⟩
  · rw [tx]; exact (if_neg (fun h : kindW s = 4#64 ∨ kindW s = 6#64 => h.elim k4 k6)).symm
  · rw [tk 26#5 (by decide) (by decide), g7, x26_3]


theorem fixed_write_status_trace {v : State} (c : Ctx base sha (s0 s) F18 W v) (pcv : v.pc = base + BitVec.ofNat 64 9516)
    (spv : v.sp = S0 s) (x19 : v.readReg64 (.gpr 19#5) = cA s) (x20 : v.readReg64 (.gpr 20#5) = nodeA s)
    (al : (S0 s).toNat % 16 = 0) (okM : RdOk (s0 s) W (nodeA s + 32#64))
    (rdc : v.mem.canRead (S0 s + 0x80#64) 8 = true) (rde : v.mem.canRead (cA s + 0x18#64) 8 = true)
    (hp : ∀ o, P (pev base o (S0 s))) (h32 : P (aev base 9520 (S0 s) false (nodeA s + 32#64)))
    (h1 : P (aev base 9584 (S0 s) false (S0 s + 0x80#64))) (h2 : P (aev base 9588 (S0 s) false (cA s + 0x18#64)))
    (z : v.readReg64 (.gpr 0#5) = 0#64) :
    ∃ t, PcTrace base sha ret P 9 v t (fixedReturnEvents base (S0 s) (cA s) (nodeA s) (v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64))) ∧ Ctx base sha (s0 s) F18 W t ∧
      AtWriteExit base s v t (if v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64) then
        (0x0000#16 : BitVec 16).zeroExtend 64 else (0x0006#16 : BitVec 16).zeroExtend 64) ∧
      t.readReg64 (.gpr 26#5) = msW s := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_cbnz_next (ret := ret) c pcv (by decide) i9516 z
  obtain ⟨u2, s2, c2, r2⟩ := qstep_ld (ret := ret) c1 j1.pc (by decide) i9520 (by decide) (by decide)
    (by rw [j1.regs, x20]) okM
  obtain ⟨u3, s3, c3, j3⟩ := qstep_b (ret := ret) (d := 9584) c2 r2.pc (by decide) i9524 (by decide)
  have g3 : ∀ j : BitVec 5, j ≠ 26#5 → u3.readReg64 (.gpr j) = v.readReg64 (.gpr j) := fun j h => by
    rw [j3.regs, r2.other j h, j1.regs]
  have m3 : u3.mem = v.mem := by rw [j3.mem, r2.mem, j1.mem]
  obtain ⟨t, pt, ct, tpc, tm, tsp, tk, tx⟩ := write_trail_trace (ret := ret) c3 j3.pc c3.sp (by rw [g3 _ (by decide), x19]) al
    (by rw [m3]; exact rdc) (by rw [m3]; exact rde) hp h1 h2
  rw [m3] at tx pt
  refine ⟨t, (((PcTrace.one s1 (hp _)).trans (PcTrace.one s2 h32)).trans (PcTrace.one s3 (hp _))).trans pt, ct,
    ⟨tpc, by rw [tm, m3], tsp, fun j h1 h2 h3 => by rw [tk j h1 h2, g3 j h3], tx⟩, ?_⟩
  rw [tk 26#5 (by decide) (by decide), j3.regs, r2.val]

/-- The branch after either write-pass status check steps to the common LEAVE. -/
theorem write_exit_trace {u v : State} {status : BitVec 64} (c : Ctx base sha (s0 s) F18 W v)
    (atExit : AtWriteExit base s u v status) (hp : P (pev base 9608 (S0 s))) :
    ∃ t, PcTrace base sha ret P 1 v t [pev base 9608 (S0 s)] ∧ Ctx base sha (s0 s) F18 W t ∧
      t.pc = base + BitVec.ofNat 64 9616 ∧ t.mem = u.mem ∧ t.readReg64 (.gpr 0#5) = status := by
  obtain ⟨t, step, ct, j⟩ := qstep_b (ret := ret) (d := 9616) c atExit.pc (by decide) i9608 (by decide)
  exact ⟨t, PcTrace.one step hp, ct, j.pc, j.mem.trans atExit.mem, (j.regs _).trans atExit.x0⟩

end Ssz.ARM64.ssz_deserialize
