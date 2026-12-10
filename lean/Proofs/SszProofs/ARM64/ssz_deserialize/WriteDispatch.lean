import SszProofs.ARM64.ssz_deserialize.WriteSetup

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The accepted measurement excludes the fixed-size dispatch errors. -/
theorem writeFixedDispatch (he : entry m a) (A : Adm e m a)
    (fx : (rootNode m a.type).sszSize ≠ 0) {st : DState} {size : Nat}
    (h : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st, size)) :
    kindW e.state = 9#64 ∨ kindW e.state = 7#64 ∨ cnt e.state = szz e.state := by
  apply fix_args he A
  intro refuse
  rw [top_fix_refuse he fx refuse] at h
  cases h

/-- The descriptor-controlled dispatch visits one, three, five, or seven instructions. -/
def dispatchEvents (base sp : BitVec 64) (sszSize : Nat) (kind : BitVec 64) : List Event :=
  [pev base 9432 sp] ++ if sszSize = 0 then [] else
    [pev base 9436 sp, pev base 9440 sp] ++ if kind = 9#64 then [] else
      [pev base 9444 sp, pev base 9448 sp] ++ if kind = 7#64 then [] else
        [pev base 9452 sp, pev base 9456 sp]

/-- Move the four decoder arguments into their ABI registers. -/
def writeArgEvents (base sp : BitVec 64) (o : Nat) : List Event :=
  [pev base o sp, pev base (o + 4) sp, pev base (o + 8) sp, pev base (o + 12) sp]

def writeFixedEvents (base sp node : BitVec 64) : List Event :=
  [aev base 9480 sp true (sp + 112#64), aev base 9484 sp false (node + 32#64),
    pev base 9488 sp, aev base 9492 sp true (sp + 136#64)] ++ writeArgEvents base sp 9496

def writeVariableEvents (base sp : BitVec 64) : List Event :=
  [pev base 9528 sp, aev base 9532 sp true (sp + 112#64)] ++ writeArgEvents base sp 9536

/-- The write pass reaches the variable or fixed slot setup with the same memory and registers. -/
theorem write_dispatch_trace (he : entry m a) (A : Adm e m a)
    {t u : State} {size : Nat} {st : DState}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u) (head : WriteHead e t u size)
    (h : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st, size)) :
    ∃ v, PcTrace e.base e.sha (ret e) (OK e m a) 7 u v (dispatchEvents e.base (S0 e.state) (rootNode m a.type).sszSize (kindW e.state)) ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) v ∧
      v.pc = e.base + BitVec.ofNat 64 (if (rootNode m a.type).sszSize = 0 then 9528 else 9480) ∧
      v.mem = u.mem ∧ ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
  by_cases var : (rootNode m a.type).sszSize = 0
  · obtain ⟨v, step, ct, j⟩ := qstep_cbz_taken (ret := ret e) (d := 9528) c head.pc
      (by decide) i9432 (by decide) (by rw [head.x12]; exact szz_zero he A var)
    have trace : PcTrace e.base e.sha (ret e) (OK e m a) 7 u v
        (dispatchEvents e.base (S0 e.state) (rootNode m a.type).sszSize (kindW e.state)) := by
      simpa only [dispatchEvents, if_pos var, List.append_nil] using
        (PcTrace.one step (ok_pev A)).mono (by decide : 1 ≤ 7)
    exact ⟨v, trace, ct, by rw [if_pos var]; exact j.pc, j.mem, j.regs⟩
  · have fixPC : ∀ x : State, x.pc = e.base + BitVec.ofNat 64 9480 →
        x.pc = e.base + BitVec.ofNat 64 (if (rootNode m a.type).sszSize = 0 then 9528 else 9480) :=
      fun x hpc => by rw [if_neg var]; exact hpc
    obtain ⟨v1, p1, c1, j1⟩ := qstep_cbz_next (ret := ret e) c head.pc (by decide) i9432
      (by rw [head.x12]; exact szz_ne he A var)
    obtain ⟨v2, p2, c2, f2⟩ := qstep_cmpi (ret := ret e) c1 j1.pc (by decide) i9436
    have tr2 := (PcTrace.one p1 (ok_pev A)).trans (PcTrace.one p2 (ok_pev A))
    have flag9 : ConditionHolds .EQ v2.pstate = decide (kindW e.state = 9#64) := by
      rw [f2.pstate, qeq_iff, j1.regs, head.x24, nine]
    by_cases k9 : kindW e.state = 9#64
    · obtain ⟨v3, p3, c3, j3⟩ := qstep_bcond_taken (ret := ret e) (d := 9480) c2 f2.pc
        (by decide) i9440 (by decide) (by rw [flag9]; exact decide_eq_true k9)
      have trace : PcTrace e.base e.sha (ret e) (OK e m a) 7 u v3
          (dispatchEvents e.base (S0 e.state) (rootNode m a.type).sszSize (kindW e.state)) := by
        simpa only [dispatchEvents, if_neg var, if_pos k9, List.append_nil, List.cons_append, List.nil_append]
          using (tr2.trans (PcTrace.one p3 (ok_pev A))).mono (by decide : 3 ≤ 7)
      exact ⟨v3, trace, c3, fixPC _ j3.pc,
        by rw [j3.mem, f2.mem, j1.mem], fun j => by rw [j3.regs, f2.regs, j1.regs]⟩
    · obtain ⟨v3, p3, c3, j3⟩ := qstep_bcond_next (ret := ret e) c2 f2.pc
        (by decide) i9440 (by rw [flag9]; exact decide_eq_false k9)
      obtain ⟨v4, p4, c4, f4⟩ := qstep_cmpi (ret := ret e) c3 j3.pc (by decide) i9444
      have tr4 := (tr2.trans (PcTrace.one p3 (ok_pev A))).trans (PcTrace.one p4 (ok_pev A))
      have flag7 : ConditionHolds .EQ v4.pstate = decide (kindW e.state = 7#64) := by
        rw [f4.pstate, qeq_iff, j3.regs, f2.regs, j1.regs, head.x24, seven]
      by_cases k7 : kindW e.state = 7#64
      · obtain ⟨v5, p5, c5, j5⟩ := qstep_bcond_taken (ret := ret e) (d := 9480) c4 f4.pc
          (by decide) i9448 (by decide) (by rw [flag7]; exact decide_eq_true k7)
        have trace : PcTrace e.base e.sha (ret e) (OK e m a) 7 u v5
            (dispatchEvents e.base (S0 e.state) (rootNode m a.type).sszSize (kindW e.state)) := by
          simpa only [dispatchEvents, if_neg var, if_neg k9, if_pos k7, List.append_nil, List.cons_append, List.nil_append]
            using (tr4.trans (PcTrace.one p5 (ok_pev A))).mono (by decide : 5 ≤ 7)
        exact ⟨v5, trace, c5, fixPC _ j5.pc,
          by rw [j5.mem, f4.mem, j3.mem, f2.mem, j1.mem],
          fun j => by rw [j5.regs, f4.regs, j3.regs, f2.regs, j1.regs]⟩
      · have cntEq := (writeFixedDispatch he A var h).resolve_left k9 |>.resolve_left k7
        obtain ⟨v5, p5, c5, j5⟩ := qstep_bcond_next (ret := ret e) c4 f4.pc
          (by decide) i9448 (by rw [flag7]; exact decide_eq_false k7)
        obtain ⟨v6, p6, c6, f6⟩ := qstep_cmp (ret := ret e) c5 j5.pc (by decide) i9452
        have keep5 : ∀ j, v5.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
          fun j => by rw [j5.regs, f4.regs, j3.regs, f2.regs, j1.regs]
        obtain ⟨v7, p7, c7, j7⟩ := qstep_bcond_taken (ret := ret e) (d := 9480) c6 f6.pc
          (by decide) i9456 (by decide) (by rw [f6.pstate, qeq_iff, keep5, keep5, head.x10, head.x12, cntEq]; exact decide_eq_true rfl)
        have trace : PcTrace e.base e.sha (ret e) (OK e m a) 7 u v7
            (dispatchEvents e.base (S0 e.state) (rootNode m a.type).sszSize (kindW e.state)) := by
          simpa only [dispatchEvents, if_neg var, if_neg k9, if_neg k7, List.cons_append, List.nil_append]
            using ((tr4.trans (PcTrace.one p5 (ok_pev A))).trans (PcTrace.one p6 (ok_pev A))).trans
              (PcTrace.one p7 (ok_pev A))
        exact ⟨v7, trace, c7, fixPC _ j7.pc,
          by rw [j7.mem, f6.mem, j5.mem, f4.mem, j3.mem, f2.mem, j1.mem],
          fun j => by rw [j7.regs, f6.regs, keep5]⟩

theorem write_dispatch (he : entry m a) (A : Adm e m a)
    {t u : State} {size : Nat} {st : DState}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u) (head : WriteHead e t u size)
    (h : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st, size)) :
    ∃ v, Pc e.base e.sha (ret e) (OK e m a) 7 u v ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) v ∧
      v.pc = e.base + BitVec.ofNat 64 (if (rootNode m a.type).sszSize = 0 then 9528 else 9480) ∧
      v.mem = u.mem ∧ ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
  obtain ⟨v, trace, ctx, pc, mem, keep⟩ := write_dispatch_trace he A c head h
  exact ⟨v, trace.forget, ctx, pc, mem, keep⟩

/-- Common argument setup for the two write-mode call sites. -/
theorem write_args_trace (A : Adm e m a) {u : State} {o : Nat}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u)
    (pc : u.pc = e.base + BitVec.ofNat 64 o)
    (x19 : u.readReg64 (.gpr 19#5) = cA e.state) (x20 : u.readReg64 (.gpr 20#5) = nodeA e.state)
    (h0 : QPlain o) (h1 : QPlain (o + 4)) (h2 : QPlain (o + 8)) (h3 : QPlain (o + 12))
    (i0 : instrAt o = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0))
    (i1 : instrAt (o + 4) = some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0))
    (i2 : instrAt (o + 8) = some (.addSubImm .W64 .ADD (.gpr 2#5) .sp 0x060#12 false))
    (i3 : instrAt (o + 12) = some (.addSubImm .W64 .ADD (.gpr 3#5) .sp 0x080#12 false)) :
    ∃ t, PcTrace e.base e.sha (ret e) (OK e m a) 4 u t (writeArgEvents e.base (S0 e.state) o) ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t ∧ AtCall e.base e.state u t (o + 16) u.mem := by
  obtain ⟨u1, s1, c1, r1⟩ := qstep_mov (ret := ret e) c pc h0 i0 (by decide) (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := qstep_mov (ret := ret e) c1 r1.pc h1 i1 (by decide) (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := qstep_addi (ret := ret e) c2 (by simpa only [Nat.add_assoc] using r2.pc)
    h2 i2 (by decide) (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := qstep_addi (ret := ret e) c3 (by simpa only [Nat.add_assoc] using r3.pc)
    h3 i3 (by decide) (by decide)
  refine ⟨u4, (((PcTrace.one s1 (ok_pev A)).trans (PcTrace.one s2 (ok_pev A))).trans (PcTrace.one s3 (ok_pev A))).trans
    (PcTrace.one s4 (ok_pev A)), c4, ⟨by simpa only [Nat.add_assoc] using r4.pc,
    by rw [r4.mem, r3.mem, r2.mem, r1.mem], c4.sp, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide), r1.val, x19]
  · rw [r4.other _ (by decide), r3.other _ (by decide), r2.val, r1.other _ (by decide), x20]
  · rw [r4.other _ (by decide), r3.val, readReg64_sp, c2.sp]
  · rw [r4.val, readReg64_sp, c3.sp]
  · intro j lo hi
    rw [r4.other j (fun h => (by decide : ¬19 ≤ (3#5).toNat) (h ▸ lo)), r3.other j (fun h => (by decide : ¬19 ≤ (2#5).toNat) (h ▸ lo)),
      r2.other j (fun h => (by decide : ¬19 ≤ (1#5).toNat) (h ▸ lo)), r1.other j (fun h => (by decide : ¬19 ≤ (0#5).toNat) (h ▸ lo))]

theorem write_args (A : Adm e m a) {u : State} {o : Nat}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u)
    (pc : u.pc = e.base + BitVec.ofNat 64 o)
    (x19 : u.readReg64 (.gpr 19#5) = cA e.state) (x20 : u.readReg64 (.gpr 20#5) = nodeA e.state)
    (h0 : QPlain o) (h1 : QPlain (o + 4)) (h2 : QPlain (o + 8)) (h3 : QPlain (o + 12))
    (i0 : instrAt o = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0))
    (i1 : instrAt (o + 4) = some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0))
    (i2 : instrAt (o + 8) = some (.addSubImm .W64 .ADD (.gpr 2#5) .sp 0x060#12 false))
    (i3 : instrAt (o + 12) = some (.addSubImm .W64 .ADD (.gpr 3#5) .sp 0x080#12 false)) :
    ∃ t, Pc e.base e.sha (ret e) (OK e m a) 4 u t ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t ∧ AtCall e.base e.state u t (o + 16) u.mem := by
  obtain ⟨t, trace, ctx, call⟩ := write_args_trace A c pc x19 x20 h0 h1 h2 h3 i0 i1 i2 i3
  exact ⟨t, trace.forget, ctx, call⟩

/-- Set the slot form and initial cursor for a fixed-size write call. -/
theorem write_fixed_slot_trace (he : entry m a) (A : Adm e m a) {t u v : State} {size : Nat}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) v) (head : WriteHead e t u size)
    (pc : v.pc = e.base + BitVec.ofNat 64 9480) (mem : v.mem = u.mem)
    (keep : ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) :
    ∃ w f, PcTrace e.base e.sha (ret e) (OK e m a) 8 v f (writeFixedEvents e.base (S0 e.state) (nodeA e.state)) ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f ∧ AtCall e.base e.state w f 9512
        (((writeHeadMem e.state t.mem).write64 (S0 e.state + 112#64) 0#64).write64
          (S0 e.state + 136#64) (rZ e.state + msW e.state)) ∧
      f.readReg64 (.gpr 25#5) = rZ e.state ∧ f.readReg64 (.gpr 24#5) = kindW e.state ∧
      f.readReg64 (.gpr 19#5) = cA e.state ∧ f.readReg64 (.gpr 20#5) = nodeA e.state := by
  obtain ⟨v1, p1, c1, pc1, m1, r1⟩ := writeFrameWord_trace A c pc (by decide) i9480 (by decide) (by decide)
  have v1x20 : v1.readReg64 (.gpr 20#5) = nodeA e.state := by rw [r1, keep, head.x20]
  obtain ⟨v2, p2, c2, r2⟩ := qstep_ld (ret := ret e) c1 pc1 (by decide) i9484 (by decide) (by decide)
    v1x20 (rdN he A (k := 32) (by decide))
  obtain ⟨v3, p3, c3, r3⟩ := qstep_addr (ret := ret e) c2 r2.pc (by decide) i9488 (by decide) (by decide)
  have x13 : v3.readReg64 (.gpr 13#5) = rZ e.state + msW e.state := by
    rw [r3.val, r2.other _ (by decide), r1, keep, head.x25, r2.val]
  obtain ⟨v4, p4, c4, pc4, m4, r4⟩ := writeFrameWord_trace A c3 r3.pc (by decide) i9492 (by decide) (by decide)
  have regs : ∀ j : BitVec 5, j ≠ 13#5 → v4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [r4, r3.other j hj, r2.other j hj, r1, keep]
  obtain ⟨f, step, cf, ac⟩ := write_args_trace A c4 pc4
    ((regs _ (by decide)).trans head.x19) ((regs _ (by decide)).trans head.x20)
    (by decide) (by decide) (by decide) (by decide) i9496 i9500 i9504 i9508
  refine ⟨v4, f, ((((p1.trans (PcTrace.one p2 (ok_node he A (k := 32) (by decide)))).trans
    (PcTrace.one p3 (ok_pev A))).trans p4).trans step), cf, ?_, ?_⟩
  · refine ⟨ac.pc, ?_, ac.sp, ac.x0, ac.x1, ac.x2, ac.x3, ac.keep⟩
    rw [ac.mem, m4, r3.mem, r2.mem, m1, mem, head.mem, x13, xzr_zero]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ac.keep _ (by decide) (by decide), regs _ (by decide), head.x25]
    · rw [ac.keep _ (by decide) (by decide), regs _ (by decide), head.x24]
    · rw [ac.keep _ (by decide) (by decide), regs _ (by decide), head.x19]
    · rw [ac.keep _ (by decide) (by decide), regs _ (by decide), head.x20]

theorem write_fixed_slot (he : entry m a) (A : Adm e m a) {t u v : State} {size : Nat}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) v) (head : WriteHead e t u size)
    (pc : v.pc = e.base + BitVec.ofNat 64 9480) (mem : v.mem = u.mem)
    (keep : ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) :
    ∃ w f, Pc e.base e.sha (ret e) (OK e m a) 8 v f ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f ∧ AtCall e.base e.state w f 9512
        (((writeHeadMem e.state t.mem).write64 (S0 e.state + 112#64) 0#64).write64
          (S0 e.state + 136#64) (rZ e.state + msW e.state)) ∧
      f.readReg64 (.gpr 25#5) = rZ e.state ∧ f.readReg64 (.gpr 24#5) = kindW e.state ∧
      f.readReg64 (.gpr 19#5) = cA e.state ∧ f.readReg64 (.gpr 20#5) = nodeA e.state := by
  obtain ⟨w, f, trace, ctx, call, keep'⟩ := write_fixed_slot_trace he A c head pc mem keep
  exact ⟨w, f, trace.forget, ctx, call, keep'⟩

/-- Set the slot form for a variable-size write call. -/
theorem write_variable_slot_trace (A : Adm e m a) {t u v : State} {size : Nat}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) v) (head : WriteHead e t u size)
    (pc : v.pc = e.base + BitVec.ofNat 64 9528) (mem : v.mem = u.mem)
    (keep : ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) :
    ∃ w f, PcTrace e.base e.sha (ret e) (OK e m a) 6 v f (writeVariableEvents e.base (S0 e.state)) ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f ∧ AtCall e.base e.state w f 9552
        ((writeHeadMem e.state t.mem).write64 (S0 e.state + 112#64) topW) ∧
      f.readReg64 (.gpr 25#5) = rZ e.state ∧ f.readReg64 (.gpr 24#5) = kindW e.state ∧
      f.readReg64 (.gpr 19#5) = cA e.state ∧ f.readReg64 (.gpr 20#5) = nodeA e.state := by
  obtain ⟨v1, p1, c1, r1⟩ := qstep_movz (ret := ret e) c pc (by decide) i9528 (by decide) (by decide)
  obtain ⟨v2, p2, c2, pc2, m2, r2⟩ := writeFrameWord_trace A c1 r1.pc (by decide) i9532 (by decide) (by decide)
  have regs : ∀ j : BitVec 5, j ≠ 13#5 → v2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [r2, r1.other j hj, keep]
  obtain ⟨f, step, cf, ac⟩ := write_args_trace A c2 pc2
    ((regs _ (by decide)).trans head.x19) ((regs _ (by decide)).trans head.x20)
    (by decide) (by decide) (by decide) (by decide) i9536 i9540 i9544 i9548
  refine ⟨v2, f, ((PcTrace.one p1 (ok_pev A)).trans p2).trans step, cf, ?_, ?_⟩
  · refine ⟨ac.pc, ?_, ac.sp, ac.x0, ac.x1, ac.x2, ac.x3, ac.keep⟩
    rw [ac.mem, m2, r1.mem, mem, head.mem, r1.val]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ac.keep _ (by decide) (by decide), regs _ (by decide), head.x25]
    · rw [ac.keep _ (by decide) (by decide), regs _ (by decide), head.x24]
    · rw [ac.keep _ (by decide) (by decide), regs _ (by decide), head.x19]
    · rw [ac.keep _ (by decide) (by decide), regs _ (by decide), head.x20]

theorem write_variable_slot (A : Adm e m a) {t u v : State} {size : Nat}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) v) (head : WriteHead e t u size)
    (pc : v.pc = e.base + BitVec.ofNat 64 9528) (mem : v.mem = u.mem)
    (keep : ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) :
    ∃ w f, Pc e.base e.sha (ret e) (OK e m a) 6 v f ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f ∧ AtCall e.base e.state w f 9552
        ((writeHeadMem e.state t.mem).write64 (S0 e.state + 112#64) topW) ∧
      f.readReg64 (.gpr 25#5) = rZ e.state ∧ f.readReg64 (.gpr 24#5) = kindW e.state ∧
      f.readReg64 (.gpr 19#5) = cA e.state ∧ f.readReg64 (.gpr 20#5) = nodeA e.state := by
  obtain ⟨w, f, trace, ctx, call, keep'⟩ := write_variable_slot_trace A c head pc mem keep
  exact ⟨w, f, trace.forget, ctx, call, keep'⟩

end
end Ssz.ARM64.ssz_deserialize
