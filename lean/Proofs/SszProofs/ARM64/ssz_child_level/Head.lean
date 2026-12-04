import SszProofs.ARM64.ssz_child_level.Defs

/-!
`ssz_child_level` from its entry (624) up to the BL (924): ENTER, the
prologue, the mode path (fixed, variable or fields) and the argument moves.
`MEntry` collects the machine facts the run needs; `to_bl` gives the segment,
its events `preTr`, `Ctx` relative to the state after ENTER, the memory at the
BL `memBl` and the argument registers of `ssz_value_level`.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The machine facts of the run. -/
structure MEntry (base sha : BitVec 64) (s : State) : Prop where
  linked : Linked base sha s.mem
  running : s.status = .Running
  pc : s.pc = base + BitVec.ofNat 64 624
  spAligned : s.sp.toNat % 16 = 0
  room : 128 ≤ s.sp.toNat
  stackPerm : ∀ k, k < 128 →
    s.mem.canRead (s.sp + (0 - BitVec.ofNat 64 128) + BitVec.ofNat 64 k) 1 = true ∧
      s.mem.canWrite (s.sp + (0 - BitVec.ofNat 64 128) + BitVec.ofNat 64 k) 1 = true
  frameOut : ∀ p, Within (s.sp + (0 - BitVec.ofNat 64 128)) 96 p → ¬W s p
  rI : RdOk (s0 s) (W0 s) (cX s + 0#64)
  rM : RdOk (s0 s) (W s) (cL s + 0#64)
  rA : RdOk (s0 s) (W s) (cL s + 16#64)
  fixed : cM s = 1#64 → RdOk (s0 s) (W s) (cL s + 24#64) ∧ RdOk (s0 s) (W s) (cL s + 32#64)
  var : cM s = 2#64 → RdOk (s0 s) (W0 s) (cL s + 64#64) ∧ RdOk (s0 s) (W0 s) (cL s + 72#64) ∧
    RdOk (s0 s) (W s) (cL s + 24#64) ∧
    (∀ k, k < nOf (m0 s) (cL s) (cI s) → RdOk (s0 s) (W s) (vAt (m0 s) k (v0Of (m0 s) (cL s) (cI s)) + 0#64)) ∧
    WalkRoom (s0 s) (W s) (cL s)
  cont : cM s ≠ 1#64 → cM s ≠ 2#64 → cM s ≠ 4#64 → ContOk (s0 s) (W s) (cL s) (cC s) (cI s)
  pos : cM s = 4#64 → PosOk (s0 s) (W s) (cL s) (cC s) (cI s)

theorem rd_mono {s : State} {W W' : BitVec 64 → Prop} {a : BitVec 64} (h : RdOk s W a) (hW : ∀ p, W' p → W p) :
    RdOk s W' a := ⟨h.1, fun p hp hw => h.2 p hp (hW p hw)⟩

theorem w0_w {s : State} (p : BitVec 64) (h : W0 s p) : W s p := Or.inl h

variable {base sha ret : BitVec 64} {s : State}

theorem s0_sp (s : State) : (enterState s 128).sp = s.sp + (0 - BitVec.ofNat 64 128) := (enter_regs s 128).1

theorem s0_reg (s : State) (j : BitVec 5) (h : j ≠ 29#5) : (s0 s).readReg64 (.gpr j) = s.readReg64 (.gpr j) :=
  (enter_regs s 128).2.2.2.2.1 j h

theorem slot_room (E : MEntry base sha s) : SlotRoom (s0 s) (W s) where
  aligned := by
    rw [s0_sp]; exact aligned_sub _ _ E.spAligned (by decide) E.room
  perm := by
    intro i hi
    rw [(enter_regs s 128).2.2.2.2.2, enter_canWrite, s0_sp, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (E.stackPerm (96 + i) (by omega)).2
  region := fun p hp => Or.inl (Or.inl hp)

/-- ENTER: the segment to 652 and `Ctx` at the state after ENTER. -/
theorem enter (E : MEntry base sha s) :
    Seg base sha ret s (s0 s) (enterTrace base 624 s.sp 128) ∧
      Ctx base sha (s0 s) F18 (W0 s) (s0 s) ∧ (s0 s).pc = base + BitVec.ofNat 64 652 := by
  have ready : EnterReady base sha 624 128 s :=
    ⟨E.linked, E.running, E.pc, E.spAligned, by decide, by decide, E.room,
      fun k hk => (E.stackPerm k (by omega)).2⟩
  obtain ⟨_, l7, st7⟩ := enter_run enter_code ready
  obtain ⟨_, pc7, _⟩ := enter_regs s 128
  refine ⟨enter_seg enter_code ready, Ctx.start l7 st7, ?_⟩
  rw [pc7, E.pc]; simp only [pc_next]

/-- The mode paths from 672 to 912. -/
theorem modes {t : State} (E : MEntry base sha s) (c : Ctx base sha (s0 s) F18 (W s) t)
    (cw : Ctx base sha (s0 s) F18 (W0 s) t) (pc : t.pc = base + BitVec.ofNat 64 672) (mem : t.mem = m0 s)
    (h9 : t.readReg64 (.gpr 9#5) = cM s) (h19 : t.readReg64 (.gpr 19#5) = cC s)
    (h20 : t.readReg64 (.gpr 20#5) = cL s) (h21 : t.readReg64 (.gpr 21#5) = cI s)
    (hfound : cM s = 4#64 → ∃ k, posIdx s = some k) :
    ∃ u, Seg base sha ret t u (modeTr base s) ∧ Ctx base sha (s0 s) F18 (W s) u ∧
      u.pc = base + BitVec.ofNat 64 912 ∧ u.readReg64 (.gpr 1#5) = argA s ∧
      u.mem = (((memW s).write64 (S0 s + 96#64) (slotP s)).write64 (S0 s + 104#64) (slotB s)).write64
        (S0 s + 112#64) (slotF s) ∧
      (∀ j : BitVec 5, 18 ≤ j.toNat → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  have room := slot_room E
  by_cases h1 : cM s = 1#64
  · obtain ⟨okB, okC⟩ := E.fixed h1
    obtain ⟨u, sg, cu, pcu, x1, mu, ou⟩ := fields (ret := ret) c pc (by decide) (by decide) (by decide) room
      (by rw [h9, h1]) h20 h21 okB okC E.rA
    refine ⟨u, ?_, cu, pcu, ?_, ?_, ?_⟩
    · unfold modeTr; rw [if_pos h1]; exact sg
    · rw [x1]; unfold argA; rw [if_pos h1]
    · rw [mu, mem]; unfold memW slotP slotB slotF; simp only [if_pos h1]
    · intro j hj; exact ou j (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
        (by intro h; subst h; simp at hj)
  obtain ⟨u1, s1, c1, f1⟩ := step_cmpi (ret := ret) c pc (by decide) i672
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret) (d := 712) c1 f1.pc (by decide) i676 (by decide)
    (by rw [cond_ne f1.pstate h9]; simp only [Bool.not_eq_true']; exact decide_eq_false h1)
  have g2 : ∀ j, u2.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
  have m2 : u2.mem = t.mem := by rw [j2.mem, f1.mem]
  by_cases h2 : cM s = 2#64
  · obtain ⟨rwi, rwv, rb, rl, walk⟩ := E.var h2
    have cw2 : Ctx base sha (s0 s) F18 (W0 s) u2 :=
      ⟨c2.linked, c2.running, c2.sp, c2.regs, c2.keep, fun p hp => by
        rw [m2]; exact cw.same p hp⟩
    obtain ⟨u, sg, cu, pcu, x1, mu, ou⟩ := var (ret := ret) cw2 j2.pc (by decide) (by decide) (by decide)
      (by decide) w0_w room walk (by rw [g2, h9, h2]) (by rw [g2, h20]) (by rw [g2, h21])
      rwi rwv (rd_mono rb w0_w) (fun k hk => rd_mono (rl k hk) w0_w) E.rA
    refine ⟨u, ?_, cu, pcu, ?_, ?_, ?_⟩
    · unfold modeTr; rw [if_neg h1, if_pos h2]
      have h := s1.trans (s2.trans sg)
      simpa only [List.cons_append, List.nil_append] using h
    · rw [x1]; unfold argA; rw [if_neg h1, if_pos h2]
    · rw [mu, m2, mem]; unfold memW slotP slotB slotF; simp only [if_neg h1, if_pos h2]
    · intro j hj
      rw [ou j (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
        (by intro h; subst h; simp at hj), g2]
  · by_cases h4 : cM s = 4#64
    · obtain ⟨k, hk⟩ := hfound h4
      obtain ⟨u, sg, cu, pcu, x1, mu, ou⟩ := pos_found (ret := ret) (k := k) c2 j2.pc
        ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ room
        (by rw [g2, h9]) h2 h4 (by rw [g2, h19]) (by rw [g2, h20]) (by rw [g2, h21]) (E.pos h4) hk
      refine ⟨u, ?_, cu, pcu, ?_, ?_, ?_⟩
      · unfold modeTr; rw [if_neg h1, if_neg h2, if_pos h4]
        have h := s1.trans (s2.trans sg)
        simpa only [List.cons_append, List.nil_append] using h
      · rw [x1]; unfold argA posR; rw [if_neg h1, if_neg h2, if_pos h4, hk] <;> rfl
      · rw [mu, m2, mem]; unfold memW slotP slotB slotF posR
        simp only [if_neg h1, if_neg h2, if_pos h4, hk, Option.getD_some] <;> rfl
      · intro j hj
        have ne : ∀ k : Nat, k < 18 → j ≠ BitVec.ofNat 5 k := by
          intro k hk h; subst h; simp at hj; omega
        rw [ou j (ne 1 (by omega)) (ne 10 (by omega)) (ne 11 (by omega)) (ne 12 (by omega)) (ne 13 (by omega))
          (ne 14 (by omega)) (ne 15 (by omega)) (ne 16 (by omega)) (ne 17 (by omega)), g2]
    · obtain ⟨u, sg, cu, pcu, x1, mu, ou⟩ := cont (ret := ret) c2 j2.pc
        ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ room
        (by rw [g2, h9]) h2 h4 (by rw [g2, h19]) (by rw [g2, h20]) (by rw [g2, h21]) (E.cont h1 h2 h4)
      refine ⟨u, ?_, cu, pcu, ?_, ?_, ?_⟩
      · unfold modeTr; rw [if_neg h1, if_neg h2, if_neg h4]
        have h := s1.trans (s2.trans sg)
        simpa only [List.cons_append, List.nil_append] using h
      · rw [x1]; unfold argA; rw [if_neg h1, if_neg h2, if_neg h4]
      · rw [mu, m2, mem]; unfold memW slotP slotB slotF; simp only [if_neg h1, if_neg h2, if_neg h4]
      · intro j hj
        have ne : ∀ k : Nat, k < 18 → j ≠ BitVec.ofNat 5 k := by
          intro k hk h; subst h; simp at hj; omega
        rw [ou j (ne 1 (by omega)) (ne 10 (by omega)) (ne 11 (by omega)) (ne 12 (by omega)) (ne 13 (by omega))
          (ne 14 (by omega)) (ne 16 (by omega)) (ne 17 (by omega)), g2]

/-- POSITIONS mode with no field at position `index`: 672 to 936. -/
theorem modes_gap {t : State} (E : MEntry base sha s) (c : Ctx base sha (s0 s) F18 (W s) t)
    (pc : t.pc = base + BitVec.ofNat 64 672) (mem : t.mem = m0 s)
    (h9 : t.readReg64 (.gpr 9#5) = cM s) (h19 : t.readReg64 (.gpr 19#5) = cC s)
    (h20 : t.readReg64 (.gpr 20#5) = cL s) (h21 : t.readReg64 (.gpr 21#5) = cI s)
    (h4 : cM s = 4#64) (hg : posIdx s = none) :
    ∃ u, Seg base sha ret t u (modeTr base s) ∧ Ctx base sha (s0 s) F18 (W s) u ∧
      u.pc = base + BitVec.ofNat 64 936 ∧ u.mem = m0 s := by
  have room := slot_room E
  have h1 : ¬cM s = 1#64 := by rw [h4]; decide
  have h2 : ¬cM s = 2#64 := by rw [h4]; decide
  obtain ⟨u1, s1, c1, f1⟩ := step_cmpi (ret := ret) c pc (by decide) i672
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret) (d := 712) c1 f1.pc (by decide) i676 (by decide)
    (by rw [cond_ne f1.pstate h9]; simp only [Bool.not_eq_true']; exact decide_eq_false h1)
  have g2 : ∀ j, u2.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
  have m2 : u2.mem = t.mem := by rw [j2.mem, f1.mem]
  obtain ⟨u, sg, cu, pcu, mu, ou⟩ := pos_gap (ret := ret) c2 j2.pc
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    (by rw [g2, h9]) h2 h4 (by rw [g2, h19]) (by rw [g2, h20]) (by rw [g2, h21]) (E.pos h4) hg
  refine ⟨u, ?_, cu, pcu, by rw [mu, m2, mem]⟩
  unfold modeTr; rw [if_neg h1, if_neg h2, if_pos h4]
  have h := s1.trans (s2.trans sg)
  simpa only [List.cons_append, List.nil_append] using h

/-- The events from the entry to `mov x0, #SSZ_PATH_INTO_GAP`, 624 to 936. -/
def gapTr (base : BitVec 64) (s : State) : List Event :=
  enterTrace base 624 s.sp 128 ++ proTrace base (S0 s) (cL s) (cX s) ++ modeTr base s ++ [pev base 936 (S0 s)]

/-- From the entry to the LEAVE of the gap path (940). -/
theorem to_gap (E : MEntry base sha s) (h4 : cM s = 4#64) (hg : posIdx s = none) :
    ∃ u, Seg base sha ret s u (gapTr base s) ∧ Ctx base sha (s0 s) F18 (W s) u ∧
      u.pc = base + BitVec.ofNat 64 940 ∧ u.mem = m0 s ∧ u.readReg64 (.gpr 0#5) = 27#64 := by
  obtain ⟨seg0, c0, pc0⟩ := enter (ret := ret) E
  obtain ⟨u1, s1, c1, po⟩ := pro (ret := ret) c0 pc0 (by decide) (by decide) (by decide) (by decide) (by decide)
    E.rI (rd_mono E.rM w0_w)
  obtain ⟨u2, s2, c2, pc2, m2⟩ := modes_gap (ret := ret) E (c1.widen w0_w) po.pc po.mem po.x9 po.x19
    po.x20 po.x21 h4 hg
  obtain ⟨u3, s3, c3, r3⟩ := step_movz (ret := ret) c2 pc2 (by decide) i936 (by decide) (by decide)
  refine ⟨u3, ?_, c3, r3.pc, by rw [r3.mem, m2], by rw [r3.val]; rfl⟩
  have h := seg0.trans (s1.trans (s2.trans s3))
  unfold gapTr
  simpa only [List.append_assoc] using h

/-- From the entry to the BL. -/
theorem to_bl (E : MEntry base sha s) (hfound : cM s = 4#64 → ∃ k, posIdx s = some k) :
    ∃ u, Seg base sha ret s u (preTr base s) ∧ Ctx base sha (s0 s) F18 (W s) u ∧
      u.pc = base + BitVec.ofNat 64 924 ∧ u.mem = memBl s ∧ u.readReg64 (.gpr 0#5) = cC s ∧
      u.readReg64 (.gpr 1#5) = argA s ∧ u.readReg64 (.gpr 2#5) = S0 s + 96#64 ∧
      u.readReg64 (.gpr 3#5) = cH s := by
  obtain ⟨seg0, c0, pc0⟩ := enter (ret := ret) E
  obtain ⟨u1, s1, c1, po⟩ := pro (ret := ret) c0 pc0 (by decide) (by decide) (by decide) (by decide) (by decide)
    E.rI (rd_mono E.rM w0_w)
  obtain ⟨u2, s2, c2, pc2, x1_2, m2, o2⟩ := modes (ret := ret) E (c1.widen w0_w) c1 po.pc po.mem po.x9 po.x19
    po.x20 po.x21 hfound
  obtain ⟨u3, s3, c3, at3⟩ := args_run (ret := ret) c2 pc2 (by decide) (by decide) (by decide)
  refine ⟨u3, ?_, c3, at3.pc, by rw [at3.mem, m2]; rfl, ?_, ?_, ?_, ?_⟩
  · have h := seg0.trans (s1.trans (s2.trans s3))
    unfold preTr
    simpa only [List.append_assoc] using h
  · rw [at3.x0, o2 _ (by decide), po.x19]
  · rw [at3.other _ (by decide) (by decide) (by decide), x1_2]
  · rw [at3.x2, c2.sp]
  · rw [at3.x3, o2 _ (by decide), po.x22]

end Ssz.ARM64.ssz_child_level
