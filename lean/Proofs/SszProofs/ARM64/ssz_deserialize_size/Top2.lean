import SszProofs.ARM64.ssz_deserialize_size.Top

/-!
`ssz_deserialize_size`: the two ways from the CBZ (7448) to a BL of `ssz_decode_value`.
`fix_go`: a fixed-size root that passes the size check (7452..7528); `var_go`: a
variable-size root (7544..7568). Machine level.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags pc_next flags_z)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop} {P : Event → Prop}

theorem xzr_zero (t : State) : t.readReg64 .xzr = 0#64 := rfl

/-- The frame words the DE_TOP head writes: writable, inside `W`. -/
structure FrameW (s : State) (W : BitVec 64 → Prop) : Prop where
  wsl : ∀ k, k < 48 → (m0 s).canWrite (S0 s + 96#64 + BitVec.ofNat 64 k) 1 = true
  hWs : ∀ p, Within (S0 s + 96#64) 48 p → W p

theorem frameW_word {t : State} (c : Ctx base sha (s0 s) F18 W t) (fw : FrameW s W) (k : Nat) (h1 : 96 ≤ k)
    (h2 : k + 8 ≤ 144) :
    t.mem.canWrite (S0 s + BitVec.ofNat 64 k) 8 = true ∧ ∀ p, Within (S0 s + BitVec.ofNat 64 k) 8 p → W p := by
  rw [frOff _ k h1]
  exact ⟨cw_fr c fw.wsl (by omega), fun p hp => fw.hWs p (within_sub (by omega) (by norm_num) hp)⟩

/-- The fixed-size slot and cursor preparation at offsets 7496 to 7524. -/
def fixCallEvents (base : BitVec 64) (s : State) : List Event :=
  [aev base 7496 (S0 s) true (S0 s + 112#64), aev base 7500 (S0 s) false (nodeA s + 32#64),
    pev base 7504 (S0 s), aev base 7508 (S0 s) true (S0 s + 136#64),
    pev base 7512 (S0 s), pev base 7516 (S0 s), pev base 7520 (S0 s), pev base 7524 (S0 s)]

/-- The variable-size slot preparation at offsets 7544 to 7564. -/
def varCallEvents (base : BitVec 64) (s : State) : List Event :=
  [pev base 7544 (S0 s), aev base 7548 (S0 s) true (S0 s + 112#64),
    pev base 7552 (S0 s), pev base 7556 (S0 s), pev base 7560 (S0 s), pev base 7564 (S0 s)]

/-- The branch sequence preceding the fixed-size call setup. -/
def fixGoEvents (base : BitVec 64) (s : State) : List Event :=
  ([pev base 7448 (S0 s), pev base 7452 (S0 s), pev base 7456 (S0 s)] ++
    (if kindW s = 9#64 then [] else
      [pev base 7460 (S0 s), pev base 7464 (S0 s)] ++
        (if kindW s = 7#64 then [] else [pev base 7468 (S0 s), pev base 7472 (S0 s)]))) ++
    fixCallEvents base s

/-- The branch sequence preceding the variable-size call setup. -/
def varGoEvents (base : BitVec 64) (s : State) : List Event :=
  pev base 7448 (S0 s) :: varCallEvents base s

theorem fix_call_trace {u v : State} (c : Ctx base sha (s0 s) F18 W v) (hb : SetB base s u)
    (pcv : v.pc = base + BitVec.ofNat 64 7496) (memv : v.mem = u.mem) (spv : v.sp = S0 s)
    (rv : ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (hp : ∀ o, P (pev base o (S0 s))) (al : (S0 s).toNat % 16 = 0) (fw : FrameW s W)
    (okM : RdOk (s0 s) W (nodeA s + 32#64))
    (h112 : P (aev base 7496 (S0 s) true (S0 s + 112#64))) (h32 : P (aev base 7500 (S0 s) false (nodeA s + 32#64)))
    (h136 : P (aev base 7508 (S0 s) true (S0 s + 136#64))) :
    ∃ t, PcTrace base sha ret P 8 v t (fixCallEvents base s) ∧ Ctx base sha (s0 s) F18 W t ∧ AtCall base s u t 7528 (memP base s) := by
  obtain ⟨w112, W112⟩ := frameW_word c fw 112 (by omega) (by omega)
  obtain ⟨u1, s1, c1, pc1, m1, g1, sp1⟩ := qstep_str_sp (ret := ret) c pcv (by decide) i7496
    (by rw [spv]; exact al) (by rw [spv]; exact w112) (fun p hp => by rw [spv] at hp; exact W112 p hp)
  rw [spv] at s1
  rw [spv, xzr_zero] at m1
  have x20_1 : u1.readReg64 (.gpr 20#5) = nodeA s := by rw [g1, rv, hb.x20]
  obtain ⟨u2, s2, c2, r2⟩ := qstep_ld (ret := ret) c1 pc1 (by decide) i7500 (by decide) (by decide) x20_1 okM
  obtain ⟨u3, s3, c3, r3⟩ := qstep_addr (ret := ret) c2 r2.pc (by decide) i7504 (by decide) (by decide)
  have x13_3 : u3.readReg64 (.gpr 13#5) = z0 + msW s := by
    rw [r3.val, r2.other 25#5 (by decide), g1, rv, hb.x25, r2.val]
  have sp3 : u3.sp = S0 s := c3.sp
  obtain ⟨w136, W136⟩ := frameW_word c3 fw 136 (by omega) (by omega)
  obtain ⟨u4, s4, c4, pc4, m4, g4, sp4⟩ := qstep_str_sp (ret := ret) c3 r3.pc (by decide) i7508
    (by rw [sp3]; exact al) (by rw [sp3]; exact w136) (fun p hp => by rw [sp3] at hp; exact W136 p hp)
  rw [sp3] at s4
  rw [sp3, x13_3] at m4
  obtain ⟨u5, s5, c5, r5⟩ := qstep_mov (ret := ret) c4 pc4 (by decide) i7512 (by decide) (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := qstep_mov (ret := ret) c5 r5.pc (by decide) i7516 (by decide) (by decide)
  obtain ⟨u7, s7, c7, r7⟩ := qstep_addi (ret := ret) c6 r6.pc (by decide) i7520 (by decide) (by decide)
  obtain ⟨u8, s8, c8, r8⟩ := qstep_addi (ret := ret) c7 r7.pc (by decide) i7524 (by decide) (by decide)
  have k4 : ∀ j : BitVec 5, j ≠ 13#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h => by
    rw [g4, r3.other j h, r2.other j h, g1, rv]
  have k8 : ∀ j : BitVec 5, j.toNat ≠ 0 → j.toNat ≠ 1 → j.toNat ≠ 2 → j.toNat ≠ 3 →
      u8.readReg64 (.gpr j) = u4.readReg64 (.gpr j) := by
    intro j h0 h1 h2 h3
    rw [r8.other j (fun h => h3 (by rw [h]; rfl)), r7.other j (fun h => h2 (by rw [h]; rfl)),
      r6.other j (fun h => h1 (by rw [h]; rfl)), r5.other j (fun h => h0 (by rw [h]; rfl))]
  refine ⟨u8, ?_, c8, ⟨r8.pc, ?_, c8.sp, ?_, ?_, ?_, ?_, fun j h1 h2 => ?_⟩⟩
  · exact (((((((PcTrace.one s1 h112).trans (PcTrace.one s2 h32)).trans (PcTrace.one s3 (hp _))).trans (PcTrace.one s4 h136)).trans
      (PcTrace.one s5 (hp _))).trans (PcTrace.one s6 (hp _))).trans (PcTrace.one s7 (hp _))).trans (PcTrace.one s8 (hp _))
  · rw [r8.mem, r7.mem, r6.mem, r5.mem, m4, r3.mem, r2.mem, m1, memv, hb.mem, memB_eq]
    rfl
  · rw [r8.other 0#5 (by decide), r7.other 0#5 (by decide), r6.other 0#5 (by decide), r5.val,
      k4 _ (by decide), hb.x19]
  · rw [r8.other 1#5 (by decide), r7.other 1#5 (by decide), r6.val, r5.other 20#5 (by decide),
      k4 _ (by decide), hb.x20]
  · rw [r8.other 2#5 (by decide), r7.val, readReg64_sp, c6.sp]
  · rw [r8.val, readReg64_sp, c7.sp]
  · rw [k8 j (by omega) (by omega) (by omega) (by omega), k4 j (by intro h; rw [h] at h1; simp at h1)]

theorem var_call_trace {u v : State} (c : Ctx base sha (s0 s) F18 W v) (hb : SetB base s u)
    (pcv : v.pc = base + BitVec.ofNat 64 7544) (memv : v.mem = u.mem) (spv : v.sp = S0 s)
    (rv : ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (hp : ∀ o, P (pev base o (S0 s))) (al : (S0 s).toNat % 16 = 0) (fw : FrameW s W)
    (h112 : P (aev base 7548 (S0 s) true (S0 s + 112#64))) :
    ∃ t, PcTrace base sha ret P 6 v t (varCallEvents base s) ∧ Ctx base sha (s0 s) F18 W t ∧ AtCall base s u t 7568 (memV base s) := by
  obtain ⟨u1, s1, c1, r1⟩ := qstep_movz (ret := ret) c pcv (by decide) i7544 (by decide) (by decide)
  have sp1 : u1.sp = S0 s := c1.sp
  obtain ⟨w112, W112⟩ := frameW_word c1 fw 112 (by omega) (by omega)
  obtain ⟨u2, s2, c2, pc2, m2, g2, sp2⟩ := qstep_str_sp (ret := ret) c1 r1.pc (by decide) i7548
    (by rw [sp1]; exact al) (by rw [sp1]; exact w112) (fun p hp => by rw [sp1] at hp; exact W112 p hp)
  rw [sp1] at s2
  rw [sp1, r1.val] at m2
  obtain ⟨u3, s3, c3, r3⟩ := qstep_mov (ret := ret) c2 pc2 (by decide) i7552 (by decide) (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := qstep_mov (ret := ret) c3 r3.pc (by decide) i7556 (by decide) (by decide)
  obtain ⟨u5, s5, c5, r5⟩ := qstep_addi (ret := ret) c4 r4.pc (by decide) i7560 (by decide) (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := qstep_addi (ret := ret) c5 r5.pc (by decide) i7564 (by decide) (by decide)
  have k2 : ∀ j : BitVec 5, j ≠ 13#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h => by
    rw [g2, r1.other j h, rv]
  have k6 : ∀ j : BitVec 5, j.toNat ≠ 0 → j.toNat ≠ 1 → j.toNat ≠ 2 → j.toNat ≠ 3 →
      u6.readReg64 (.gpr j) = u2.readReg64 (.gpr j) := by
    intro j h0 h1 h2 h3
    rw [r6.other j (fun h => h3 (by rw [h]; rfl)), r5.other j (fun h => h2 (by rw [h]; rfl)),
      r4.other j (fun h => h1 (by rw [h]; rfl)), r3.other j (fun h => h0 (by rw [h]; rfl))]
  refine ⟨u6, ?_, c6, ⟨r6.pc, ?_, c6.sp, ?_, ?_, ?_, ?_, fun j h1 h2 => ?_⟩⟩
  · exact (((((PcTrace.one s1 (hp _)).trans (PcTrace.one s2 h112)).trans (PcTrace.one s3 (hp _))).trans (PcTrace.one s4 (hp _))).trans
      (PcTrace.one s5 (hp _))).trans (PcTrace.one s6 (hp _))
  · rw [r6.mem, r5.mem, r4.mem, r3.mem, m2, r1.mem, memv, hb.mem, memB_eq]
    rfl
  · rw [r6.other 0#5 (by decide), r5.other 0#5 (by decide), r4.other 0#5 (by decide), r3.val,
      k2 _ (by decide), hb.x19]
  · rw [r6.other 1#5 (by decide), r5.other 1#5 (by decide), r4.val, r3.other 20#5 (by decide),
      k2 _ (by decide), hb.x20]
  · rw [r6.other 2#5 (by decide), r5.val, readReg64_sp, c4.sp]
  · rw [r6.val, readReg64_sp, c5.sp]
  · rw [k6 j (by omega) (by omega) (by omega) (by omega), k2 j (by intro h; rw [h] at h1; simp at h1)]

theorem fix_go_trace {u : State} (c : Ctx base sha (s0 s) F18 W u) (hb : SetB base s u)
    (hp : ∀ o, P (pev base o (S0 s))) (al : (S0 s).toNat % 16 = 0) (fw : FrameW s W)
    (okM : RdOk (s0 s) W (nodeA s + 32#64))
    (h112 : P (aev base 7496 (S0 s) true (S0 s + 112#64))) (h32 : P (aev base 7500 (S0 s) false (nodeA s + 32#64)))
    (h136 : P (aev base 7508 (S0 s) true (S0 s + 136#64)))
    (nz : szz s ≠ 0#64) (ok : kindW s = 9#64 ∨ kindW s = 7#64 ∨ cnt s = szz s) :
    ∃ t, PcTrace base sha ret P 15 u t (fixGoEvents base s) ∧ Ctx base sha (s0 s) F18 W t ∧ AtCall base s u t 7528 (memP base s) := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_cbz_next (ret := ret) c hb.pc (by decide) i7448 (by rw [hb.x12]; exact nz)
  have x24_1 : u1.readReg64 (.gpr 24#5) = kindW s := by rw [j1.regs, hb.x24]
  obtain ⟨u2, s2, c2, f2⟩ := qstep_cmpi (ret := ret) c1 j1.pc (by decide) i7452
  by_cases k9 : kindW s = 9#64
  · obtain ⟨u3, s3, c3, j3⟩ := qstep_bcond_taken (ret := ret) (d := 7496) c2 f2.pc (by decide) i7456 (by decide)
      (by rw [f2.pstate, qeq_iff, x24_1, nine, k9]; rfl)
    obtain ⟨t, pt, ct, ac⟩ := fix_call_trace c3 hb j3.pc (by rw [j3.mem, f2.mem, j1.mem]) c3.sp
      (fun j => by rw [j3.regs, f2.regs, j1.regs]) hp al fw okM h112 h32 h136
    simp only [fixGoEvents, if_pos k9, List.append_nil]
    exact ⟨t, ((((PcTrace.one s1 (hp _)).trans (PcTrace.one s2 (hp _))).trans (PcTrace.one s3 (hp _))).trans pt).mono (by omega),
      ct, ac⟩
  obtain ⟨u3, s3, c3, j3⟩ := qstep_bcond_next (ret := ret) c2 f2.pc (by decide) i7456
    (by rw [f2.pstate, qeq_iff, x24_1, nine]; exact decide_eq_false k9)
  obtain ⟨u4, s4, c4, f4⟩ := qstep_cmpi (ret := ret) c3 j3.pc (by decide) i7460
  have x24_3 : u3.readReg64 (.gpr 24#5) = kindW s := by rw [j3.regs, f2.regs, x24_1]
  have p4 : PcTrace base sha ret P 4 u u4
      [pev base 7448 (S0 s), pev base 7452 (S0 s), pev base 7456 (S0 s), pev base 7460 (S0 s)] :=
    (((PcTrace.one s1 (hp _)).trans (PcTrace.one s2 (hp _))).trans (PcTrace.one s3 (hp _))).trans (PcTrace.one s4 (hp _))
  by_cases k7 : kindW s = 7#64
  · obtain ⟨u5, s5, c5, j5⟩ := qstep_bcond_taken (ret := ret) (d := 7496) c4 f4.pc (by decide) i7464 (by decide)
      (by rw [f4.pstate, qeq_iff, x24_3, seven, k7]; rfl)
    obtain ⟨t, pt, ct, ac⟩ := fix_call_trace c5 hb j5.pc (by rw [j5.mem, f4.mem, j3.mem, f2.mem, j1.mem]) c5.sp
      (fun j => by rw [j5.regs, f4.regs, j3.regs, f2.regs, j1.regs]) hp al fw okM h112 h32 h136
    simp only [fixGoEvents, if_neg k9, if_pos k7, List.append_nil]
    exact ⟨t, ((p4.trans (PcTrace.one s5 (hp _))).trans pt).mono (by omega), ct, ac⟩
  obtain ⟨u5, s5, c5, j5⟩ := qstep_bcond_next (ret := ret) c4 f4.pc (by decide) i7464
    (by rw [f4.pstate, qeq_iff, x24_3, seven]; exact decide_eq_false k7)
  obtain ⟨u6, s6, c6, f6⟩ := qstep_cmp (ret := ret) c5 j5.pc (by decide) i7468
  have g5 : ∀ j, u5.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by
    rw [j5.regs, f4.regs, j3.regs, f2.regs, j1.regs]
  have kc : cnt s = szz s := by
    rcases ok with h | h | h
    · exact absurd h k9
    · exact absurd h k7
    · exact h
  obtain ⟨u7, s7, c7, j7⟩ := qstep_bcond_taken (ret := ret) (d := 7496) c6 f6.pc (by decide) i7472 (by decide)
    (by rw [f6.pstate, qeq_iff, g5, g5, hb.x10, hb.x12, kc]; simp)
  obtain ⟨t, pt, ct, ac⟩ := fix_call_trace c7 hb j7.pc
    (by rw [j7.mem, f6.mem, j5.mem, f4.mem, j3.mem, f2.mem, j1.mem]) c7.sp
    (fun j => by rw [j7.regs, f6.regs, g5]) hp al fw okM h112 h32 h136
  simp only [fixGoEvents, if_neg k9, if_neg k7]
  exact ⟨t, ((((p4.trans (PcTrace.one s5 (hp _))).trans (PcTrace.one s6 (hp _))).trans (PcTrace.one s7 (hp _))).trans pt).mono
    (by omega), ct, ac⟩

theorem var_go_trace {u : State} (c : Ctx base sha (s0 s) F18 W u) (hb : SetB base s u)
    (hp : ∀ o, P (pev base o (S0 s))) (al : (S0 s).toNat % 16 = 0) (fw : FrameW s W)
    (h112 : P (aev base 7548 (S0 s) true (S0 s + 112#64))) (z : szz s = 0#64) :
    ∃ t, PcTrace base sha ret P 7 u t (varGoEvents base s) ∧ Ctx base sha (s0 s) F18 W t ∧ AtCall base s u t 7568 (memV base s) := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_cbz_taken (ret := ret) (d := 7544) c hb.pc (by decide) i7448 (by decide)
    (by rw [hb.x12]; exact z)
  obtain ⟨t, pt, ct, ac⟩ := var_call_trace c1 hb j1.pc j1.mem c1.sp j1.regs hp al fw h112
  exact ⟨t, (PcTrace.one s1 (hp _)).trans pt, ct, ac⟩

theorem fix_call {u v : State} (c : Ctx base sha (s0 s) F18 W v) (hb : SetB base s u)
    (pcv : v.pc = base + BitVec.ofNat 64 7496) (memv : v.mem = u.mem) (spv : v.sp = S0 s)
    (rv : ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (hp : ∀ o, P (pev base o (S0 s))) (al : (S0 s).toNat % 16 = 0) (fw : FrameW s W)
    (okM : RdOk (s0 s) W (nodeA s + 32#64))
    (h112 : P (aev base 7496 (S0 s) true (S0 s + 112#64))) (h32 : P (aev base 7500 (S0 s) false (nodeA s + 32#64)))
    (h136 : P (aev base 7508 (S0 s) true (S0 s + 136#64))) :
    ∃ t, Pc base sha ret P 8 v t ∧ Ctx base sha (s0 s) F18 W t ∧ AtCall base s u t 7528 (memP base s) := by
  obtain ⟨t, seg, ctx, args⟩ := fix_call_trace c hb pcv memv spv rv hp al fw okM h112 h32 h136
  exact ⟨t, seg.forget, ctx, args⟩

theorem var_call {u v : State} (c : Ctx base sha (s0 s) F18 W v) (hb : SetB base s u)
    (pcv : v.pc = base + BitVec.ofNat 64 7544) (memv : v.mem = u.mem) (spv : v.sp = S0 s)
    (rv : ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (hp : ∀ o, P (pev base o (S0 s))) (al : (S0 s).toNat % 16 = 0) (fw : FrameW s W)
    (h112 : P (aev base 7548 (S0 s) true (S0 s + 112#64))) :
    ∃ t, Pc base sha ret P 6 v t ∧ Ctx base sha (s0 s) F18 W t ∧ AtCall base s u t 7568 (memV base s) := by
  obtain ⟨t, seg, ctx, args⟩ := var_call_trace c hb pcv memv spv rv hp al fw h112
  exact ⟨t, seg.forget, ctx, args⟩

theorem fix_go {u : State} (c : Ctx base sha (s0 s) F18 W u) (hb : SetB base s u)
    (hp : ∀ o, P (pev base o (S0 s))) (al : (S0 s).toNat % 16 = 0) (fw : FrameW s W)
    (okM : RdOk (s0 s) W (nodeA s + 32#64))
    (h112 : P (aev base 7496 (S0 s) true (S0 s + 112#64))) (h32 : P (aev base 7500 (S0 s) false (nodeA s + 32#64)))
    (h136 : P (aev base 7508 (S0 s) true (S0 s + 136#64)))
    (nz : szz s ≠ 0#64) (ok : kindW s = 9#64 ∨ kindW s = 7#64 ∨ cnt s = szz s) :
    ∃ t, Pc base sha ret P 15 u t ∧ Ctx base sha (s0 s) F18 W t ∧ AtCall base s u t 7528 (memP base s) := by
  obtain ⟨t, seg, ctx, args⟩ := fix_go_trace c hb hp al fw okM h112 h32 h136 nz ok
  exact ⟨t, seg.forget, ctx, args⟩

theorem var_go {u : State} (c : Ctx base sha (s0 s) F18 W u) (hb : SetB base s u)
    (hp : ∀ o, P (pev base o (S0 s))) (al : (S0 s).toNat % 16 = 0) (fw : FrameW s W)
    (h112 : P (aev base 7548 (S0 s) true (S0 s + 112#64))) (z : szz s = 0#64) :
    ∃ t, Pc base sha ret P 7 u t ∧ Ctx base sha (s0 s) F18 W t ∧ AtCall base s u t 7568 (memV base s) := by
  obtain ⟨t, seg, ctx, args⟩ := var_go_trace c hb hp al fw h112 z
  exact ⟨t, seg.forget, ctx, args⟩

end Ssz.ARM64.ssz_deserialize_size
