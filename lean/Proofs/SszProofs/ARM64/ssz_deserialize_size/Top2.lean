import SszProofs.ARM64.ssz_deserialize_size.Top

/-!
`ssz_deserialize_size`: the two ways from the CBZ (3752) to a BL of `ssz_decode_value`.
`fix_go`: a fixed-size root that passes the size check (3756..3832); `var_go`: a
variable-size root (3848..3872). Machine level.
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

/-- 3800..3828: the slot form 0, `cursor.next`, the arguments. -/
theorem fix_call {u v : State} (c : Ctx base sha (s0 s) F18 W v) (hb : SetB base s u)
    (pcv : v.pc = base + BitVec.ofNat 64 3800) (memv : v.mem = u.mem) (spv : v.sp = S0 s)
    (rv : ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (hp : ∀ o, P (pev base o (S0 s))) (al : (S0 s).toNat % 16 = 0) (fw : FrameW s W)
    (okM : RdOk (s0 s) W (nodeA s + 32#64))
    (h112 : P (aev base 3800 (S0 s) true (S0 s + 112#64))) (h32 : P (aev base 3804 (S0 s) false (nodeA s + 32#64)))
    (h136 : P (aev base 3812 (S0 s) true (S0 s + 136#64))) :
    ∃ t, Pc base sha ret P 8 v t ∧ Ctx base sha (s0 s) F18 W t ∧ AtCall base s u t 3832 (memP base s) := by
  obtain ⟨w112, W112⟩ := frameW_word c fw 112 (by omega) (by omega)
  obtain ⟨u1, s1, c1, pc1, m1, g1, sp1⟩ := qstep_str_sp (ret := ret) c pcv (by decide) i3800
    (by rw [spv]; exact al) (by rw [spv]; exact w112) (fun p hp => by rw [spv] at hp; exact W112 p hp)
  rw [spv] at s1
  rw [spv, xzr_zero] at m1
  have x20_1 : u1.readReg64 (.gpr 20#5) = nodeA s := by rw [g1, rv, hb.x20]
  obtain ⟨u2, s2, c2, r2⟩ := qstep_ld (ret := ret) c1 pc1 (by decide) i3804 (by decide) (by decide) x20_1 okM
  obtain ⟨u3, s3, c3, r3⟩ := qstep_addr (ret := ret) c2 r2.pc (by decide) i3808 (by decide) (by decide)
  have x13_3 : u3.readReg64 (.gpr 13#5) = z0 + msW s := by
    rw [r3.val, r2.other 25#5 (by decide), g1, rv, hb.x25, r2.val]
  have sp3 : u3.sp = S0 s := c3.sp
  obtain ⟨w136, W136⟩ := frameW_word c3 fw 136 (by omega) (by omega)
  obtain ⟨u4, s4, c4, pc4, m4, g4, sp4⟩ := qstep_str_sp (ret := ret) c3 r3.pc (by decide) i3812
    (by rw [sp3]; exact al) (by rw [sp3]; exact w136) (fun p hp => by rw [sp3] at hp; exact W136 p hp)
  rw [sp3] at s4
  rw [sp3, x13_3] at m4
  obtain ⟨u5, s5, c5, r5⟩ := qstep_mov (ret := ret) c4 pc4 (by decide) i3816 (by decide) (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := qstep_mov (ret := ret) c5 r5.pc (by decide) i3820 (by decide) (by decide)
  obtain ⟨u7, s7, c7, r7⟩ := qstep_addi (ret := ret) c6 r6.pc (by decide) i3824 (by decide) (by decide)
  obtain ⟨u8, s8, c8, r8⟩ := qstep_addi (ret := ret) c7 r7.pc (by decide) i3828 (by decide) (by decide)
  have k4 : ∀ j : BitVec 5, j ≠ 13#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h => by
    rw [g4, r3.other j h, r2.other j h, g1, rv]
  have k8 : ∀ j : BitVec 5, j.toNat ≠ 0 → j.toNat ≠ 1 → j.toNat ≠ 2 → j.toNat ≠ 3 →
      u8.readReg64 (.gpr j) = u4.readReg64 (.gpr j) := by
    intro j h0 h1 h2 h3
    rw [r8.other j (fun h => h3 (by rw [h]; rfl)), r7.other j (fun h => h2 (by rw [h]; rfl)),
      r6.other j (fun h => h1 (by rw [h]; rfl)), r5.other j (fun h => h0 (by rw [h]; rfl))]
  refine ⟨u8, ?_, c8, ⟨r8.pc, ?_, c8.sp, ?_, ?_, ?_, ?_, fun j h1 h2 => ?_⟩⟩
  · exact (((((((Pc.one s1 h112).trans (Pc.one s2 h32)).trans (Pc.one s3 (hp _))).trans (Pc.one s4 h136)).trans
      (Pc.one s5 (hp _))).trans (Pc.one s6 (hp _))).trans (Pc.one s7 (hp _))).trans (Pc.one s8 (hp _))
  · rw [r8.mem, r7.mem, r6.mem, r5.mem, m4, r3.mem, r2.mem, m1, memv, hb.mem, memB_eq]
    rfl
  · rw [r8.other 0#5 (by decide), r7.other 0#5 (by decide), r6.other 0#5 (by decide), r5.val,
      k4 _ (by decide), hb.x19]
  · rw [r8.other 1#5 (by decide), r7.other 1#5 (by decide), r6.val, r5.other 20#5 (by decide),
      k4 _ (by decide), hb.x20]
  · rw [r8.other 2#5 (by decide), r7.val, readReg64_sp, c6.sp]
  · rw [r8.val, readReg64_sp, c7.sp]
  · rw [k8 j (by omega) (by omega) (by omega) (by omega), k4 j (by intro h; rw [h] at h1; simp at h1)]

/-- 3848..3868: the slot form 2, the arguments. -/
theorem var_call {u v : State} (c : Ctx base sha (s0 s) F18 W v) (hb : SetB base s u)
    (pcv : v.pc = base + BitVec.ofNat 64 3848) (memv : v.mem = u.mem) (spv : v.sp = S0 s)
    (rv : ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (hp : ∀ o, P (pev base o (S0 s))) (al : (S0 s).toNat % 16 = 0) (fw : FrameW s W)
    (h112 : P (aev base 3852 (S0 s) true (S0 s + 112#64))) :
    ∃ t, Pc base sha ret P 6 v t ∧ Ctx base sha (s0 s) F18 W t ∧ AtCall base s u t 3872 (memV base s) := by
  obtain ⟨u1, s1, c1, r1⟩ := qstep_movz (ret := ret) c pcv (by decide) i3848 (by decide) (by decide)
  have sp1 : u1.sp = S0 s := c1.sp
  obtain ⟨w112, W112⟩ := frameW_word c1 fw 112 (by omega) (by omega)
  obtain ⟨u2, s2, c2, pc2, m2, g2, sp2⟩ := qstep_str_sp (ret := ret) c1 r1.pc (by decide) i3852
    (by rw [sp1]; exact al) (by rw [sp1]; exact w112) (fun p hp => by rw [sp1] at hp; exact W112 p hp)
  rw [sp1] at s2
  rw [sp1, r1.val] at m2
  obtain ⟨u3, s3, c3, r3⟩ := qstep_mov (ret := ret) c2 pc2 (by decide) i3856 (by decide) (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := qstep_mov (ret := ret) c3 r3.pc (by decide) i3860 (by decide) (by decide)
  obtain ⟨u5, s5, c5, r5⟩ := qstep_addi (ret := ret) c4 r4.pc (by decide) i3864 (by decide) (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := qstep_addi (ret := ret) c5 r5.pc (by decide) i3868 (by decide) (by decide)
  have k2 : ∀ j : BitVec 5, j ≠ 13#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h => by
    rw [g2, r1.other j h, rv]
  have k6 : ∀ j : BitVec 5, j.toNat ≠ 0 → j.toNat ≠ 1 → j.toNat ≠ 2 → j.toNat ≠ 3 →
      u6.readReg64 (.gpr j) = u2.readReg64 (.gpr j) := by
    intro j h0 h1 h2 h3
    rw [r6.other j (fun h => h3 (by rw [h]; rfl)), r5.other j (fun h => h2 (by rw [h]; rfl)),
      r4.other j (fun h => h1 (by rw [h]; rfl)), r3.other j (fun h => h0 (by rw [h]; rfl))]
  refine ⟨u6, ?_, c6, ⟨r6.pc, ?_, c6.sp, ?_, ?_, ?_, ?_, fun j h1 h2 => ?_⟩⟩
  · exact (((((Pc.one s1 (hp _)).trans (Pc.one s2 h112)).trans (Pc.one s3 (hp _))).trans (Pc.one s4 (hp _))).trans
      (Pc.one s5 (hp _))).trans (Pc.one s6 (hp _))
  · rw [r6.mem, r5.mem, r4.mem, r3.mem, m2, r1.mem, memv, hb.mem, memB_eq]
    rfl
  · rw [r6.other 0#5 (by decide), r5.other 0#5 (by decide), r4.other 0#5 (by decide), r3.val,
      k2 _ (by decide), hb.x19]
  · rw [r6.other 1#5 (by decide), r5.other 1#5 (by decide), r4.val, r3.other 20#5 (by decide),
      k2 _ (by decide), hb.x20]
  · rw [r6.other 2#5 (by decide), r5.val, readReg64_sp, c4.sp]
  · rw [r6.val, readReg64_sp, c5.sp]
  · rw [k6 j (by omega) (by omega) (by omega) (by omega), k2 j (by intro h; rw [h] at h1; simp at h1)]

/-- A fixed-size root that passes the size check: from the CBZ to the BL at 3832. -/
theorem fix_go {u : State} (c : Ctx base sha (s0 s) F18 W u) (hb : SetB base s u)
    (hp : ∀ o, P (pev base o (S0 s))) (al : (S0 s).toNat % 16 = 0) (fw : FrameW s W)
    (okM : RdOk (s0 s) W (nodeA s + 32#64))
    (h112 : P (aev base 3800 (S0 s) true (S0 s + 112#64))) (h32 : P (aev base 3804 (S0 s) false (nodeA s + 32#64)))
    (h136 : P (aev base 3812 (S0 s) true (S0 s + 136#64)))
    (nz : szz s ≠ 0#64) (ok : kindW s = 9#64 ∨ kindW s = 7#64 ∨ cnt s = szz s) :
    ∃ t, Pc base sha ret P 15 u t ∧ Ctx base sha (s0 s) F18 W t ∧ AtCall base s u t 3832 (memP base s) := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_cbz_next (ret := ret) c hb.pc (by decide) i3752 (by rw [hb.x12]; exact nz)
  have x24_1 : u1.readReg64 (.gpr 24#5) = kindW s := by rw [j1.regs, hb.x24]
  obtain ⟨u2, s2, c2, f2⟩ := qstep_cmpi (ret := ret) c1 j1.pc (by decide) i3756
  by_cases k9 : kindW s = 9#64
  · obtain ⟨u3, s3, c3, j3⟩ := qstep_bcond_taken (ret := ret) (d := 3800) c2 f2.pc (by decide) i3760 (by decide)
      (by rw [f2.pstate, qeq_iff, x24_1, nine, k9]; rfl)
    obtain ⟨t, pt, ct, ac⟩ := fix_call c3 hb j3.pc (by rw [j3.mem, f2.mem, j1.mem]) c3.sp
      (fun j => by rw [j3.regs, f2.regs, j1.regs]) hp al fw okM h112 h32 h136
    exact ⟨t, ((((Pc.one s1 (hp _)).trans (Pc.one s2 (hp _))).trans (Pc.one s3 (hp _))).trans pt).mono (by omega),
      ct, ac⟩
  obtain ⟨u3, s3, c3, j3⟩ := qstep_bcond_next (ret := ret) c2 f2.pc (by decide) i3760
    (by rw [f2.pstate, qeq_iff, x24_1, nine]; exact decide_eq_false k9)
  obtain ⟨u4, s4, c4, f4⟩ := qstep_cmpi (ret := ret) c3 j3.pc (by decide) i3764
  have x24_3 : u3.readReg64 (.gpr 24#5) = kindW s := by rw [j3.regs, f2.regs, x24_1]
  have p4 : Pc base sha ret P 4 u u4 :=
    (((Pc.one s1 (hp _)).trans (Pc.one s2 (hp _))).trans (Pc.one s3 (hp _))).trans (Pc.one s4 (hp _))
  by_cases k7 : kindW s = 7#64
  · obtain ⟨u5, s5, c5, j5⟩ := qstep_bcond_taken (ret := ret) (d := 3800) c4 f4.pc (by decide) i3768 (by decide)
      (by rw [f4.pstate, qeq_iff, x24_3, seven, k7]; rfl)
    obtain ⟨t, pt, ct, ac⟩ := fix_call c5 hb j5.pc (by rw [j5.mem, f4.mem, j3.mem, f2.mem, j1.mem]) c5.sp
      (fun j => by rw [j5.regs, f4.regs, j3.regs, f2.regs, j1.regs]) hp al fw okM h112 h32 h136
    exact ⟨t, ((p4.trans (Pc.one s5 (hp _))).trans pt).mono (by omega), ct, ac⟩
  obtain ⟨u5, s5, c5, j5⟩ := qstep_bcond_next (ret := ret) c4 f4.pc (by decide) i3768
    (by rw [f4.pstate, qeq_iff, x24_3, seven]; exact decide_eq_false k7)
  obtain ⟨u6, s6, c6, f6⟩ := qstep_cmp (ret := ret) c5 j5.pc (by decide) i3772
  have g5 : ∀ j, u5.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by
    rw [j5.regs, f4.regs, j3.regs, f2.regs, j1.regs]
  have kc : cnt s = szz s := by
    rcases ok with h | h | h
    · exact absurd h k9
    · exact absurd h k7
    · exact h
  obtain ⟨u7, s7, c7, j7⟩ := qstep_bcond_taken (ret := ret) (d := 3800) c6 f6.pc (by decide) i3776 (by decide)
    (by rw [f6.pstate, qeq_iff, g5, g5, hb.x10, hb.x12, kc]; simp)
  obtain ⟨t, pt, ct, ac⟩ := fix_call c7 hb j7.pc
    (by rw [j7.mem, f6.mem, j5.mem, f4.mem, j3.mem, f2.mem, j1.mem]) c7.sp
    (fun j => by rw [j7.regs, f6.regs, g5]) hp al fw okM h112 h32 h136
  exact ⟨t, ((((p4.trans (Pc.one s5 (hp _))).trans (Pc.one s6 (hp _))).trans (Pc.one s7 (hp _))).trans pt).mono
    (by omega), ct, ac⟩

/-- A variable-size root: from the CBZ to the BL at 3872. -/
theorem var_go {u : State} (c : Ctx base sha (s0 s) F18 W u) (hb : SetB base s u)
    (hp : ∀ o, P (pev base o (S0 s))) (al : (S0 s).toNat % 16 = 0) (fw : FrameW s W)
    (h112 : P (aev base 3852 (S0 s) true (S0 s + 112#64))) (z : szz s = 0#64) :
    ∃ t, Pc base sha ret P 7 u t ∧ Ctx base sha (s0 s) F18 W t ∧ AtCall base s u t 3872 (memV base s) := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_cbz_taken (ret := ret) (d := 3848) c hb.pc (by decide) i3752 (by decide)
    (by rw [hb.x12]; exact z)
  obtain ⟨t, pt, ct, ac⟩ := var_call c1 hb j1.pc j1.mem c1.sp j1.regs hp al fw h112
  exact ⟨t, (Pc.one s1 (hp _)).trans pt, ct, ac⟩

end Ssz.ARM64.ssz_deserialize_size
