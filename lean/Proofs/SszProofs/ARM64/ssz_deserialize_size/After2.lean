import SszProofs.ARM64.ssz_deserialize_size.After

/-!
`ssz_deserialize_size` after a BL of DE_TOP to label 89 (3928). Machine level.
`after_err`: the callee refused (X0 ≠ 0), the CBNZ goes to 3928. `fix_ok`: a fixed-size
root accepted: X26 := `mem_size`, then `trail`. `var_ok`: a variable-size root accepted:
X26 := `cursor.next − X25`; a byte or bit list sets X0 := 0, else `trail`.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags pc_next flags_z)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop} {P : Event → Prop}

/-- The state at label 89 (3928). -/
structure At89 (base : BitVec 64) (s v t : State) (x0v : BitVec 64) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 3928
  mem : t.mem = v.mem
  sp : t.sp = S0 s
  keep : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 26#5 → t.readReg64 (.gpr j) = v.readReg64 (.gpr j)
  x0 : t.readReg64 (.gpr 0#5) = x0v

/-- A refusal of the callee: the CBNZ after the BL at `o` goes to 3928. -/
theorem after_err {v : State} {o : Nat} {off : BitVec 64} (c : Ctx base sha (s0 s) F18 W v)
    (pcv : v.pc = base + BitVec.ofNat 64 o) (ho : QPlain o) (code : instrAt o = some (.cbz .W64 true (.gpr 0#5) off))
    (hd : BitVec.ofNat 64 o + off = BitVec.ofNat 64 3928) (spv : v.sp = S0 s)
    (hp : ∀ o, P (pev base o (S0 s))) (nz : v.readReg64 (.gpr 0#5) ≠ 0#64) :
    ∃ t, Pc base sha ret P 1 v t ∧ Ctx base sha (s0 s) F18 W t ∧ At89 base s v t (v.readReg64 (.gpr 0#5)) := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_cbnz_taken (ret := ret) c pcv ho code hd nz
  exact ⟨u1, Pc.one s1 (hp _), c1, ⟨j1.pc, j1.mem, c1.sp, fun j _ _ _ => j1.regs j, j1.regs 0#5⟩⟩

theorem fix_ok {v : State} (c : Ctx base sha (s0 s) F18 W v) (pcv : v.pc = base + BitVec.ofNat 64 3836)
    (spv : v.sp = S0 s) (x19 : v.readReg64 (.gpr 19#5) = cA s) (x20 : v.readReg64 (.gpr 20#5) = nodeA s)
    (al : (S0 s).toNat % 16 = 0) (okM : RdOk (s0 s) W (nodeA s + 32#64))
    (rdc : v.mem.canRead (S0 s + 0x80#64) 8 = true) (rde : v.mem.canRead (cA s + 0x18#64) 8 = true)
    (hp : ∀ o, P (pev base o (S0 s))) (h32 : P (aev base 3840 (S0 s) false (nodeA s + 32#64)))
    (h1 : P (aev base 3904 (S0 s) false (S0 s + 0x80#64))) (h2 : P (aev base 3908 (S0 s) false (cA s + 0x18#64)))
    (z : v.readReg64 (.gpr 0#5) = 0#64) :
    ∃ t, Pc base sha ret P 9 v t ∧ Ctx base sha (s0 s) F18 W t ∧
      At89 base s v t (if v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64) then
        (0x0000#16 : BitVec 16).zeroExtend 64 else (0x0006#16 : BitVec 16).zeroExtend 64) ∧
      t.readReg64 (.gpr 26#5) = msW s := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_cbnz_next (ret := ret) c pcv (by decide) i3836 z
  obtain ⟨u2, s2, c2, r2⟩ := qstep_ld (ret := ret) c1 j1.pc (by decide) i3840 (by decide) (by decide)
    (by rw [j1.regs, x20]) okM
  obtain ⟨u3, s3, c3, j3⟩ := qstep_b (ret := ret) (d := 3904) c2 r2.pc (by decide) i3844 (by decide)
  have g3 : ∀ j : BitVec 5, j ≠ 26#5 → u3.readReg64 (.gpr j) = v.readReg64 (.gpr j) := fun j h => by
    rw [j3.regs, r2.other j h, j1.regs]
  have m3 : u3.mem = v.mem := by rw [j3.mem, r2.mem, j1.mem]
  obtain ⟨t, pt, ct, tpc, tm, tsp, tk, tx⟩ := trail (ret := ret) c3 j3.pc c3.sp (by rw [g3 _ (by decide), x19]) al
    (by rw [m3]; exact rdc) (by rw [m3]; exact rde) hp h1 h2
  rw [m3] at tx
  refine ⟨t, (((Pc.one s1 (hp _)).trans (Pc.one s2 h32)).trans (Pc.one s3 (hp _))).trans pt, ct,
    ⟨tpc, by rw [tm, m3], tsp, fun j h1 h2 h3 => by rw [tk j h1 h2, g3 j h3], tx⟩, ?_⟩
  rw [tk 26#5 (by decide) (by decide), j3.regs, r2.val]

theorem four : ((0x004#12 : BitVec 12).zeroExtend 64) = 4#64 := rfl
theorem six : ((0x006#12 : BitVec 12).zeroExtend 64) = 6#64 := rfl

/-- The X26 value of a variable-size root. -/
abbrev nxW (v : State) (s : State) : BitVec 64 := v.mem.read64 (S0 s + 0x88#64) - z0

theorem var_ok {v : State} (c : Ctx base sha (s0 s) F18 W v) (pcv : v.pc = base + BitVec.ofNat 64 3876)
    (spv : v.sp = S0 s) (x19 : v.readReg64 (.gpr 19#5) = cA s) (x24 : v.readReg64 (.gpr 24#5) = kindW s)
    (x25 : v.readReg64 (.gpr 25#5) = z0)
    (al : (S0 s).toNat % 16 = 0)
    (rdn : v.mem.canRead (S0 s + 0x88#64) 8 = true)
    (rdc : v.mem.canRead (S0 s + 0x80#64) 8 = true) (rde : v.mem.canRead (cA s + 0x18#64) 8 = true)
    (hp : ∀ o, P (pev base o (S0 s))) (h0 : P (aev base 3880 (S0 s) false (S0 s + 0x88#64)))
    (h1 : P (aev base 3904 (S0 s) false (S0 s + 0x80#64))) (h2 : P (aev base 3908 (S0 s) false (cA s + 0x18#64)))
    (z : v.readReg64 (.gpr 0#5) = 0#64) :
    ∃ t, Pc base sha ret P 13 v t ∧ Ctx base sha (s0 s) F18 W t ∧
      At89 base s v t (if kindW s = 4#64 ∨ kindW s = 6#64 then (0x0000#16 : BitVec 16).zeroExtend 64
        else if v.mem.read64 (S0 s + 0x80#64) = v.mem.read64 (cA s + 0x18#64) then
        (0x0000#16 : BitVec 16).zeroExtend 64 else (0x0006#16 : BitVec 16).zeroExtend 64) ∧
      t.readReg64 (.gpr 26#5) = nxW v s := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_cbnz_next (ret := ret) c pcv (by decide) i3876 z
  obtain ⟨u2, s2, c2, r2⟩ := qstep_ldr_sp (ret := ret) c1 j1.pc (by decide) i3880 (by decide) (by decide)
    (by rw [c1.sp]; exact al) (by rw [c1.sp, j1.mem]; exact rdn)
  rw [c1.sp, j1.mem] at r2
  rw [c1.sp] at s2
  obtain ⟨u3, s3, c3, r3⟩ := qstep_subr (ret := ret) c2 r2.pc (by decide) i3884 (by decide) (by decide)
  have x26_3 : u3.readReg64 (.gpr 26#5) = nxW v s := by
    rw [r3.val, r2.val, r2.other 25#5 (by decide), j1.regs, x25]
  have g3 : ∀ j : BitVec 5, j ≠ 26#5 → u3.readReg64 (.gpr j) = v.readReg64 (.gpr j) := fun j h => by
    rw [r3.other j h, r2.other j h, j1.regs]
  have m3 : u3.mem = v.mem := by rw [r3.mem, r2.mem, j1.mem]
  obtain ⟨u4, s4, c4, f4⟩ := qstep_cmpi (ret := ret) c3 r3.pc (by decide) i3888
  have p4 : Pc base sha ret P 4 v u4 :=
    (((Pc.one s1 (hp _)).trans (Pc.one s2 h0)).trans (Pc.one s3 (hp _))).trans (Pc.one s4 (hp _))
  have x24_3 : u3.readReg64 (.gpr 24#5) = kindW s := by rw [g3 _ (by decide), x24]
  -- the byte or bit list: X0 := 0 at 3924
  have list_end : ∀ {w : State}, Ctx base sha (s0 s) F18 W w → w.pc = base + BitVec.ofNat 64 3924 →
      w.mem = v.mem → (∀ j, w.readReg64 (.gpr j) = u3.readReg64 (.gpr j)) →
      ∃ t, Pc base sha ret P 1 w t ∧ Ctx base sha (s0 s) F18 W t ∧
        At89 base s v t ((0x0000#16 : BitVec 16).zeroExtend 64) ∧ t.readReg64 (.gpr 26#5) = nxW v s := by
    intro w cw pw mw rw'
    obtain ⟨u6, s6, c6, r6⟩ := qstep_movz (ret := ret) cw pw (by decide) i3924 (by decide) (by decide)
    exact ⟨u6, Pc.one s6 (hp _), c6, ⟨r6.pc, by rw [r6.mem, mw], c6.sp,
      fun j h1 h2 h3 => by
        rw [r6.other j (by intro e; rw [e] at h1; simp at h1), rw', g3 j h3], r6.val⟩,
      by rw [r6.other 26#5 (by decide), rw', x26_3]⟩
  by_cases k4 : kindW s = 4#64
  · obtain ⟨u5, s5, c5, j5⟩ := qstep_bcond_taken (ret := ret) (d := 3924) c4 f4.pc (by decide) i3892 (by decide)
      (by rw [f4.pstate, qeq_iff, x24_3, four, k4]; rfl)
    obtain ⟨t, pt, ct, at89, t26⟩ := list_end c5 j5.pc (by rw [j5.mem, f4.mem, m3])
      (fun j => by rw [j5.regs, f4.regs])
    refine ⟨t, ((p4.trans (Pc.one s5 (hp _))).trans pt).mono (by omega), ct, ?_, t26⟩
    rw [if_pos (Or.inl k4)]; exact at89
  obtain ⟨u5, s5, c5, j5⟩ := qstep_bcond_next (ret := ret) c4 f4.pc (by decide) i3892
    (by rw [f4.pstate, qeq_iff, x24_3, four]; exact decide_eq_false k4)
  obtain ⟨u6, s6, c6, f6⟩ := qstep_cmpi (ret := ret) c5 j5.pc (by decide) i3896
  have x24_5 : u5.readReg64 (.gpr 24#5) = kindW s := by rw [j5.regs, f4.regs, x24_3]
  have p6 : Pc base sha ret P 6 v u6 := (p4.trans (Pc.one s5 (hp _))).trans (Pc.one s6 (hp _))
  by_cases k6 : kindW s = 6#64
  · obtain ⟨u7, s7, c7, j7⟩ := qstep_bcond_taken (ret := ret) (d := 3924) c6 f6.pc (by decide) i3900 (by decide)
      (by rw [f6.pstate, qeq_iff, x24_5, six, k6]; rfl)
    obtain ⟨t, pt, ct, at89, t26⟩ := list_end c7 j7.pc (by rw [j7.mem, f6.mem, j5.mem, f4.mem, m3])
      (fun j => by rw [j7.regs, f6.regs, j5.regs, f4.regs])
    refine ⟨t, ((p6.trans (Pc.one s7 (hp _))).trans pt).mono (by omega), ct, ?_, t26⟩
    rw [if_pos (Or.inr k6)]; exact at89
  obtain ⟨u7, s7, c7, j7⟩ := qstep_bcond_next (ret := ret) c6 f6.pc (by decide) i3900
    (by rw [f6.pstate, qeq_iff, x24_5, six]; exact decide_eq_false k6)
  have g7 : ∀ j, u7.readReg64 (.gpr j) = u3.readReg64 (.gpr j) := fun j => by
    rw [j7.regs, f6.regs, j5.regs, f4.regs]
  have m7 : u7.mem = v.mem := by rw [j7.mem, f6.mem, j5.mem, f4.mem, m3]
  obtain ⟨t, pt, ct, tpc, tm, tsp, tk, tx⟩ := trail (ret := ret) c7 j7.pc c7.sp
    (by rw [g7, g3 _ (by decide), x19]) al (by rw [m7]; exact rdc) (by rw [m7]; exact rde) hp h1 h2
  rw [m7] at tx
  refine ⟨t, ((p6.trans (Pc.one s7 (hp _))).trans pt).mono (by omega), ct,
    ⟨tpc, by rw [tm, m7], tsp, fun j h1 h2 h3 => by rw [tk j h1 h2, g7, g3 j h3], ?_⟩, ?_⟩
  · rw [tx]; exact (if_neg (fun h : kindW s = 4#64 ∨ kindW s = 6#64 => h.elim k4 k6)).symm
  · rw [tk 26#5 (by decide) (by decide), g7, x26_3]

end Ssz.ARM64.ssz_deserialize_size
