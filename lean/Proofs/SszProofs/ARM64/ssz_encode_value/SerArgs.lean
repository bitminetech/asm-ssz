import SszProofs.ARM64.ssz_encode_value.Bits

/-!
The argument words of `SER_CHILD` in `ssz_encode_value` (eight words before each
of the four BLs: 504, 620, 740, 836): the child slot at SP + 96 (`p`, `b`, `form`),
then X0 = X19 (ctx), X1 = the child node, X2 = SP + 96, X3 = X21 (cursor).

`SerCode o p b n form`: the eight words at `o` with the registers of `p`, `b`
and the node, and the form immediate. `ser_args`: from the first word to the BL.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (keep_write64 exec_str_off pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The eight argument words of one `SER_CHILD` at `o`. -/
structure SerCode (o : Nat) (p b n : BitVec 5) (form : BitVec 16) : Prop where
  room : 3632 ≤ o ∧ o + 32 < 4608
  al : o % 4 = 0
  w0 : instrAt o = some (.str .X64 (.gpr p) (.Offset .sp 0x60#64))
  w1 : instrAt (o + 4) = some (.str .X64 (.gpr b) (.Offset .sp 0x68#64))
  w2 : instrAt (o + 8) = some (.moveWide .W64 .MOVZ (.gpr 17#5) form 0)
  w3 : instrAt (o + 12) = some (.str .X64 (.gpr 17#5) (.Offset .sp 0x70#64))
  w4 : instrAt (o + 16) = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0)
  w5 : instrAt (o + 20) = some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr n) .LSL 0)
  w6 : instrAt (o + 24) = some (.addSubImm .W64 .ADD (.gpr 2#5) .sp 0x060#12 false)
  w7 : instrAt (o + 28) = some (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 21#5) .LSL 0)

theorem serCode504 : SerCode 4144 10#5 22#5 12#5 0#16 := ⟨by decide, by decide, i4144, i4148, i4152, i4156, i4160, i4164, i4168, i4172⟩
theorem serCode620 : SerCode 4272 10#5 22#5 12#5 0#16 := ⟨by decide, by decide, i4272, i4276, i4280, i4284, i4288, i4292, i4296, i4300⟩
theorem serCode740 : SerCode 4396 27#5 27#5 25#5 0#16 := ⟨by decide, by decide, i4396, i4400, i4404, i4408, i4412, i4416, i4420, i4424⟩
theorem serCode836 : SerCode 4504 27#5 27#5 25#5 1#16 := ⟨by decide, by decide, i4504, i4508, i4512, i4516, i4520, i4524, i4528, i4532⟩

/-- The events of the eight argument words at `o` from SP `S`. -/
def serTr (base : BitVec 64) (o : Nat) (S : BitVec 64) : List Event :=
  [aev base o S true (S + 0x60#64), aev base (o + 4) S true (S + 0x68#64), pev base (o + 8) S,
    aev base (o + 12) S true (S + 0x70#64), pev base (o + 16) S, pev base (o + 20) S, pev base (o + 24) S,
    pev base (o + 28) S]

/-- The child slot bytes: writable at the start of the stretch and in `W`. -/
def SlotW (s : State) (W : BitVec 64 → Prop) : Prop :=
  s.sp.toNat % 16 = 0 ∧ ∀ k, k < 24 → s.mem.canWrite (s.sp + 0x60#64 + BitVec.ofNat 64 k) 1 = true ∧
    W (s.sp + 0x60#64 + BitVec.ofNat 64 k)

/-- The state at the BL of one `SER_CHILD`. -/
structure AtSer (base : BitVec 64) (o : Nat) (S : BitVec 64) (t u : State) (P B N form : BitVec 64) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 (o + 32)
  mem : u.mem = ((t.mem.write64 (S + 0x60#64) P).write64 (S + 0x68#64) B).write64 (S + 0x70#64) form
  x0 : u.readReg64 (.gpr 0#5) = t.readReg64 (.gpr 19#5)
  x1 : u.readReg64 (.gpr 1#5) = N
  x2 : u.readReg64 (.gpr 2#5) = S + 0x60#64
  x3 : u.readReg64 (.gpr 3#5) = t.readReg64 (.gpr 21#5)
  other : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 17#5 →
    u.readReg64 (.gpr j) = t.readReg64 (.gpr j)

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- `str rt, [sp, #off]` with SP 16-byte aligned (as `ssz_child_level.step_str_sp`, at an encode word). -/
theorem step_str_sp {t : State} {o : Nat} {rt : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .X64 rt (.Offset .sp off)))
    (aligned : t.sp.toNat % 16 = 0)
    (writable : t.mem.canWrite (t.sp + off) 8 = true)
    (region : ∀ p, Within (t.sp + off) 8 p → W p) :
    ∃ u, Seg base sha ret t u [aev base o s.sp true (t.sp + off)] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = t.mem.write64 (t.sp + off) (t.readReg64 rt) ∧
      (∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.pstate = t.pstate := by
  have spr : t.readReg64 .sp = t.sp := rfl
  have al : checkRegSPAligned t .sp = true := spAligned_of_toNat t aligned
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_str_off _ _ _ _ _ al (by rw [spr]; exact writable), spr] at h
  have ev : mkEvent sha (.str .X64 rt (.Offset .sp off)) t = aev base o s.sp true (t.sp + off) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, aev, pc, c.sp, spr]
  rw [ev] at h
  refine ⟨_, h, ?_, by rw [advance_pc, setMem_pc, pc, pc_next], by rw [advance_mem, setMem_mem],
    fun j => by rw [advance_read, setMem_read], rfl⟩
  refine ⟨?_, c.running, by rw [advance_sp, setMem_sp]; exact c.sp,
    fun j hj => by rw [advance_read, setMem_read]; exact c.regs j hj, ?_, ?_⟩
  · rw [advance_mem, setMem_mem]; exact linked_write64 c.linked _ _ writable
  · rw [advance_mem, setMem_mem]; exact c.keep.trans (keep_write64 _ _ _)
  · intro p hp
    rw [advance_mem, setMem_mem, read8_write64_out _ _ _ _ (fun hw => hp (region p hw))]
    exact c.same p hp

theorem slot_store {t : State} (c : Ctx base sha s F W t) (sw : SlotW s W) (d : Nat) (hd : d + 8 ≤ 24) :
    t.sp.toNat % 16 = 0 ∧ t.mem.canWrite (t.sp + BitVec.ofNat 64 (96 + d)) 8 = true ∧
      ∀ p, Within (t.sp + BitVec.ofNat 64 (96 + d)) 8 p → W p := by
  have e : ∀ k, t.sp + BitVec.ofNat 64 (96 + d) + BitVec.ofNat 64 k = s.sp + 0x60#64 + BitVec.ofNat 64 (d + k) := by
    intro k
    rw [c.sp, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]
  refine ⟨by rw [c.sp]; exact sw.1, caller_write_of_bytes _ _ _ fun k hk => ?_, fun p hp => ?_⟩
  · rw [e, (c.keep _).2]; exact (sw.2 _ (by omega)).1
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ p = t.sp + BitVec.ofNat 64 (96 + d) + BitVec.ofNat 64 k := by
      refine ⟨(p - (t.sp + BitVec.ofNat 64 (96 + d))).toNat, hp, ?_⟩
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [e]; exact (sw.2 _ (by omega)).2

/-- The eight argument words of one `SER_CHILD`. -/
theorem ser_args {o : Nat} {pr br nr : BitVec 5} {form : BitVec 16} (sc : SerCode o pr br nr form) {t : State}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (sw : SlotW s W)
    (f0 : F 0 = false) (f1 : F 1 = false) (f2 : F 2 = false) (f3 : F 3 = false) (f17 : F 17 = false)
    (hn : nr ≠ 0#5) (hn17 : nr ≠ 17#5) (hb17 : br ≠ 17#5) :
    ∃ u, Seg base sha ret t u (serTr base o s.sp) ∧ Ctx base sha s F W u ∧
      AtSer base o s.sp t u (t.readReg64 (.gpr pr)) (t.readReg64 (.gpr br)) (t.readReg64 (.gpr nr))
        (form.zeroExtend 64) := by
  have pl : ∀ d, d ≤ 28 → d % 4 = 0 → Plain (o + d) := fun d h1 h2 => ⟨by have := sc.room; omega, by have := sc.room; omega, by
    have := sc.al; omega⟩
  obtain ⟨a0, w0, r0⟩ := slot_store c sw 0 (by omega)
  obtain ⟨u1, s1, c1, pc1, m1, g1, _⟩ := step_str_sp (ret := ret) c pc (by simpa using pl 0 (by omega) rfl) sc.w0 a0
    (by simpa using w0) (by simpa using r0)
  obtain ⟨a1, w1, r1⟩ := slot_store c1 sw 8 (by omega)
  obtain ⟨u2, s2, c2, pc2, m2, g2, _⟩ := step_str_sp (ret := ret) c1 pc1 (pl 4 (by omega) rfl) sc.w1 a1
    (by simpa using w1) (by simpa using r1)
  obtain ⟨u3, s3, c3, r3⟩ := step_movz (ret := ret) c2 pc2 (pl 8 (by omega) rfl) sc.w2 f17 (by decide)
  obtain ⟨a3, w3, q3⟩ := slot_store c3 sw 16 (by omega)
  obtain ⟨u4, s4, c4, pc4, m4, g4, _⟩ := step_str_sp (ret := ret) c3 r3.pc (pl 12 (by omega) rfl) sc.w3 a3
    (by simpa using w3) (by simpa using q3)
  obtain ⟨u5, s5, c5, r5⟩ := step_mov (ret := ret) c4 pc4 (pl 16 (by omega) rfl) sc.w4 f0 (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_mov (ret := ret) c5 r5.pc (pl 20 (by omega) rfl) sc.w5 f1 (by decide)
  obtain ⟨u7, s7, c7, r7⟩ := step_addi (ret := ret) c6 r6.pc (pl 24 (by omega) rfl) sc.w6 f2 (by decide)
  obtain ⟨u8, s8, c8, r8⟩ := step_mov (ret := ret) c7 r7.pc (pl 28 (by omega) rfl) sc.w7 f3 (by decide)
  have sp1 : t.sp = s.sp := c.sp
  have sp1' : u1.sp = s.sp := c1.sp
  have sp3 : u3.sp = s.sp := c3.sp
  have sp6 : u6.sp = s.sp := c6.sp
  have g4' : ∀ j : BitVec 5, j ≠ 17#5 → u4.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j h => by
    rw [g4, r3.other _ h, g2, g1]
  refine ⟨u8, ?_, c8, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))
    simp only [sp1, sp1', sp3, List.cons_append, List.nil_append] at h
    simpa only [serTr, BitVec.add_zero, show BitVec.ofNat 64 (96 + 0) = 0x60#64 from rfl] using h
  · rw [r8.pc]
  · rw [r8.mem, r7.mem, r6.mem, r5.mem, m4, r3.val, r3.mem, m2, m1, sp3, sp1', sp1, g1]
  · rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.val, g4' _ (by decide)]
  · rw [r8.other _ (by decide), r7.other _ (by decide), r6.val, r5.other _ hn, g4' _ hn17]
  · rw [r8.other _ (by decide), r7.val]
    show u6.sp + _ = _
    rw [sp6]; rfl
  · rw [r8.val, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), g4' _ (by decide)]
  · intro j a0 a1 a2 a3 a17
    rw [r8.other _ a3, r7.other _ a2, r6.other _ a1, r5.other _ a0, g4' _ a17]

/-- The events of 28 to 60 (the prologue and the save of `cursor.out`) from SP `S` with X1 = `N`,
X2 = `L` and X3 = `C`. -/
def proTr (base S N L C : BitVec 64) : List Event :=
  [pev base 3660 S, pev base 3664 S, pev base 3668 S, aev base 3672 S false (C + 0#64),
    aev base 3676 S true (S + 0x88#64), aev base 3680 S false (L + 0#64), aev base 3684 S false (L + 8#64),
    aev base 3688 S false (L + 16#64), aev base 3692 S false (N + 0#64)]

/-- The registers after the prologue. -/
structure ProOut (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 3696
  x19 : u.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 0#5)
  x20 : u.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 1#5)
  x21 : u.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 3#5)
  x22 : u.readReg64 (.gpr 22#5) = s.mem.read64 (s.readReg64 (.gpr 2#5) + 0#64)
  x23 : u.readReg64 (.gpr 23#5) = s.mem.read64 (s.readReg64 (.gpr 2#5) + 8#64)
  x9 : u.readReg64 (.gpr 9#5) = s.mem.read64 (s.readReg64 (.gpr 2#5) + 16#64)
  x24 : u.readReg64 (.gpr 24#5) = s.mem.read64 (s.readReg64 (.gpr 1#5) + 0#64)
  other : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 19#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 22#5 → j ≠ 23#5 → j ≠ 24#5 →
    u.readReg64 (.gpr j) = s.readReg64 (.gpr j)
  mem : u.mem = s.mem.write64 (s.sp + 0x88#64) (s.mem.read64 (s.readReg64 (.gpr 3#5) + 0#64))
  pstate : u.pstate = s.pstate

theorem pro (c : Ctx base sha s F W s) (pc : s.pc = base + BitVec.ofNat 64 3660)
    (f9 : F 9 = false) (f19 : F 19 = false) (f20 : F 20 = false) (f21 : F 21 = false) (f22 : F 22 = false)
    (f23 : F 23 = false) (f24 : F 24 = false)
    (al : s.sp.toNat % 16 = 0)
    (rdC : s.mem.canRead (s.readReg64 (.gpr 3#5) + 0#64) 8 = true)
    (wrS : s.mem.canWrite (s.sp + 0x88#64) 8 = true) (inW : ∀ p, Within (s.sp + 0x88#64) 8 p → W p)
    (okP : RdOk s W (s.readReg64 (.gpr 2#5) + 0#64)) (okB : RdOk s W (s.readReg64 (.gpr 2#5) + 8#64))
    (okF : RdOk s W (s.readReg64 (.gpr 2#5) + 16#64)) (okK : RdOk s W (s.readReg64 (.gpr 1#5) + 0#64)) :
    ∃ u, Seg base sha ret s u (proTr base s.sp (s.readReg64 (.gpr 1#5)) (s.readReg64 (.gpr 2#5))
        (s.readReg64 (.gpr 3#5))) ∧
      Ctx base sha s F W u ∧ ProOut (base := base) s u := by
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret) c pc (by decide) i3660 f19 (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_mov (ret := ret) c1 r1.pc (by decide) i3664 f20 (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := step_mov (ret := ret) c2 r2.pc (by decide) i3668 f21 (by decide)
  have x3_3 : u3.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) := by
    rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide)]
  have m3 : u3.mem = s.mem := by rw [r3.mem, r2.mem, r1.mem]
  obtain ⟨v3, s3', c3', r3'⟩ := step_ldr (ret := ret) c3 r3.pc (by decide) i3672 f9 (by decide)
    (by rw [x3_3, m3]; exact rdC)
  have m3' : v3.mem = s.mem := by rw [r3'.mem, m3]
  have sp3 : v3.sp = s.sp := c3'.sp
  obtain ⟨u4, s4, c4, p4, m4, g4, pst4⟩ := step_str_sp (ret := ret) c3' r3'.pc (by decide) i3676
    (by rw [sp3]; exact al) (by rw [sp3, m3']; exact wrS) (by rw [sp3]; exact inW)
  rw [sp3] at s4
  rw [x3_3] at s3'
  have hv : ∀ j : BitVec 5, j ≠ 9#5 → u4.readReg64 (.gpr j) = u3.readReg64 (.gpr j) := fun j h => by
    rw [g4, r3'.other _ h]
  have x2_3 : u3.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by
    rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide)]
  have x2_4 : u4.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by rw [hv _ (by decide), x2_3]
  have mem4 : u4.mem = s.mem.write64 (s.sp + 0x88#64) (s.mem.read64 (s.readReg64 (.gpr 3#5) + 0#64)) := by
    rw [m4, m3', sp3, r3'.val, x3_3, m3]
  obtain ⟨u5, s5, c5, r5⟩ := step_ld (ret := ret) c4 p4 (by decide) i3680 f22 (by decide) x2_4 okP
  obtain ⟨u6, s6, c6, r6⟩ := step_ld (ret := ret) c5 r5.pc (by decide) i3684 f23 (by decide)
    (by rw [r5.other _ (by decide), x2_4]) okB
  obtain ⟨u7, s7, c7, r7⟩ := step_ld (ret := ret) c6 r6.pc (by decide) i3688 f9 (by decide)
    (by rw [r6.other _ (by decide), r5.other _ (by decide), x2_4]) okF
  have x20_7 : u7.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 1#5) := by
    rw [r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), hv _ (by decide),
      r3.other _ (by decide), r2.val]
    rw [r1.other _ (by decide)]
  obtain ⟨u8, s8, c8, r8⟩ := step_ld (ret := ret) c7 r7.pc (by decide) i3692 f24 (by decide) x20_7 okK
  refine ⟨u8, s1.trans (s2.trans (s3.trans (s3'.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))), c8,
    ⟨r8.pc, ?_, ?_, ?_, ?_, ?_, ?_, r8.val, ?_, ?_, ?_⟩⟩
  · rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide),
      hv _ (by decide), r3.other _ (by decide), r2.other _ (by decide), r1.val]
  · rw [r8.other _ (by decide)]; exact x20_7
  · rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide),
      hv _ (by decide), r3.val, r2.other _ (by decide), r1.other _ (by decide)]
  · rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide)]; exact r5.val
  · rw [r8.other _ (by decide), r7.other _ (by decide)]; exact r6.val
  · rw [r8.other _ (by decide)]; exact r7.val
  · intro j h9 h19 h20 h21 h22 h23 h24
    rw [r8.other _ h24, r7.other _ h9, r6.other _ h23, r5.other _ h22, hv _ h9, r3.other _ h21, r2.other _ h20,
      r1.other _ h19]
  · rw [r8.mem, r7.mem, r6.mem, r5.mem, mem4]
  · rw [r8.pstate, r7.pstate, r6.pstate, r5.pstate, pst4, r3'.pstate, r3.pstate, r2.pstate, r1.pstate]


end Ssz.ARM64.ssz_encode_value
