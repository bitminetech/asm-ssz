import SszProofs.ARM64.ssz_level_root.Code
import SszProofs.ARM64.MerkleRecStep2
import SszProofs.ARM64.MerkleRecCall

/-!
`ssz_level_root` (text 1216) from its entry up to the depth test (1292): ENTER 48 (a 144-byte
frame), X19 to X22 := ctx, level, work, out, the range's `lo` 0 at SP + 96, the depth in X9, the
arguments of the callee call, and the flags of `cmp depth, 64`. Then the two ways to the call
(bounded: store the depth, BL `ssz_subtree_root` at 1300; spine: store 0, BL
`ssz_progressive_root` at 1312).

`s` is the entry state; the stretch after ENTER runs under `Ctx` from the state
after ENTER (`s0`) with X18 held, and writes inside `W` (`Wr`): the caller's
writable bytes `Wc`, the stack below the frame, and the frame's locals.
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut pc_next subFlags flags_z)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev s0 (s : State) : State := enterState s 144
abbrev S0 (s : State) : BitVec 64 := (s0 s).sp

/-- Only X18 is held fixed by `Ctx`; LEAVE restores X19 to X30 from the frame. -/
def F18 (n : Nat) : Bool := n == 18

/-- The bytes the run may change, besides the frame record: the caller's writable bytes,
the stack below the frame (`B` bytes granted below the entry SP), and the locals. -/
def Wr (s : State) (Wc : BitVec 64 → Prop) (B : Nat) (p : BitVec 64) : Prop :=
  Wc p ∨ (s.sp.toNat - B ≤ p.toNat ∧ p.toNat < (S0 s).toNat) ∨ Within (S0 s + 96#64) 48 p

/-- The entry registers. -/
abbrev rC (s : State) : BitVec 64 := s.readReg64 (.gpr 0#5)
abbrev rL (s : State) : BitVec 64 := s.readReg64 (.gpr 1#5)
abbrev rK (s : State) : BitVec 64 := s.readReg64 (.gpr 2#5)
abbrev rO (s : State) : BitVec 64 := s.readReg64 (.gpr 3#5)

/-- `level.depth`, read after ENTER. -/
abbrev dep (s : State) : BitVec 64 := (s0 s).mem.read64 (rL s + 40#64)

/-- The memory after the store of `lo`. -/
abbrev memP (s : State) : Arm64.Memory := ((s0 s).mem.write64 (S0 s + 96#64) 0#64)

/-- The memory at a BL: `lo` 0 at SP + 96, `v` at SP + 104. -/
abbrev memBl (s : State) (v : BitVec 64) : Arm64.Memory := ((memP s).write64 (S0 s + 104#64) v)

/-- The events from ENTER's end to the branch on the depth (1292). -/
def preTr (base : BitVec 64) (s : State) : List Event :=
  [pev base 1244 (S0 s), pev base 1248 (S0 s), pev base 1252 (S0 s), pev base 1256 (S0 s),
   aev base 1260 (S0 s) true (S0 s + 96#64), aev base 1264 (S0 s) false (rL s + 40#64),
   pev base 1268 (S0 s), pev base 1272 (S0 s), pev base 1276 (S0 s), pev base 1280 (S0 s), pev base 1284 (S0 s),
   pev base 1288 (S0 s)]

/-- The state at the branch on the depth. -/
structure PreOut (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 1292
  mem : u.mem = memP s
  sp : u.sp = S0 s
  x0 : u.readReg64 (.gpr 0#5) = rC s
  x1 : u.readReg64 (.gpr 1#5) = rL s
  x2 : u.readReg64 (.gpr 2#5) = S0 s + 96#64
  x3 : u.readReg64 (.gpr 3#5) = rK s
  x4 : u.readReg64 (.gpr 4#5) = rO s
  x9 : u.readReg64 (.gpr 9#5) = dep s
  x19 : u.readReg64 (.gpr 19#5) = rC s
  x20 : u.readReg64 (.gpr 20#5) = rL s
  x21 : u.readReg64 (.gpr 21#5) = rK s
  x22 : u.readReg64 (.gpr 22#5) = rO s
  pstate : u.pstate = subFlags (dep s) 64#64

/-- The state at a BL to a callee: the range `(0, v)` at SP + 96. -/
structure BlOut (base : BitVec 64) (o : Nat) (s u : State) (v : BitVec 64) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 o
  mem : u.mem = memBl s v
  sp : u.sp = S0 s
  x0 : u.readReg64 (.gpr 0#5) = rC s
  x1 : u.readReg64 (.gpr 1#5) = rL s
  x2 : u.readReg64 (.gpr 2#5) = S0 s + 96#64
  x3 : u.readReg64 (.gpr 3#5) = rK s
  x4 : u.readReg64 (.gpr 4#5) = rO s
  x19 : u.readReg64 (.gpr 19#5) = rC s
  x20 : u.readReg64 (.gpr 20#5) = rL s
  x21 : u.readReg64 (.gpr 21#5) = rK s
  x22 : u.readReg64 (.gpr 22#5) = rO s

theorem s0_reg (s : State) (j : BitVec 5) (h : j ≠ 29#5) : (s0 s).readReg64 (.gpr j) = s.readReg64 (.gpr j) :=
  (enter_regs s 144).2.2.2.2.1 j h

theorem within96 {S p : BitVec 64} (h : Within (S + 96#64) 8 p) : Within (S + 96#64) 48 p := by
  unfold Within at *; omega

theorem within104 {S p : BitVec 64} (h : Within (S + 104#64) 8 p) : Within (S + 96#64) 48 p := by
  unfold Within at *
  have e : p - (S + 96#64) = (p - (S + 104#64)) + 8#64 := by bv_omega
  rw [e, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

theorem within112 {S p : BitVec 64} (h : Within (S + 112#64) 32 p) : Within (S + 96#64) 48 p := by
  unfold Within at *
  have e : p - (S + 96#64) = (p - (S + 112#64)) + 16#64 := by bv_omega
  rw [e, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

theorem eq_iff (a b : BitVec 64) : ConditionHolds .EQ (subFlags a b) = decide (a = b) := by
  simp only [ConditionHolds, flags_z]

variable {base sha ret : BitVec 64} {s : State} {Wc : BitVec 64 → Prop} {B : Nat}

theorem pre (c : Ctx base sha (s0 s) F18 (Wr s Wc B) (s0 s)) (pc : (s0 s).pc = base + BitVec.ofNat 64 1244)
    (al : (S0 s).toNat % 16 = 0)
    (w96 : ∀ i, i < 16 → (s0 s).mem.canWrite (S0 s + 96#64 + BitVec.ofNat 64 i) 1 = true)
    (okD : RdOk (s0 s) (Wr s Wc B) (rL s + 40#64)) :
    ∃ u, Seg base sha ret (s0 s) u (preTr base s) ∧ Ctx base sha (s0 s) F18 (Wr s Wc B) u ∧ PreOut base s u := by
  have ne : ∀ j : BitVec 5, j ≠ 29#5 → (s0 s).readReg64 (.gpr j) = s.readReg64 (.gpr j) := s0_reg s
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret) c pc (by decide) i1244 (by decide) (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_mov (ret := ret) c1 r1.pc (by decide) i1248 (by decide) (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := step_mov (ret := ret) c2 r2.pc (by decide) i1252 (by decide) (by decide)
  obtain ⟨u4, s4, c4, r4⟩ := step_mov (ret := ret) c3 r3.pc (by decide) i1256 (by decide) (by decide)
  have sp4 : u4.sp = S0 s := c4.sp
  have w0 : u4.mem.canWrite (u4.sp + 96#64) 8 = true := by
    rw [sp4]
    have h := canWrite_range u4.mem (S0 s + 96#64) 16 0 8 (by omega) (fun k hk => by
      rw [r4.mem, r3.mem, r2.mem, r1.mem]; exact w96 k hk)
    simpa using h
  obtain ⟨u5, s5, c5, pc5, m5, g5, sp5⟩ := step_str_sp (ret := ret) c4 r4.pc (by decide) i1260 (by rw [sp4]; exact al)
    w0 (fun p hp => Or.inr (Or.inr (by
      rw [sp4] at hp
      exact within96 hp)))
  have x20_5 : u5.readReg64 (.gpr 20#5) = rL s := by
    rw [g5, r4.other _ (by decide), r3.other _ (by decide), r2.val, r1.other _ (by decide), ne _ (by decide)]
  obtain ⟨u6, s6, c6, r6⟩ := step_ld (ret := ret) c5 pc5 (by decide) i1264 (by decide) (by decide) x20_5 okD
  obtain ⟨u7, s7, c7, r7⟩ := step_mov (ret := ret) c6 r6.pc (by decide) i1268 (by decide) (by decide)
  obtain ⟨u8, s8, c8, r8⟩ := step_mov (ret := ret) c7 r7.pc (by decide) i1272 (by decide) (by decide)
  obtain ⟨u9, s9, c9, r9⟩ := step_addi (ret := ret) c8 r8.pc (by decide) i1276 (by decide) (by decide)
  obtain ⟨u10, s10, c10, r10⟩ := step_mov (ret := ret) c9 r9.pc (by decide) i1280 (by decide) (by decide)
  obtain ⟨u11, s11, c11, r11⟩ := step_mov (ret := ret) c10 r10.pc (by decide) i1284 (by decide) (by decide)
  obtain ⟨u12, s12, c12, f12⟩ := step_cmpi (ret := ret) c11 r11.pc (by decide) i1288
  have sp6 : u6.sp = S0 s := c6.sp
  -- register values at u6
  have g6' : ∀ j : BitVec 5, j ≠ 9#5 → u6.readReg64 (.gpr j) = u4.readReg64 (.gpr j) := fun j hj => by
    rw [r6.other _ hj, g5]
  have x19 : u6.readReg64 (.gpr 19#5) = rC s := by
    rw [g6' _ (by decide), r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide), r1.val,
      ne _ (by decide)]
  have x20 : u6.readReg64 (.gpr 20#5) = rL s := by
    rw [g6' _ (by decide), r4.other _ (by decide), r3.other _ (by decide), r2.val, r1.other _ (by decide),
      ne _ (by decide)]
  have x21 : u6.readReg64 (.gpr 21#5) = rK s := by
    rw [g6' _ (by decide), r4.other _ (by decide), r3.val, r2.other _ (by decide), r1.other _ (by decide),
      ne _ (by decide)]
  have x22 : u6.readReg64 (.gpr 22#5) = rO s := by
    rw [g6' _ (by decide), r4.val, r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide),
      ne _ (by decide)]
  have x9_11 : u11.readReg64 (.gpr 9#5) = dep s := by
    rw [r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide), r8.other _ (by decide),
      r7.other _ (by decide), r6.val]
  have hs : ∀ j : BitVec 5, u12.readReg64 (.gpr j) = u11.readReg64 (.gpr j) := f12.regs
  refine ⟨u12, ?_, c12, ⟨f12.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      (s10.trans (s11.trans s12))))))))))
    simp only [preTr, List.cons_append, List.nil_append] at h ⊢
    try rw [sp4] at h
    try rw [sp6] at h
    exact h
  · rw [f12.mem, r11.mem, r10.mem, r9.mem, r8.mem, r7.mem, r6.mem, m5, sp4, r4.mem, r3.mem, r2.mem, r1.mem]
    rfl
  · rw [c12.sp]
  · rw [hs, r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide), r8.other _ (by decide),
      r7.val, x19]
  · rw [hs, r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide), r8.val,
      r7.other _ (by decide), x20]
  · rw [hs, r11.other _ (by decide), r10.other _ (by decide), r9.val, readReg64_sp, c8.sp]; rfl
  · rw [hs, r11.other _ (by decide), r10.val, r9.other _ (by decide), r8.other _ (by decide),
      r7.other _ (by decide), x21]
  · rw [hs, r11.val, r10.other _ (by decide), r9.other _ (by decide), r8.other _ (by decide),
      r7.other _ (by decide), x22]
  · rw [hs, x9_11]
  · rw [hs, r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide), r8.other _ (by decide),
      r7.other _ (by decide), x19]
  · rw [hs, r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide), r8.other _ (by decide),
      r7.other _ (by decide), x20]
  · rw [hs, r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide), r8.other _ (by decide),
      r7.other _ (by decide), x21]
  · rw [hs, r11.other _ (by decide), r10.other _ (by decide), r9.other _ (by decide), r8.other _ (by decide),
      r7.other _ (by decide), x22]
  · rw [f12.pstate, x9_11]
    rfl

/-- The depth is not 64: store it and reach the BL to `ssz_subtree_root` (1300). -/
theorem pre_bounded {u : State} (c : Ctx base sha (s0 s) F18 (Wr s Wc B) u) (po : PreOut base s u)
    (hne : dep s ≠ 64#64) (al : (S0 s).toNat % 16 = 0)
    (w96 : ∀ i, i < 16 → (s0 s).mem.canWrite (S0 s + 96#64 + BitVec.ofNat 64 i) 1 = true) :
    ∃ t, Seg base sha ret u t [pev base 1292 (S0 s), aev base 1296 (S0 s) true (S0 s + 104#64)] ∧
      Ctx base sha (s0 s) F18 (Wr s Wc B) t ∧ BlOut base 1300 s t (dep s) := by
  obtain ⟨u1, s1, c1, j1⟩ := step_bcond_next (ret := ret) c po.pc (by decide) i1292
    (by rw [po.pstate, eq_iff]; simpa using hne)
  have sp1 : u1.sp = S0 s := c1.sp
  have w8 : u1.mem.canWrite (u1.sp + 104#64) 8 = true := by
    rw [sp1]
    have h := canWrite_range u1.mem (S0 s + 96#64) 16 8 8 (by omega) (fun k hk => by
      rw [j1.mem, po.mem, canWrite_write64]; exact w96 k hk)
    rwa [BitVec.add_assoc] at h
  obtain ⟨u2, s2, c2, pc2, m2, g2, sp2⟩ := step_str_sp (ret := ret) c1 j1.pc (by decide) i1296
    (by rw [sp1]; exact al) w8 (fun p hp => Or.inr (Or.inr (by rw [sp1] at hp; exact within104 hp)))
  have g1 : ∀ j : BitVec 5, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [g2, j1.regs]
  refine ⟨u2, ?_, c2, ⟨pc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans s2
    simp only [List.cons_append, List.nil_append] at h ⊢
    try rw [sp1] at h
    exact h
  · rw [m2, j1.mem, po.mem, sp1, j1.regs, po.x9]
  · rw [sp2, sp1]
  · rw [g1, po.x0]
  · rw [g1, po.x1]
  · rw [g1, po.x2]
  · rw [g1, po.x3]
  · rw [g1, po.x4]
  · rw [g1, po.x19]
  · rw [g1, po.x20]
  · rw [g1, po.x21]
  · rw [g1, po.x22]

/-- The depth is 64: store 0 and reach the BL to `ssz_progressive_root` (1312). -/
theorem pre_spine {u : State} (c : Ctx base sha (s0 s) F18 (Wr s Wc B) u) (po : PreOut base s u)
    (heq : dep s = 64#64) (al : (S0 s).toNat % 16 = 0)
    (w96 : ∀ i, i < 16 → (s0 s).mem.canWrite (S0 s + 96#64 + BitVec.ofNat 64 i) 1 = true) :
    ∃ t, Seg base sha ret u t [pev base 1292 (S0 s), aev base 1308 (S0 s) true (S0 s + 104#64)] ∧
      Ctx base sha (s0 s) F18 (Wr s Wc B) t ∧ BlOut base 1312 s t 0#64 := by
  obtain ⟨u1, s1, c1, j1⟩ := step_bcond_taken (ret := ret) (d := 1308) c po.pc (by decide) i1292 (by decide)
    (by rw [po.pstate, eq_iff]; simp [heq])
  have sp1 : u1.sp = S0 s := c1.sp
  have w8 : u1.mem.canWrite (u1.sp + 104#64) 8 = true := by
    rw [sp1]
    have h := canWrite_range u1.mem (S0 s + 96#64) 16 8 8 (by omega) (fun k hk => by
      rw [j1.mem, po.mem, canWrite_write64]; exact w96 k hk)
    rwa [BitVec.add_assoc] at h
  obtain ⟨u2, s2, c2, pc2, m2, g2, sp2⟩ := step_str_sp (ret := ret) c1 j1.pc (by decide) i1308
    (by rw [sp1]; exact al) w8 (fun p hp => Or.inr (Or.inr (by rw [sp1] at hp; exact within104 hp)))
  have g1 : ∀ j : BitVec 5, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [g2, j1.regs]
  refine ⟨u2, ?_, c2, ⟨pc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans s2
    simp only [List.cons_append, List.nil_append] at h ⊢
    try rw [sp1] at h
    exact h
  · rw [m2, j1.mem, po.mem, sp1]; rfl
  · rw [sp2, sp1]
  · rw [g1, po.x0]
  · rw [g1, po.x1]
  · rw [g1, po.x2]
  · rw [g1, po.x3]
  · rw [g1, po.x4]
  · rw [g1, po.x19]
  · rw [g1, po.x20]
  · rw [g1, po.x21]
  · rw [g1, po.x22]

end Ssz.ARM64.ssz_level_root
