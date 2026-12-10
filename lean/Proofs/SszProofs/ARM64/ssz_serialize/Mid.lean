import SszProofs.ARM64.ssz_serialize.Entry

/-!
`ssz_serialize` between its two calls of `ssz_encode_value`, machine level. `mid_cmp`
(6336 to 6348): X24 := the measured length `n` (the cursor), X9 := `serialized.size`,
X10 := `n + 24`, flags of `X9 − X10`. `mid_set` (6356 to 6396, the B.CC at 6352 not taken):
`serialized.offset := 24`, `serialized.count := n`, `ctx.write := 1`,
`cursor := serialized + 24`, and the arguments of the second BL (6400).
-/

namespace Ssz.ARM64.ssz_serialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2
open Ssz.ARM64.ssz_serialize_size hiding argList machine stepBound equal_of_enc equal_at run_all ok_path sIn sAdm size_fit
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The memory at the second BL. -/
def memW (s : State) (M : Arm64.Memory) (n : Nat) : Arm64.Memory :=
  (((M.write64 (rX s + 8#64) ((0x0018#16 : BitVec 16).zeroExtend 64)).write64 (rX s + 16#64) (BitVec.ofNat 64 n)).write64
    (cA s + 16#64) ((0x0001#16 : BitVec 16).zeroExtend 64)).write64 (S0 s + 0x80#64)
    (rX s + (0x018#12 : BitVec 12).zeroExtend 64)

def cmpTr (base : BitVec 64) (s : State) : List Event :=
  [aev base 6336 (S0 s) false (S0 s + 0x80#64), aev base 6340 (S0 s) false (rX s + 0#64), pev base 6344 (S0 s),
   pev base 6348 (S0 s)]

def setTr2 (base : BitVec 64) (s : State) : List Event :=
  [pev base 6356 (S0 s), aev base 6360 (S0 s) true (rX s + 8#64), aev base 6364 (S0 s) true (rX s + 16#64),
   pev base 6368 (S0 s), aev base 6372 (S0 s) true (cA s + 16#64), pev base 6376 (S0 s),
   aev base 6380 (S0 s) true (S0 s + 0x80#64), pev base 6384 (S0 s), pev base 6388 (S0 s), pev base 6392 (S0 s),
   pev base 6396 (S0 s)]

/-- The registers the code after the first call relies on. -/
structure Keep2 (s u : State) : Prop where
  x19 : u.readReg64 (.gpr 19#5) = cA s
  x20 : u.readReg64 (.gpr 20#5) = nodeA s
  x22 : u.readReg64 (.gpr 22#5) = rX s
  sp : u.sp = S0 s

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem mid_cmp {f : State} (c : Ctx base sha (s0 s) F18 W f) (pc : f.pc = base + BitVec.ofNat 64 6336)
    (k : Keep2 s f) (al : (S0 s).toNat % 16 = 0)
    (r1 : f.mem.canRead (S0 s + 0x80#64) 8 = true) (r2 : f.mem.canRead (rX s + 0#64) 8 = true) :
    ∃ u, Seg base sha ret f u (cmpTr base s) ∧ Ctx base sha (s0 s) F18 W u ∧
      u.pc = base + BitVec.ofNat 64 6352 ∧ u.mem = f.mem ∧ Keep2 s u ∧
      u.readReg64 (.gpr 24#5) = f.mem.read64 (S0 s + 0x80#64) ∧
      u.pstate = subFlags (f.mem.read64 (rX s + 0#64))
        (f.mem.read64 (S0 s + 0x80#64) + (0x018#12 : BitVec 12).zeroExtend 64) := by
  obtain ⟨u1, s1, c1, q1⟩ := zstep_ldr_sp (ret := ret) c pc (by decide) i6336 (by decide) (by decide)
    (by rw [k.sp]; exact al) (by rw [k.sp]; exact r1)
  rw [k.sp] at s1 q1
  have x22 : u1.readReg64 (.gpr 22#5) = rX s := by rw [q1.other _ (by decide), k.x22]
  obtain ⟨u2, s2, c2, q2⟩ := zstep_ldr (ret := ret) c1 q1.pc (by decide) i6340 (by decide) (by decide)
    (by rw [x22, q1.mem]; exact r2)
  rw [x22, q1.mem] at q2
  rw [x22] at s2
  obtain ⟨u3, s3, c3, q3⟩ := zstep_addi (ret := ret) c2 q2.pc (by decide) i6344 (by decide) (by decide)
  obtain ⟨u4, s4, c4, q4⟩ := zstep_cmp (ret := ret) c3 q3.pc (by decide) i6348
  have g : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 24#5 → u4.readReg64 (.gpr j) = f.readReg64 (.gpr j) := by
    intro j h9 h10 h24
    rw [q4.regs, q3.other _ h10, q2.other _ h9, q1.other _ h24]
  refine ⟨u4, ?_, c4, q4.pc, by rw [q4.mem, q3.mem, q2.mem, q1.mem], ⟨?_, ?_, ?_, by rw [c4.sp]⟩, ?_, ?_⟩
  · have h := s1.trans (s2.trans (s3.trans s4))
    simpa only [cmpTr, List.cons_append, List.nil_append] using h
  · rw [g _ (by decide) (by decide) (by decide), k.x19]
  · rw [g _ (by decide) (by decide) (by decide), k.x20]
  · rw [g _ (by decide) (by decide) (by decide), k.x22]
  · rw [q4.regs, q3.other _ (by decide), q2.other _ (by decide), q1.val]
  · rw [q4.pstate, q3.val, q3.other _ (by decide), q2.val, q2.other _ (by decide), q1.val]

/-- The state at the second BL. -/
structure SetOut2 (base : BitVec 64) (s u : State) (M : Arm64.Memory) (n : Nat) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 6400
  mem : u.mem = memW s M n
  sp : u.sp = S0 s
  x0 : u.readReg64 (.gpr 0#5) = cA s
  x1 : u.readReg64 (.gpr 1#5) = nodeA s
  x2 : u.readReg64 (.gpr 2#5) = S0 s + (0x060#12 : BitVec 12).zeroExtend 64
  x3 : u.readReg64 (.gpr 3#5) = S0 s + (0x080#12 : BitVec 12).zeroExtend 64

theorem cw8 {F : Nat → Bool} {v : State} (cv : Ctx base sha (s0 s) F W v) {a : BitVec 64}
    (h : ∀ k, k < 8 → (s0 s).mem.canWrite (a + BitVec.ofNat 64 k) 1 = true) : v.mem.canWrite a 8 = true := by
  have := canWrite_range v.mem a 8 0 8 (le_refl _) (fun k hk => by rw [(cv.keep _).2]; exact h k hk)
  simpa using this

theorem mid_set {u : State} {n : Nat} (c : Ctx base sha (s0 s) F18 W u) (pc : u.pc = base + BitVec.ofNat 64 6356)
    (k : Keep2 s u) (x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 n) (al : (S0 s).toNat % 16 = 0)
    (w1 : ∀ k, k < 8 → (s0 s).mem.canWrite (rX s + 8#64 + BitVec.ofNat 64 k) 1 = true)
    (w2 : ∀ k, k < 8 → (s0 s).mem.canWrite (rX s + 16#64 + BitVec.ofNat 64 k) 1 = true)
    (w3 : ∀ k, k < 8 → (s0 s).mem.canWrite (cA s + 16#64 + BitVec.ofNat 64 k) 1 = true)
    (w4 : ∀ k, k < 8 → (s0 s).mem.canWrite (S0 s + 0x80#64 + BitVec.ofNat 64 k) 1 = true)
    (h1 : ∀ p, Within (rX s + 8#64) 8 p → W p) (h2 : ∀ p, Within (rX s + 16#64) 8 p → W p)
    (h3 : ∀ p, Within (cA s + 16#64) 8 p → W p) (h4 : ∀ p, Within (S0 s + 0x80#64) 8 p → W p) :
    ∃ t, Seg base sha ret u t (setTr2 base s) ∧ Ctx base sha (s0 s) F18 W t ∧ SetOut2 base s t u.mem n := by
  obtain ⟨u1, s1, c1, q1⟩ := zstep_movz (ret := ret) c pc (by decide) i6356 (by decide) (by decide)
  have x22_1 : u1.readReg64 (.gpr 22#5) = rX s := by rw [q1.other _ (by decide), k.x22]
  obtain ⟨u2, s2, c2, pc2, m2, g2, _⟩ := zstep_str (ret := ret) c1 q1.pc (by decide) i6360
    (by rw [x22_1]; exact cw8 c1 w1) (fun p hp => by rw [x22_1] at hp; exact h1 p hp)
  rw [x22_1] at s2 m2
  rw [q1.val] at m2
  have x22_2 : u2.readReg64 (.gpr 22#5) = rX s := by rw [g2, x22_1]
  obtain ⟨u3, s3, c3, pc3, m3, g3, _⟩ := zstep_str (ret := ret) c2 pc2 (by decide) i6364
    (by rw [x22_2]; exact cw8 c2 w2) (fun p hp => by rw [x22_2] at hp; exact h2 p hp)
  rw [x22_2] at s3 m3
  have x24_2 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 n := by rw [g2, q1.other _ (by decide), x24]
  rw [show u2.readReg64 (Reg.gpr 24#5) = BitVec.ofNat 64 n from x24_2] at m3
  obtain ⟨u4, s4, c4, q4⟩ := zstep_movz (ret := ret) c3 pc3 (by decide) i6368 (by decide) (by decide)
  have x19_4 : u4.readReg64 (.gpr 19#5) = cA s := by
    rw [q4.other _ (by decide), g3, g2, q1.other _ (by decide), k.x19]
  obtain ⟨u5, s5, c5, pc5, m5, g5, _⟩ := zstep_str (ret := ret) c4 q4.pc (by decide) i6372
    (by rw [x19_4]; exact cw8 c4 w3) (fun p hp => by rw [x19_4] at hp; exact h3 p hp)
  rw [x19_4] at s5 m5
  rw [q4.val] at m5
  have x22_5 : u5.readReg64 (.gpr 22#5) = rX s := by rw [g5, q4.other _ (by decide), g3, x22_2]
  obtain ⟨u6, s6, c6, q6⟩ := zstep_addi (ret := ret) c5 pc5 (by decide) i6376 (by decide) (by decide)
  rw [x22_5] at q6
  have sp6 : u6.sp = S0 s := c6.sp
  obtain ⟨u7, s7, c7, pc7, m7, g7, _⟩ := zstep_str_sp (ret := ret) c6 q6.pc (by decide) i6380
    (by rw [sp6]; exact al) (by rw [sp6]; exact cw8 c6 w4) (fun p hp => by rw [sp6] at hp; exact h4 p hp)
  rw [sp6] at s7 m7
  rw [q6.val] at m7
  obtain ⟨u8, s8, c8, q8⟩ := zstep_mov (ret := ret) c7 pc7 (by decide) i6384 (by decide) (by decide)
  obtain ⟨u9, s9, c9, q9⟩ := zstep_mov (ret := ret) c8 q8.pc (by decide) i6388 (by decide) (by decide)
  obtain ⟨u10, s10, c10, q10⟩ := zstep_addi (ret := ret) c9 q9.pc (by decide) i6392 (by decide) (by decide)
  obtain ⟨u11, s11, c11, q11⟩ := zstep_addi (ret := ret) c10 q10.pc (by decide) i6396 (by decide) (by decide)
  have g7' : ∀ j : BitVec 5, j ≠ 10#5 → u7.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h10
    rw [g7, q6.other _ h10, g5, q4.other _ h10, g3, g2, q1.other _ h10]
  refine ⟨u11, ?_, c11, ⟨q11.pc, ?_, c11.sp, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      (s10.trans s11)))))))))
    simpa only [setTr2, List.cons_append, List.nil_append] using h
  · rw [q11.mem, q10.mem, q9.mem, q8.mem, m7, q6.mem, m5, q4.mem, m3, m2, q1.mem]; rfl
  · rw [q11.other _ (by decide), q10.other _ (by decide), q9.other _ (by decide), q8.val, g7' _ (by decide), k.x19]
  · rw [q11.other _ (by decide), q10.other _ (by decide), q9.val, q8.other _ (by decide), g7' _ (by decide), k.x20]
  · rw [q11.other _ (by decide), q10.val, readReg64_sp, c9.sp]
  · rw [q11.val, readReg64_sp, c10.sp]

end Ssz.ARM64.ssz_serialize
