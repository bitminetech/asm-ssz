import SszProofs.ARM64.ssz_build_proof.Facts

/-!
`ssz_build_proof` from the end of ENTER (3404) to the index checks (3444 CBZ):
X21 := value, X22 := branch, X23 := scratch, X24 := the index word at `gindex`,
X20 = X25 := the root `TypeNode` (ROOT_NODE). Machine level, over the entry state `s`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev m0 (s : State) : Arm64.Memory := (s0 s).mem
/-- The index word. -/
abbrev gW (s : State) : BitVec 64 := (m0 s).read64 (rG s + 0#64)
/-- `nodes.offset` of the descriptor. -/
abbrev nOff (s : State) : BitVec 64 := (m0 s).read64 (rT s + 8#64)
/-- `root` of the descriptor. -/
abbrev rootI (s : State) : BitVec 64 := (m0 s).read64 (rT s + 40#64)
/-- The address of the root `TypeNode`. -/
abbrev nodeA (s : State) : BitVec 64 := (rT s + nOff s) + rootI s * (0x0048#16 : BitVec 16).zeroExtend 64

def headTr (base : BitVec 64) (s : State) : List Event :=
  [pev base 3404 (S0 s), pev base 3408 (S0 s), pev base 3412 (S0 s), aev base 3416 (S0 s) false (rG s + 0#64),
   aev base 3420 (S0 s) false (rT s + 8#64), pev base 3424 (S0 s), aev base 3428 (S0 s) false (rT s + 40#64),
   pev base 3432 (S0 s), pev base 3436 (S0 s), pev base 3440 (S0 s)]

/-- The state at the first index check (3444). -/
structure HeadOut (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 3444
  mem : u.mem = m0 s
  sp : u.sp = S0 s
  x0 : u.readReg64 (.gpr 0#5) = rT s
  x20 : u.readReg64 (.gpr 20#5) = nodeA s
  x21 : u.readReg64 (.gpr 21#5) = rV s
  x22 : u.readReg64 (.gpr 22#5) = rB s
  x23 : u.readReg64 (.gpr 23#5) = rS s
  x24 : u.readReg64 (.gpr 24#5) = gW s
  x25 : u.readReg64 (.gpr 25#5) = nodeA s
  pstate : u.pstate = (s0 s).pstate

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem head_steps (c : Ctx base sha (s0 s) F18 W (s0 s)) (pc : (s0 s).pc = base + BitVec.ofNat 64 3404)
    (okG : RdOk (s0 s) W (rG s + 0#64)) (ok8 : RdOk (s0 s) W (rT s + 8#64)) (ok40 : RdOk (s0 s) W (rT s + 40#64)) :
    ∃ u, Seg base sha ret (s0 s) u (headTr base s) ∧ Ctx base sha (s0 s) F18 W u ∧ HeadOut base s u := by
  have ne : ∀ j : BitVec 5, j ≠ 29#5 → (s0 s).readReg64 (.gpr j) = s.readReg64 (.gpr j) := s0_reg s
  obtain ⟨u1, s1, c1, r1⟩ := hstep_mov (ret := ret) c pc (by decide) i3404 (by decide) (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := hstep_mov (ret := ret) c1 r1.pc (by decide) i3408 (by decide) (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := hstep_mov (ret := ret) c2 r2.pc (by decide) i3412 (by decide) (by decide)
  have k3 : ∀ j : BitVec 5, j ≠ 21#5 → j ≠ 22#5 → j ≠ 23#5 → j ≠ 29#5 →
      u3.readReg64 (.gpr j) = s.readReg64 (.gpr j) := fun j h21 h22 h23 h29 => by
    rw [r3.other _ h23, r2.other _ h22, r1.other _ h21, ne _ h29]
  obtain ⟨u4, s4, c4, r4⟩ := hstep_ld (ret := ret) c3 r3.pc (by decide) i3416 (by decide) (by decide)
    (k3 2#5 (by decide) (by decide) (by decide) (by decide)) okG
  obtain ⟨u5, s5, c5, r5⟩ := hstep_ld (ret := ret) c4 r4.pc (by decide) i3420 (by decide) (by decide)
    (by rw [r4.other _ (by decide), k3 0#5 (by decide) (by decide) (by decide) (by decide)]) ok8
  obtain ⟨u6, s6, c6, r6⟩ := hstep_addr (ret := ret) c5 r5.pc (by decide) i3424 (by decide) (by decide)
  have x0_6 : u6.readReg64 (.gpr 0#5) = rT s := by
    rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide),
      k3 0#5 (by decide) (by decide) (by decide) (by decide)]
  obtain ⟨u7, s7, c7, r7⟩ := hstep_ld (ret := ret) c6 r6.pc (by decide) i3428 (by decide) (by decide) x0_6 ok40
  obtain ⟨u8, s8, c8, r8⟩ := hstep_movz (ret := ret) c7 r7.pc (by decide) i3432 (by decide) (by decide)
  obtain ⟨u9, s9, c9, r9⟩ := hstep_madd (ret := ret) c8 r8.pc (by decide) i3436 (by decide) (by decide)
  have a9 : u8.readReg64 (.gpr 9#5) = rT s + nOff s := by
    rw [r8.other 9#5 (by decide), r7.other 9#5 (by decide), r6.val, r5.other 0#5 (by decide), r5.val,
      r4.other 0#5 (by decide), k3 0#5 (by decide) (by decide) (by decide) (by decide)]
  have a10 : u8.readReg64 (.gpr 10#5) = rootI s := by
    rw [r8.other 10#5 (by decide), r7.val]
  have x20_9 : u9.readReg64 (.gpr 20#5) = nodeA s := by
    rw [r9.val, a9, a10, r8.val]
  obtain ⟨u10, s10, c10, r10⟩ := hstep_mov (ret := ret) c9 r9.pc (by decide) i3440 (by decide) (by decide)
  have g10 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 20#5 → j ≠ 25#5 →
      u10.readReg64 (.gpr j) = u4.readReg64 (.gpr j) := fun j h9 h10 h20 h25 => by
    rw [r10.other _ h25, r9.other _ h20, r8.other _ h20, r7.other _ h10, r6.other _ h9, r5.other _ h9]
  refine ⟨u10, ?_, c10, ⟨r10.pc, ?_, c10.sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      s10))))))))
    simp only [headTr, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [r10.mem, r9.mem, r8.mem, r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  · rw [g10 _ (by decide) (by decide) (by decide) (by decide), r4.other _ (by decide),
      k3 0#5 (by decide) (by decide) (by decide) (by decide)]
  · rw [r10.other _ (by decide), x20_9]
  · rw [g10 _ (by decide) (by decide) (by decide) (by decide), r4.other _ (by decide), r3.other _ (by decide),
      r2.other _ (by decide), r1.val, ne _ (by decide)]
  · rw [g10 _ (by decide) (by decide) (by decide) (by decide), r4.other _ (by decide), r3.other _ (by decide),
      r2.val, r1.other _ (by decide), ne _ (by decide)]
  · rw [g10 _ (by decide) (by decide) (by decide) (by decide), r4.other _ (by decide), r3.val, r2.other _ (by decide),
      r1.other _ (by decide), ne _ (by decide)]
  · rw [g10 _ (by decide) (by decide) (by decide) (by decide), r4.val]
  · rw [r10.val, x20_9]
  · rw [r10.pstate, r9.pstate, r8.pstate, r7.pstate, r6.pstate, r5.pstate, r4.pstate, r3.pstate, r2.pstate,
      r1.pstate]

end Ssz.ARM64.ssz_build_proof
