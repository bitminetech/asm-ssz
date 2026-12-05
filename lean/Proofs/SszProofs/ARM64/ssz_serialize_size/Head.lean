import SszProofs.ARM64.ssz_serialize_size.Shared

/-!
`ssz_serialize_size` and `ssz_serialize` from the end of ENTER (`o0 + 28`) to the size
check (`o0 + 68` CMP): X21 := value, X22 := `size` or `serialized`, X23 := scratch, X20 := the root `TypeNode`
(ROOT_NODE), X9 := `scratch.size`, X10 := the node's `scratch` field, flags of
`X9 − X10`. Machine level, over the entry state `s`.
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut subFlags pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The bytes the run may change, besides the frame record: the caller's writable bytes
`Wc`, the stack below the frame (`B` bytes granted), the slot and the cursor. -/
def Wr (s : State) (Wc : BitVec 64 → Prop) (B : Nat) (p : BitVec 64) : Prop :=
  Wc p ∨ (s.sp.toNat - B ≤ p.toNat ∧ p.toNat < (S0 s).toNat) ∨ Within (S0 s + 96#64) 48 p

/-- `ZPlain` at an offset of the shared words, from `Off o0`. -/
macro "zp" : tactic => `(tactic| (unfold ZPlain; omega))

abbrev m0 (s : State) : Arm64.Memory := (s0 s).mem
/-- `nodes.offset` of the descriptor. -/
abbrev nOff (s : State) : BitVec 64 := (m0 s).read64 (rT s + 8#64)
/-- `root` of the descriptor. -/
abbrev rootI (s : State) : BitVec 64 := (m0 s).read64 (rT s + 40#64)
/-- The address of the root `TypeNode`. -/
abbrev nodeA (s : State) : BitVec 64 := (rT s + nOff s) + rootI s * (0x0048#16 : BitVec 16).zeroExtend 64
/-- `scratch.size`. -/
abbrev szW (s : State) : BitVec 64 := (m0 s).read64 (rS s + 0#64)
/-- The root node's `scratch` field. -/
abbrev needW (s : State) : BitVec 64 := (m0 s).read64 (nodeA s + 64#64)

def headTr (o0 : Nat) (base : BitVec 64) (s : State) : List Event :=
  [pev base (o0 + 28) (S0 s), pev base (o0 + 32) (S0 s), pev base (o0 + 36) (S0 s),
   aev base (o0 + 40) (S0 s) false (rT s + 8#64), pev base (o0 + 44) (S0 s),
   aev base (o0 + 48) (S0 s) false (rT s + 40#64), pev base (o0 + 52) (S0 s), pev base (o0 + 56) (S0 s),
   aev base (o0 + 60) (S0 s) false (rS s + 0#64), aev base (o0 + 64) (S0 s) false (nodeA s + 64#64),
   pev base (o0 + 68) (S0 s)]

/-- The state after the CMP. -/
structure HeadOut (o0 : Nat) (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 (o0 + 72)
  mem : u.mem = m0 s
  sp : u.sp = S0 s
  x0 : u.readReg64 (.gpr 0#5) = rT s
  x20 : u.readReg64 (.gpr 20#5) = nodeA s
  x21 : u.readReg64 (.gpr 21#5) = rV s
  x22 : u.readReg64 (.gpr 22#5) = rX s
  x23 : u.readReg64 (.gpr 23#5) = rS s
  flags : u.pstate = subFlags (szW s) (needW s)

variable {o0 : Nat} {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem head_steps (h : Off o0) (c : Ctx base sha (s0 s) F18 W (s0 s)) (pc : (s0 s).pc = base + BitVec.ofNat 64 (o0 + 28))
    (ok8 : RdOk (s0 s) W (rT s + 8#64)) (ok40 : RdOk (s0 s) W (rT s + 40#64))
    (okS : RdOk (s0 s) W (rS s + 0#64)) (okN : RdOk (s0 s) W (nodeA s + 64#64)) :
    ∃ u, Seg base sha ret (s0 s) u (headTr o0 base s) ∧ Ctx base sha (s0 s) F18 W u ∧ HeadOut o0 base s u := by
  have ne : ∀ j : BitVec 5, j ≠ 29#5 → (s0 s).readReg64 (.gpr j) = s.readReg64 (.gpr j) := s0_reg s
  obtain ⟨u1, s1, c1, r1⟩ := zstep_mov (ret := ret) c pc (by zp) (c28 h) (by decide) (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := zstep_mov (ret := ret) c1 r1.pc (by zp) (c32 h) (by decide) (by decide)
  obtain ⟨u3, s3, c3, r3⟩ := zstep_mov (ret := ret) c2 r2.pc (by zp) (c36 h) (by decide) (by decide)
  have x0_3 : u3.readReg64 (.gpr 0#5) = rT s := by
    rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide), ne _ (by decide)]
  obtain ⟨u4, s4, c4, r4⟩ := zstep_ld (ret := ret) c3 r3.pc (by zp) (c40 h) (by decide) (by decide) x0_3 ok8
  obtain ⟨u5, s5, c5, r5⟩ := zstep_addr (ret := ret) c4 r4.pc (by zp) (c44 h) (by decide) (by decide)
  have x0_5 : u5.readReg64 (.gpr 0#5) = rT s := by rw [r5.other _ (by decide), r4.other _ (by decide), x0_3]
  obtain ⟨u6, s6, c6, r6⟩ := zstep_ld (ret := ret) c5 r5.pc (by zp) (c48 h) (by decide) (by decide) x0_5 ok40
  obtain ⟨u7, s7, c7, r7⟩ := zstep_movz (ret := ret) c6 r6.pc (by zp) (c52 h) (by decide) (by decide)
  obtain ⟨u8, s8, c8, r8⟩ := zstep_madd (ret := ret) c7 r7.pc (by zp) (c56 h) (by decide) (by decide)
  have a9 : u7.readReg64 (.gpr 9#5) = rT s + nOff s := by
    rw [r7.other 9#5 (by decide), r6.other 9#5 (by decide), r5.val, r4.other 0#5 (by decide), r4.val, x0_3]
  have a10 : u7.readReg64 (.gpr 10#5) = rootI s := by
    rw [r7.other 10#5 (by decide), r6.val]
  have x20_8 : u8.readReg64 (.gpr 20#5) = nodeA s := by
    rw [r8.val, a9, a10, r7.val]
  have x23_8 : u8.readReg64 (.gpr 23#5) = rS s := by
    rw [r8.other _ (by decide), r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide),
      r4.other _ (by decide), r3.val, r2.other _ (by decide), r1.other _ (by decide), ne _ (by decide)]
  obtain ⟨u9, s9, c9, r9⟩ := zstep_ld (ret := ret) c8 r8.pc (by zp) (c60 h) (by decide) (by decide) x23_8 okS
  have x20_9 : u9.readReg64 (.gpr 20#5) = nodeA s := by rw [r9.other _ (by decide), x20_8]
  obtain ⟨u10, s10, c10, r10⟩ := zstep_ld (ret := ret) c9 r9.pc (by zp) (c64 h) (by decide) (by decide) x20_9 okN
  obtain ⟨u11, s11, c11, f11⟩ := zstep_cmp (ret := ret) c10 r10.pc (by zp) (c68 h)
  have g10 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 20#5 → u10.readReg64 (.gpr j) = u3.readReg64 (.gpr j) :=
    fun j h9 h10 h20 => by
      rw [r10.other _ h10, r9.other _ h9, r8.other _ h20, r7.other _ h20, r6.other _ h10, r5.other _ h9,
        r4.other _ h9]
  refine ⟨u11, ?_, c11, ⟨f11.pc, ?_, c11.sp, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      (s10.trans s11)))))))))
    simp only [headTr, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [f11.mem, r10.mem, r9.mem, r8.mem, r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  · rw [f11.regs, g10 _ (by decide) (by decide) (by decide), x0_3]
  · rw [f11.regs, r10.other _ (by decide), x20_9]
  · rw [f11.regs, g10 _ (by decide) (by decide) (by decide), r3.other _ (by decide), r2.other _ (by decide),
      r1.val, ne _ (by decide)]
  · rw [f11.regs, g10 _ (by decide) (by decide) (by decide), r3.other _ (by decide), r2.val,
      r1.other _ (by decide), ne _ (by decide)]
  · rw [f11.regs, g10 _ (by decide) (by decide) (by decide), r3.val, r2.other _ (by decide),
      r1.other _ (by decide), ne _ (by decide)]
  · rw [f11.pstate, r10.val, r10.other 9#5 (by decide), r9.val]

end Ssz.ARM64.ssz_serialize_size
