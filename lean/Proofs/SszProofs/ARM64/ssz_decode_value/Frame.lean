import SszProofs.ARM64.ssz_decode_value.Step2
import SszProofs.ARM64.ssz_decode_value.Bound
import SszProofs.ARM64.TraceMacros
import SszProofs.ARM64.MerkleRecGood

/-!
The frame of `ssz_decode_value`: `ENTER 96` (a 192-byte frame, text offset 1504 to
1528), `LEAVE 96` and RET (3512 to 3536), and the pair steps it uses (`ldp x9, x10`
from the cursor at 1544 and from `sp + 128` at 3504, `stp x9, x10` to `sp + 128` at
1548 and to the cursor at 3508).

- `F18`: the registers `Ctx` fixes: X18 only.
- `S0 s0`: the frame base after ENTER (`s0.sp − 192`). Saved registers at
  `[S0, S0 + 96)`, locals at `S0 + 96` (child slot 96 to 128, cursor at entry 128 to
  144, value start 144, form 152, spare 160 to 192).
- `Wset e W0`: the bytes one call may change: `W0`, and the granted stack below the entry
  SP except the 96 bytes of saved registers of its own frame.
- `enter`: ENTER from the entry state as a segment, and `Ctx` at the state after ENTER,
  at 1532.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.ARM64.ssz_value_level (Ctx ctx_write)
open Ssz.ARM64.ssz_verify_merkle_proof (Keep keep_write64 pc_next)
open Ssz.ARM64.MerkleRec (pairEv)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem enter_code : EnterCode 1504 192 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  i4 := by decide +kernel
  i5 := by decide +kernel
  i6 := by decide +kernel

theorem leave_code : LeaveCode 3512 192 where
  aligned := by decide
  inText := by decide
  plain := by decide +kernel
  i0 := by decide +kernel
  i1 := by decide +kernel
  i2 := by decide +kernel
  i3 := by decide +kernel
  i4 := by decide +kernel
  i5 := by decide +kernel
  i6 := by decide +kernel

def F18 (n : Nat) : Bool := n == 18

/-- The frame base after `ENTER 96`. -/
abbrev S0 (s0 : State) : BitVec 64 := s0.sp + (0 - BitVec.ofNat 64 192)

/-- The bytes one call may change. -/
def Wset (e : Env) (W0 : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  W0 p ∨ (stack e p ∧ ¬Within (S0 e.state) 96 p)

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- ENTER: the segment to 1532 and `Ctx` at the state after ENTER. -/
theorem enter {s0 : State} {W : BitVec 64 → Prop} (ready : EnterReady base sha 1504 192 s0) :
    Seg base sha ret s0 (enterState s0 192) (enterTrace base 1504 s0.sp 192) ∧
      Ctx base sha (enterState s0 192) F18 W (enterState s0 192) ∧
      (enterState s0 192).pc = base + BitVec.ofNat 64 1532 := by
  obtain ⟨_, l7, st7⟩ := enter_run enter_code ready
  obtain ⟨_, pc7, _⟩ := enter_regs s0 192
  refine ⟨enter_seg enter_code ready, Ssz.ARM64.ssz_value_level.Ctx.start l7 st7, ?_⟩
  rw [pc7, ready.pc]; simp only [pc_next]

/-- `stp r1, r2, [b, #off]`. -/
theorem step_stp {t : State} {o : Nat} {r1 r2 b : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.stp .W64 r1 r2 (.Offset b off)))
    (aligned : checkRegSPAligned t b = true)
    (w1 : t.mem.canWrite (t.readReg64 b + off) 8 = true)
    (w2 : t.mem.canWrite (t.readReg64 b + off + 8#64) 8 = true)
    (region : ∀ p, Within (t.readReg64 b + off) 8 p ∨ Within (t.readReg64 b + off + 8#64) 8 p → W p) :
    ∃ u, Seg base sha ret t u [pairEv base o s.sp true (t.readReg64 b + off)] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = (t.mem.write64 (t.readReg64 b + off) (t.readReg64 r1)).write64 (t.readReg64 b + off + 8#64)
        (t.readReg64 r2) ∧
      (∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.sp = t.sp ∧ u.pstate = t.pstate := by
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_stp_off _ _ _ _ _ _ aligned w1 w2] at h
  have ev : mkEvent sha (.stp .W64 r1 r2 (.Offset b off)) t = pairEv base o s.sp true (t.readReg64 b + off) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, pairEv, pc, c.sp,
      MemWidth.bytes]
  rw [ev] at h
  refine ⟨_, h, ?_, by rw [advance_pc, setMem_pc, pc, pc_next], by rw [advance_mem, setMem_mem],
    fun j => by rw [advance_read, setMem_read], by rw [advance_sp, setMem_sp], by cases t; rfl⟩
  refine ⟨?_, c.running, by rw [advance_sp, setMem_sp]; exact c.sp,
    fun j hj => by rw [advance_read, setMem_read]; exact c.regs j hj, ?_, ?_⟩
  · rw [advance_mem, setMem_mem]
    exact linked_write64 (linked_write64 c.linked _ _ w1) _ _ (by rw [canWrite_write64]; exact w2)
  · rw [advance_mem, setMem_mem]; exact (c.keep.trans (keep_write64 _ _ _)).trans (keep_write64 _ _ _)
  · intro p hp
    rw [advance_mem, setMem_mem, read8_write64_out _ _ _ _ (fun hw => hp (region p (Or.inr hw))),
      read8_write64_out _ _ _ _ (fun hw => hp (region p (Or.inl hw)))]
    exact c.same p hp

/-- `ldp r1, r2, [b, #off]` into two free registers. -/
theorem step_ldp {t : State} {o : Nat} {r1 r2 : BitVec 5} {b : Reg} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldp .W64 false (.gpr r1) (.gpr r2) (.Offset b off)))
    (aligned : checkRegSPAligned t b = true)
    (h1 : F r1.toNat = false) (h2 : F r2.toNat = false) (n1 : r1 ≠ 31#5) (n2 : r2 ≠ 31#5) (n12 : r1 ≠ r2)
    (rd1 : t.mem.canRead (t.readReg64 b + off) 8 = true)
    (rd2 : t.mem.canRead (t.readReg64 b + off + 8#64) 8 = true) :
    ∃ u, Seg base sha ret t u [pairEv base o s.sp false (t.readReg64 b + off)] ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧ u.mem = t.mem ∧
      u.readReg64 (.gpr r1) = t.mem.read64 (t.readReg64 b + off) ∧
      u.readReg64 (.gpr r2) = t.mem.read64 (t.readReg64 b + off + 8#64) ∧
      (∀ j, j ≠ r1 → j ≠ r2 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.sp = t.sp ∧
      u.pstate = t.pstate := by
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_ldp_off _ _ _ _ _ _ aligned rd1 rd2] at h
  have ev : mkEvent sha (.ldp .W64 false (.gpr r1) (.gpr r2) (.Offset b off)) t =
      pairEv base o s.sp false (t.readReg64 b + off) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, pairEv, pc, c.sp, MemWidth.bytes,
      Bool.false_eq_true, ite_false]
  rw [ev] at h
  have c1 := ctx_write c r1 (t.mem.read64 (t.readReg64 b + off)) h1 n1
  have c2 := ctx_write (s := s) (t := (t.writeReg64 (.gpr r1) (t.mem.read64 (t.readReg64 b + off))).advancePC)
    c1 r2 (t.mem.read64 (t.readReg64 b + off + 8#64)) h2 n2
  refine ⟨_, h, ?_, ?_, by simp only [advance_mem, mem_writeReg64], ?_, ?_, ?_, ?_, by cases t; rfl⟩
  · exact c2.regsOnly (by simp only [advance_mem, mem_writeReg64]) (by simp only [advance_status, status_writeReg64])
      (by simp only [advance_sp, sp_writeReg64_gpr]) (fun j _ => by cases t; rfl)
  · rw [advance_pc, pc_writeReg64, pc_writeReg64, pc, pc_next]
  · rw [advance_read, read_write_ne _ _ _ _ n2 n12, read_write_eq _ _ _ n1]
  · rw [advance_read, read_write_eq _ _ _ n2]
  · intro j hj1 hj2
    rw [advance_read, read_write_ne _ _ _ _ n2 hj2, read_write_ne _ _ _ _ n1 hj1]
  · simp only [advance_sp, sp_writeReg64_gpr]

end Ssz.ARM64.ssz_decode_value
