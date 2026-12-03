import SszProofs.ARM64.ssz_value_level.Step
import SszProofs.ARM64.ssz_child_level.Code

/-!
Step lemmas that `ssz_child_level` needs beyond those of `ssz_value_level`:
a store with SP as base (the callee's `Slot` at SP + 96).
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (Keep keep_write64 exec_str_off pc_next)

set_option maxRecDepth 100000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- `str rt, [sp, #off]` with SP 16-byte aligned. -/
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

end Ssz.ARM64.ssz_child_level
