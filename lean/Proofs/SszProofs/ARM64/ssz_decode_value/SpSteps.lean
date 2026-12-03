import SszProofs.ARM64.ssz_decode_value.Close
import SszProofs.ARM64.ssz_value_level.Lv

/-!
Steps with SP as base (`str`, `ldr` at `sp + off`, copies of `MerkleRecStep2`) and
`step_ld`: a load of a u64 that holds its value at the start of the stretch (`RdOk`:
readable, outside the write set), for the words of `ssz_decode_value`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.ARM64.ssz_verify_merkle_proof (Keep keep_write64 RegOut regOut_write exec_str_off pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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
      (∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.sp = t.sp := by
  have spr : t.readReg64 .sp = t.sp := rfl
  have al : checkRegSPAligned t .sp = true := spAligned_of_toNat t aligned
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_str_off _ _ _ _ _ al (by rw [spr]; exact writable), spr] at h
  have ev : mkEvent sha (.str .X64 rt (.Offset .sp off)) t = aev base o s.sp true (t.sp + off) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, aev, pc, c.sp, spr]
  rw [ev] at h
  refine ⟨_, h, ?_, by rw [advance_pc, setMem_pc, pc, pc_next], by rw [advance_mem, setMem_mem],
    fun j => by rw [advance_read, setMem_read], by rw [advance_sp, setMem_sp]⟩
  refine ⟨?_, c.running, by rw [advance_sp, setMem_sp]; exact c.sp,
    fun j hj => by rw [advance_read, setMem_read]; exact c.regs j hj, ?_, ?_⟩
  · rw [advance_mem, setMem_mem]; exact linked_write64 c.linked _ _ writable
  · rw [advance_mem, setMem_mem]; exact c.keep.trans (keep_write64 _ _ _)
  · intro p hp
    rw [advance_mem, setMem_mem, read8_write64_out _ _ _ _ (fun hw => hp (region p hw))]
    exact c.same p hp

/-- `ldr rd, [sp, #off]` with SP 16-byte aligned. -/
theorem step_ldr_sp {t : State} {o : Nat} {rd : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W64 .X64 false (.gpr rd) (.Offset .sp off))) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) (aligned : t.sp.toNat % 16 = 0) (readable : t.mem.canRead (t.sp + off) 8 = true) :
    ∃ u, Seg base sha ret t u [aev base o s.sp false (t.sp + off)] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (t.mem.read64 (t.sp + off)) := by
  have spr : t.readReg64 .sp = t.sp := rfl
  have al : checkRegSPAligned t .sp = true := spAligned_of_toNat t aligned
  obtain ⟨u, h, cu, r⟩ := step_reg (ret := ret) c pc ho code rfl
    (exec_ldr_off _ _ _ _ _ al (by rw [spr]; exact readable)) hF h31
  have ev : mkEvent sha (.ldr .W64 .X64 false (.gpr rd) (.Offset .sp off)) t =
      aev base o s.sp false (t.sp + off) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, aev, pc, c.sp, spr]
  rw [ev] at h
  rw [spr] at r
  exact ⟨u, h, cu, r⟩

/-- A load of a u64 that holds its value at the start of the stretch. -/
theorem step_ld {t : State} {o : Nat} {rd b : BitVec 5} {off A : BitVec 64}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr b) off))) (hF : F rd.toNat = false)
    (h31 : rd ≠ 31#5) (hb : t.readReg64 (.gpr b) = A) (ok : RdOk s W (A + off)) :
    ∃ u, Seg base sha ret t u [aev base o s.sp false (A + off)] ∧ Ctx base sha s F W u ∧
      RegOut base o t u rd (s.mem.read64 (A + off)) := by
  rw [← hb] at ok ⊢
  obtain ⟨u, h, cu, r⟩ := step_ldr (ret := ret) c pc ho code hF h31 (rd_perm c ok)
  rw [rd_val c ok] at r
  exact ⟨u, h, cu, r⟩

end Ssz.ARM64.ssz_decode_value
