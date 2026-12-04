import SszProofs.ARM64.MerkleRecStep

/-!
Further step lemmas of the three Merkle functions: stores and loads with SP as
base, and STP of two registers (the zero pairs and the COPY32 halves).
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (Keep keep_write64 RegOut regOut_write exec_str_off pc_next)

set_option maxRecDepth 100000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- An event of an STP or LDP of two doublewords at `a`. -/
def pairEv (base : BitVec 64) (o : Nat) (S : BitVec 64) (write : Bool) (a : BitVec 64) : Event :=
  ⟨base + BitVec.ofNat 64 o, S, [⟨write, a, 8⟩, ⟨write, a + 8#64, 8⟩], none⟩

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
      (∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ u.sp = t.sp := by
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_stp_off _ _ _ _ _ _ aligned w1 w2] at h
  have ev : mkEvent sha (.stp .W64 r1 r2 (.Offset b off)) t = pairEv base o s.sp true (t.readReg64 b + off) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, pairEv, pc, c.sp,
      MemWidth.bytes]
  rw [ev] at h
  refine ⟨_, h, ?_, by rw [advance_pc, setMem_pc, pc, pc_next], by rw [advance_mem, setMem_mem],
    fun j => by rw [advance_read, setMem_read], by rw [advance_sp, setMem_sp]⟩
  refine ⟨?_, c.running, by rw [advance_sp, setMem_sp]; exact c.sp,
    fun j hj => by rw [advance_read, setMem_read]; exact c.regs j hj, ?_, ?_⟩
  · rw [advance_mem, setMem_mem]
    exact linked_write64 (linked_write64 c.linked _ _ w1) _ _ (by rw [canWrite_write64]; exact w2)
  · rw [advance_mem, setMem_mem]; exact (c.keep.trans (keep_write64 _ _ _)).trans (keep_write64 _ _ _)
  · intro p hp
    rw [advance_mem, setMem_mem, read8_write64_out _ _ _ _ (fun hw => hp (region p (Or.inr hw))),
      read8_write64_out _ _ _ _ (fun hw => hp (region p (Or.inl hw)))]
    exact c.same p hp

/-- The 8 bytes at `a` are readable at the start of the stretch and outside `W`. -/
def RdOk (s : State) (W : BitVec 64 → Prop) (a : BitVec 64) : Prop :=
  (∀ i, i < 8 → s.mem.canRead (a + BitVec.ofNat 64 i) 1 = true) ∧ ∀ p, Within a 8 p → ¬W p

theorem rd_val {t : State} (c : Ctx base sha s F W t) {a : BitVec 64} (ok : RdOk s W a) :
    t.mem.read64 a = s.mem.read64 a :=
  read64_congr fun i hi => c.same _ (ok.2 _ (within_offset a i 8 hi (by omega)))

theorem rd_perm {t : State} (c : Ctx base sha s F W t) {a : BitVec 64} (ok : RdOk s W a) :
    t.mem.canRead a 8 = true :=
  caller_read_of_bytes _ _ _ fun i hi => (c.keep _).1 (ok.1 i hi)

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

end Ssz.ARM64.MerkleRec
