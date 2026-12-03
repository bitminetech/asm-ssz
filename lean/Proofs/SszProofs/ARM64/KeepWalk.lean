import SszProofs.ARM64.ssz_verify_merkle_proof.Keep

/-!
Permissions across any run of the general machine.

`PermInv before after`: every byte keeps its normalized permission, and a byte
that is not marked lazy-free stays so. Every instruction of the imported model
keeps it (stores only write bytes with `write8`, which keeps the permission and
clears the lazy-free bit), so every `DWalk` keeps it. `PermInv` gives `Keep`
(readable bytes stay readable, writability unchanged), and with unchanged image
bytes it keeps the images linked.
-/

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 100000

def PermInv (before after : Arm64.Memory) : Prop :=
  ∀ p, after.perm p = before.perm p ∧ (before.isLazyFree p = false → after.isLazyFree p = false)

theorem PermInv.refl (m : Arm64.Memory) : PermInv m m := fun _ => ⟨rfl, id⟩

theorem PermInv.trans {a b c : Arm64.Memory} (one : PermInv a b) (two : PermInv b c) : PermInv a c := fun p =>
  ⟨(two p).1.trans (one p).1, fun h => (two p).2 ((one p).2 h)⟩

theorem permInv_write8 (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) : PermInv m (m.write8 a v) := by
  intro p
  refine ⟨perm_write8 m a p v, fun h => ?_⟩
  by_cases hp : p = a
  · subst hp
    simp only [Arm64.Memory.isLazyFree, Arm64.Memory.write8, if_true, Arm64.Memory.rawPerm]
    cases hc : m.cells p with
    | none => simp
    | some c => rcases c with ⟨q, b⟩; cases q <;> simp
  · simp only [Arm64.Memory.isLazyFree, Arm64.Memory.write8, if_neg hp]
    exact h

theorem permInv_write16 (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 16) : PermInv m (m.write16 a v) :=
  (permInv_write8 _ _ _).trans (permInv_write8 _ _ _)

theorem permInv_write32 (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 32) : PermInv m (m.write32 a v) :=
  (((permInv_write8 _ _ _).trans (permInv_write8 _ _ _)).trans (permInv_write8 _ _ _)).trans (permInv_write8 _ _ _)

theorem permInv_write64 (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 64) : PermInv m (m.write64 a v) := by
  unfold Arm64.Memory.write64
  exact (((((((permInv_write8 _ _ _).trans (permInv_write8 _ _ _)).trans (permInv_write8 _ _ _)).trans
    (permInv_write8 _ _ _)).trans (permInv_write8 _ _ _)).trans (permInv_write8 _ _ _)).trans
    (permInv_write8 _ _ _)).trans (permInv_write8 _ _ _)

theorem permInv_write128 (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 128) : PermInv m (m.write128 a v) :=
  (permInv_write64 _ _ _).trans (permInv_write64 _ _ _)

theorem permInv_writeSized (m : Arm64.Memory) (sz : MemWidth) (a v : BitVec 64) : PermInv m (m.writeSized sz a v) := by
  cases sz
  · exact permInv_write8 _ _ _
  · exact permInv_write16 _ _ _
  · exact permInv_write32 _ _ _
  · exact permInv_write64 _ _ _

theorem permInv_writeSimdSized (m : Arm64.Memory) (sz : SimdMemSize) (a : BitVec 64) (v : BitVec 128) :
    PermInv m (m.writeSimdSized sz a v) := by
  cases sz
  · exact permInv_write8 _ _ _
  · exact permInv_write16 _ _ _
  · exact permInv_write32 _ _ _
  · exact permInv_write64 _ _ _
  · exact permInv_write128 _ _ _

theorem PermInv.w8 {m m' : Arm64.Memory} (h : PermInv m m') (a : BitVec 64) (v : BitVec 8) :
    PermInv m (m'.write8 a v) := h.trans (permInv_write8 _ _ _)
theorem PermInv.w16 {m m' : Arm64.Memory} (h : PermInv m m') (a : BitVec 64) (v : BitVec 16) :
    PermInv m (m'.write16 a v) := h.trans (permInv_write16 _ _ _)
theorem PermInv.w32 {m m' : Arm64.Memory} (h : PermInv m m') (a : BitVec 64) (v : BitVec 32) :
    PermInv m (m'.write32 a v) := h.trans (permInv_write32 _ _ _)
theorem PermInv.w64 {m m' : Arm64.Memory} (h : PermInv m m') (a : BitVec 64) (v : BitVec 64) :
    PermInv m (m'.write64 a v) := h.trans (permInv_write64 _ _ _)
theorem PermInv.w128 {m m' : Arm64.Memory} (h : PermInv m m') (a : BitVec 64) (v : BitVec 128) :
    PermInv m (m'.write128 a v) := h.trans (permInv_write128 _ _ _)
theorem PermInv.wSized {m m' : Arm64.Memory} (h : PermInv m m') (sz : MemWidth) (a v : BitVec 64) :
    PermInv m (m'.writeSized sz a v) := h.trans (permInv_writeSized _ _ _ _)
theorem PermInv.wSimd {m m' : Arm64.Memory} (h : PermInv m m') (sz : SimdMemSize) (a : BitVec 64) (v : BitVec 128) :
    PermInv m (m'.writeSimdSized sz a v) := h.trans (permInv_writeSimdSized _ _ _ _)

theorem PermInv.simdStore {m : Arm64.Memory} (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (m' : Arm64.Memory), PermInv m m' →
      PermInv m (simdStoreRegs sz rd k vt ea m')
  | 0, _, _, _, h => by simp only [simdStoreRegs]; exact h
  | k + 1, vt, ea, m', h => by
    simp only [simdStoreRegs]
    exact PermInv.simdStore sz rd k _ _ _ (h.wSimd _ _ _)

theorem mem_simdLoadRegs (sz : SimdMemSize) (m : Arm64.Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State), (simdLoadRegs sz m k vt ea s).mem = s.mem
  | 0, _, _, _ => by simp only [simdLoadRegs]
  | k + 1, vt, ea, s => by
    simp only [simdLoadRegs]
    rw [mem_simdLoadRegs sz m k]; rfl

@[simp] theorem mem_writeReg' (s : State) (w : RegWidth) (r : Reg) (v : BitVec 64) : (s.writeReg w r v).mem = s.mem := by
  unfold State.writeReg; split <;> simp [State.writeReg32, mem_writeReg64]
@[simp] theorem mem_writeReg32' (s : State) (r : Reg) (v : BitVec 32) : (s.writeReg32 r v).mem = s.mem := by
  unfold State.writeReg32; simp [mem_writeReg64]
@[simp] theorem mem_writeVReg128' (s : State) (r : BitVec 5) (v : BitVec 128) : (s.writeVReg128 r v).mem = s.mem := rfl
@[simp] theorem mem_writeVReg64' (s : State) (r : BitVec 5) (v : BitVec 64) : (s.writeVReg64 r v).mem = s.mem := rfl
@[simp] theorem mem_writeVReg32' (s : State) (r : BitVec 5) (v : BitVec 32) : (s.writeVReg32 r v).mem = s.mem := rfl
@[simp] theorem mem_setPState' (s : State) (p : PState) : (s.setPState p).mem = s.mem := rfl
@[simp] theorem mem_setFpsr' (s : State) (v : BitVec 32) : (s.setFpsr v).mem = s.mem := rfl
@[simp] theorem mem_orFpsr' (s : State) (v : BitVec 32) : (s.orFpsr v).mem = s.mem := rfl
@[simp] theorem mem_setStatus' (s : State) (v : ExecStatus) : (s.setStatus v).mem = s.mem := rfl
@[simp] theorem mem_stepExclOracle' (s : State) : s.stepExclOracle.mem = s.mem := rfl
@[simp] theorem mem_nextOracle' (s : State) : s.nextOracle.mem = s.mem := rfl

theorem permInv_ite {m : Arm64.Memory} {c : Prop} [Decidable c] {a b : State} (ha : PermInv m a.mem)
    (hb : PermInv m b.mem) : PermInv m (if c then a else b).mem := by
  by_cases h : c
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

set_option maxHeartbeats 0 in
theorem permInv_exec (svc : State → State) (hsvc : ∀ s, (svc s).mem = s.mem) (i : Instr) (s : State) :
    PermInv s.mem (execInstWithSvc svc i s).mem := by
  cases i <;> simp only [execInstWithSvc] <;> (repeat' split) <;> (try exact PermInv.refl _)
  all_goals (try simp only [advance_mem, setPC_mem, setMem_mem, mem_writeReg64, mem_writeReg', mem_writeReg32',
    mem_writeVReg128', mem_writeVReg64', mem_writeVReg32', mem_setPState', mem_setFpsr', mem_orFpsr',
    mem_setStatus', mem_stepExclOracle', mem_nextOracle', mem_simdLoadRegs, hsvc, execLdr, execStr, execLdp, execStp,
    execLdrLit, execAddSubImm, execAddSubExt, execAddSubShift, execAddSubCarry, execLogicalImm, execLogicalShift,
    execMoveWide, execBitfield, execCondSelect, execCondCompare, execDataProc1, execDataProc2, execDataProc3,
    applySimdResult, applySimdSatResult])
  all_goals (repeat' split)
  all_goals (try simp only [advance_mem, setPC_mem, setMem_mem, mem_writeReg64, mem_writeReg', mem_writeReg32',
    mem_writeVReg128', mem_writeVReg64', mem_writeVReg32', mem_setPState', mem_setFpsr', mem_orFpsr',
    mem_setStatus', mem_stepExclOracle', mem_nextOracle', mem_simdLoadRegs])
  all_goals (repeat (first | exact PermInv.refl _ | apply PermInv.w8 | apply PermInv.w16 | apply PermInv.w32 | apply PermInv.w64 | apply PermInv.w128 | apply PermInv.wSized | apply PermInv.wSimd | apply PermInv.simdStore))
  all_goals (try (dsimp only; exact PermInv.refl _))
  all_goals (repeat' split) <;> (try simp only [advance_mem, setPC_mem, setMem_mem, mem_writeReg64, mem_writeReg',
    mem_writeReg32', mem_writeVReg128', mem_writeVReg64', mem_writeVReg32', mem_setPState', mem_setFpsr', mem_orFpsr',
    mem_setStatus', mem_stepExclOracle', mem_nextOracle', mem_simdLoadRegs]) <;> (try exact PermInv.refl _) <;>
    (try (dsimp only; exact PermInv.refl _))
  all_goals (repeat' (first | apply permInv_ite | split)) <;> (try simp only [advance_mem, setPC_mem, setMem_mem,
    mem_writeReg64, mem_writeReg', mem_writeReg32', mem_writeVReg128', mem_writeVReg64', mem_writeVReg32',
    mem_setPState', mem_setFpsr', mem_orFpsr', mem_setStatus', mem_stepExclOracle', mem_nextOracle',
    mem_simdLoadRegs]) <;> (try exact PermInv.refl _) <;> (try (dsimp only; exact PermInv.refl _))


end Ssz.ARM64

namespace Ssz.ARM64

open Arm64

theorem permInv_evalInst (prog : Program) (hsvc : ∀ s, (prog.svc s).mem = s.mem) (i : Instr) (s : State) :
    PermInv s.mem (prog.evalInst i s).mem :=
  permInv_exec _ (fun t => by
    simp only [evalSvc]
    apply Arm64.Memory.ext; funext a
    simp only [hsvc]; split <;> rfl) i s

end Ssz.ARM64
