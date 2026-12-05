import SszProofs.ARM64.ssz_hash_pair.Footprint
import SszProofs.ARM64.Projection

/-!
The call of `ssz_hash_pair` from an admissible entry that meets the contract
entry, and the facts about its asm-ssz events.
-/

namespace Ssz.ARM64.ssz_hash_pair

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.HashPair
open Ssz.Layout (rootAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem call {e : Env} {m : Crypto.Baseline.Memory} {a : Args} (he : entry m a) (adm : Adm e m a) :
    ∃ t shaEvs, Walk e.base e.sha (ret e) e.state t
        (bodyTrace e.base e.sha e.state.sp (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.left)
          (BitVec.ofNat 64 a.right) (BitVec.ofNat 64 a.out) (bufOf m a) ++ shaEvs ++
          tailTrace e.base e.state.sp) ∧
      shaEvs.length = 6264 ∧ (∀ ev ∈ shaEvs, (ev.pc - e.sha).toNat < 896) ∧
      t.sp = e.state.sp ∧ (∀ k, 19 ≤ k → k ≤ 30 → t.readReg64 (x k) = e.state.readReg64 (x k)) ∧
      t.readReg64 (x 18) = e.state.readReg64 (x 18) ∧ t.readReg64 (x 0) = 0#64 ∧
      rootAt (fun p => t.mem.read8 p) a.out = Ssz.Reference.hashPair (rootAt m a.left) (rootAt m a.right) ∧
      (∀ p, ¬writable m a p → ¬stack e p → t.mem.read8 p = m p) := by
  have ent := entry_of he adm
  obtain ⟨t, shaEvs, walk, len, inside, sp, regs, x18, x0, digest, frame⟩ := hash_pair_walk ent
  rw [reg0 adm, reg1 adm, reg2 adm, reg3 adm] at walk
  rw [reg1 adm, reg2 adm, reg3 adm] at digest
  obtain ⟨_, ctxF, ⟨_, shaF, _, _, _⟩, ⟨_, leftF⟩, ⟨_, rightF⟩, ⟨_, outF⟩, _, _, _, _, _⟩ := he
  unfold Ssz.Layout.Fits at ctxF shaF leftF rightF outF
  have r := room adm
  have spLt := e.state.sp.isLt
  refine ⟨t, shaEvs, walk, len, inside, sp, regs, x18, x0,
    result_bridge m e.state.mem t.mem adm.memory a.left a.right a.out digest, ?_⟩
  intro p nw ns
  rw [← adm.memory p]
  apply frame p
  · exact fun h => ns (frame_stack adm p h)
  · apply Nat.le_of_not_lt
    intro h
    apply ns
    have h' : Ssz.ARM64.Within (fpOf e.state - 416#64) 416 p := h
    rw [low_eq _ r, within_nat_iff (by omega)] at h'
    rw [stack_iff adm]
    unfold Ssz.Layout.Within at h'
    omega
  · rw [reg3 adm]
    intro h
    exact nw (Or.inl ((within_nat_iff (by omega) p).mp h))
  · intro h
    apply nw
    right
    have e24 : bufOf m a + 24#64 = BitVec.ofNat 64 (sha m a + 24) := by
      rw [bufOf, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, BitVec.ofNat_add]
    rw [e24, within_nat_iff (by omega)] at h
    exact h

theorem ownTrace_targets (e : Env) (m : Crypto.Baseline.Memory) (a : Args) :
    ∀ ev ∈ ownTrace e m a, ev.target = none ∨ ev.target = some e.sha := by
  simp only [ownTrace, bodyTrace, tailTrace, enterTrace, copyTrace, leaveTrace, pairEvent, plainEvent,
    List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, true_or, or_true, and_self]

theorem ownTrace_low {e : Env} {m : Crypto.Baseline.Memory} {a : Args} (adm : Adm e m a) :
    ∀ ev ∈ ownTrace e m a, (e.state.sp - ev.low).toNat ≤ 512 := by
  have r := room adm
  have spLt := e.state.sp.isLt
  simp only [ownTrace, bodyTrace, tailTrace, enterTrace, copyTrace, leaveTrace, pairEvent, plainEvent,
    List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  and_intros
  all_goals bv_omega

theorem ownTrace_length (e : Env) (m : Crypto.Baseline.Memory) (a : Args) : (ownTrace e m a).length = 29 := by
  simp [ownTrace, bodyTrace, tailTrace, enterTrace, copyTrace, leaveTrace]

end Ssz.ARM64.ssz_hash_pair
