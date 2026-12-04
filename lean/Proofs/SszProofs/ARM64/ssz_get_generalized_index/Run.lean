import SszProofs.ARM64.ssz_get_generalized_index.Call

/-!
`call`: the whole call of `ssz_get_generalized_index` on ARM64, from an
admissible entry that meets the contract entry, as one `Walk` with the events
`traceOf`, and its status, memory and registers at return.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Ssz.Proofs.Reference.GindexStep

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

/-- The status and memory after the call against the node walk. -/
def WalkResult (m : Crypto.Baseline.Memory) (a : Args) (status : Nat) (after : Crypto.Baseline.Memory) : Prop :=
  match gindexWalk (descriptorAt m a.type) (pathSteps m a.path) with
  | .ok index => status = Status.OK ∧ u64At after a.gindex = index
  | .error c => status = c

theorem exit_any {C : Ctx} {o : Nat} {r : BitVec 5 → BitVec 64} {p : PState} {s : State} (h : St C o r p s)
    (L : Linked C.base C.sha C.mem) (hr : r 30#5 = C.ret)
    (ho : o = 3320 ∨ o = 3328 ∨ o = 3336 ∨ o = 3344 ∨ o = 3352) :
    ∃ t, Walk C.base C.sha C.ret s t (evs C (Ps [o, o + 4])) ∧ t.mem = C.mem ∧ t.sp = C.sp ∧
      t.readReg64 (.gpr 0#5) = failStatus o ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 31#5 → t.readReg64 (.gpr j) = r j) := by
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨t, w, m3, sp3, x0, rg⟩ := exit_walk h L c3320 c3324 hr
    exact ⟨t, w, m3, sp3, by rw [x0]; rfl, rg⟩
  · obtain ⟨t, w, m3, sp3, x0, rg⟩ := exit_walk h L c3328 c3332 hr
    exact ⟨t, w, m3, sp3, by rw [x0]; rfl, rg⟩
  · obtain ⟨t, w, m3, sp3, x0, rg⟩ := exit_walk h L c3336 c3340 hr
    exact ⟨t, w, m3, sp3, by rw [x0]; rfl, rg⟩
  · obtain ⟨t, w, m3, sp3, x0, rg⟩ := exit_walk h L c3344 c3348 hr
    exact ⟨t, w, m3, sp3, by rw [x0]; rfl, rg⟩
  · obtain ⟨t, w, m3, sp3, x0, rg⟩ := exit_walk h L c3352 c3356 hr
    exact ⟨t, w, m3, sp3, by rw [x0]; rfl, rg⟩

set_option maxHeartbeats 3000000 in
theorem call {e : Env} {m : Crypto.Baseline.Memory} {a : Args} (he : entry m a) (adm : Adm e m a) :
    ∃ t, Walk e.base e.sha (ret e) e.state t (traceOf (ctxOf e) a (rdR m a) (pathCount m a.path)) ∧
      t.sp = e.state.sp ∧ (∀ k, 18 ≤ k → k ≤ 30 → t.readReg64 (x k) = e.state.readReg64 (x k)) ∧
      (∀ p, ¬Ssz.Layout.Within a.gindex 8 p → t.mem.read8 p = m p) ∧
      WalkResult m a (t.readReg64 (x 0)).toNat (fun p => t.mem.read8 p) := by
  let C := ctxOf e
  have L : Linked C.base C.sha C.mem := adm.linked
  let r0 : BitVec 5 → BitVec 64 := fun j => e.state.regs.read j
  have h0 : St C 2544 r0 e.state.pstate e.state :=
    ⟨adm.running, adm.pc, rfl, rfl, fun _ => rfl, rfl⟩
  have r00 : r0 0#5 = BitVec.ofNat 64 a.type := reg adm 0 (by decide)
  have r01 : r0 1#5 = BitVec.ofNat 64 a.path := reg adm 1 (by decide)
  have r02 : r0 2#5 = BitVec.ofNat 64 a.gindex := reg adm 2 (by decide)
  have okPro : RdOk C (rdR m a) (proEvs (r0 0#5) (r0 1#5)) := by
    rw [r00, r01]; exact rdOk_of he adm (pro_loads he)
  obtain ⟨t1, r1, p1, g1, h1, k1, live1, kok1⟩ := pro_lands h0 L okPro
  simp only [r00, r01] at g1 live1 kok1
  obtain ⟨desc, inv0, lrel0⟩ := start_rel he
  have w := w_of he
  obtain ⟨lo, le⟩ := loop_sim w (pathCount m a.path) (pathCount m a.path + 1) (k := 0) (by omega) (by omega)
    (by omega) inv0 lrel0
  rw [rest_zero] at le
  replace le : LoopEnd (loopRes (rdR m a) a (pathCount m a.path))
      (gindexRun (descriptorAt m a.type) ⟨(descriptorAt m a.type).root, 1, false, false⟩ (pathSteps m a.path)) := le
  replace lo : LoadsOk m a.type a.path (loopRes (rdR m a) a (pathCount m a.path)).1 := lo
  have nz : ∀ o, (loopRes (rdR m a) a (pathCount m a.path)).2 ≠ .fail o ∨ o ≠ 0 := by
    intro o
    unfold LoopEnd at le
    split at le
    · obtain ⟨o', ho, _, _, hm⟩ := le
      by_cases e0 : o = 0
      · left; rw [ho, e0]; intro h; cases h; omega
      · exact Or.inr e0
    · obtain ⟨l', hl', _⟩ := le
      left; rw [hl']; intro h; cases h
  have lands : Lands C r1 t1 (loopRes (rdR m a) a (pathCount m a.path)) :=
    loop_lands L (pathCount m a.path + 1) h1 live1 kok1 (rdOk_of he adm lo) nz
  obtain ⟨t2, r2, p2, g2, k2, h2⟩ := lands
  -- registers the call keeps
  have keep : ∀ j : BitVec 5, 18 ≤ j.toNat → r2 j = r0 j := by
    intro j hj
    rw [k2 j (by simp [temps]; omega), k1 j (by simp; omega)]
  have r22 : r2 2#5 = BitVec.ofNat 64 a.gindex := by
    rw [k2 _ (by decide), k1 _ (by decide), r02]
  have r230 : r2 30#5 = C.ret := by rw [keep _ (by decide)]; rfl
  have gfit := he.2.2.1.2
  unfold Fits at gfit
  have hpre : ∀ fin t3, Walk C.base C.sha C.ret t2 t3 fin →
      Walk e.base e.sha (ret e) e.state t3
        (evs C (proEvs (BitVec.ofNat 64 a.type) (BitVec.ofNat 64 a.path) ++ (loopRes (rdR m a) a (pathCount m a.path)).1) ++ fin) := by
    intro fin t3 w3
    rw [evs_append, List.append_assoc]
    exact g1.walk (g2.walk w3)
  have regsOut : ∀ t3 : State, (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 31#5 → t3.readReg64 (.gpr j) = r2 j) →
      ∀ k, 18 ≤ k → k ≤ 30 → t3.readReg64 (x k) = e.state.readReg64 (x k) := by
    intro t3 hr k hk1 hk2
    have hj : (BitVec.ofNat 5 k).toNat = k := by simp; omega
    simp only [x]
    rw [hr _ (fun h => by have := congrArg BitVec.toNat h; simp at this; omega)
      (fun h => by have := congrArg BitVec.toNat h; simp at this; omega), keep _ (by rw [hj]; omega)]
    simp only [State.readReg64]
    rw [show (BitVec.ofNat 5 k == 31#5) = false from by
      rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega]
    rfl
  unfold LoopEnd at le
  unfold WalkResult gindexWalk
  generalize hres : loopRes (rdR m a) a (pathCount m a.path) = res at *
  split at le
  · -- a refusal
    rename_i c hc
    rw [hc]
    obtain ⟨o, ho, hs, hcl, hmem⟩ := le
    rw [ho] at h2
    obtain ⟨t3, w3, m3, sp3, x03, rg3⟩ := exit_any h2 L r230 hmem
    refine ⟨t3, ?_, sp3, regsOut t3 rg3, ?_, ?_⟩
    · simp only [traceOf, hres]; rw [ho]; exact hpre _ _ w3
    · intro p _; rw [m3]; exact adm.memory p
    · show (t3.readReg64 (.gpr 0#5)).toNat = c
      rw [x03, hs, toNat_ofNat_lt hcl]
  · -- the index
    rename_i st hst
    rw [hst]
    obtain ⟨l', hl', hrel, hidx⟩ := le
    rw [hl'] at h2
    obtain ⟨h2, live2⟩ := h2
    have perm : C.mem.canWrite (r2 2#5) 8 = true := by
      rw [r22]
      apply caller_write_of_bytes
      intro i hi
      apply (adm.writePerm _ _).2
      unfold writable Ssz.Layout.Within
      rw [toNat_offset (by omega)]; omega
    obtain ⟨t3, w3, m3, sp3, x03, rg3⟩ := done_walk h2 L r230 perm
    rw [live2.1, live2.2.2.2.2, r22] at *
    refine ⟨t3, ?_, sp3, regsOut t3 rg3, ?_, ?_⟩
    · simp only [traceOf, hres]; rw [hl']; exact hpre _ _ w3
    · intro p hp
      rw [m3]
      split
      · rw [read8_write64_out _ _ _ _ (fun hw => hp ((within_nat_iff (by omega) p).mp hw))]
        exact adm.memory p
      · exact adm.memory p
    · obtain ⟨h1z, h15⟩ := hrel
      cases hov : st.over
      · have z : l'.x1 = 0#64 := h1z.mpr hov
        simp only [hov, Bool.false_eq_true, if_false]
        refine ⟨?_, ?_⟩
        · show (t3.readReg64 (.gpr 0#5)).toNat = 0
          rw [x03, if_pos z]; rfl
        · rw [m3, if_pos z, h15 hov]
          rw [u64At_read64 _ (C.mem.write64 (BitVec.ofNat 64 a.gindex) (BitVec.ofNat 64 st.index)) (fun _ => rfl),
            read64_write64_same, toNat_ofNat_lt hidx]
      · have z : l'.x1 ≠ 0#64 := fun h => by have := h1z.mp h; rw [hov] at this; cases this
        simp only [hov, if_true]
        show (t3.readReg64 (.gpr 0#5)).toNat = 23
        rw [x03, if_neg z]; rfl

end Ssz.ARM64.ssz_get_generalized_index
