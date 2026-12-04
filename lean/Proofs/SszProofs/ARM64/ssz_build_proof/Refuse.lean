import SszProofs.ARM64.ssz_build_proof.Close
import SszProofs.Reference.BuildProofWalkPasses

/-!
`ssz_build_proof`: the three refusals before SETUP_CTX, closed against the contract
result (`BuildProofWalk.BuildProof.result_iff_walk`): index 0 (NOT_A_GINDEX, label 82),
index 1 (ROOT_HAS_NO_BRANCH, label 81), `scratch` below the root node's `scratch`
(BUFFER_TOO_SMALL, label 80). `Rest` is what the rest of a run gives towards the
guarantees.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2
open Ssz.Reference (buildProofWalk)
open Ssz.ARM64.ssz_hash_tree_root (EndOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- What the rest of a run from `u` gives, towards the guarantees: `n` bounds its events. -/
structure Rest (e : Env) (m : Bytes) (a : Args) (n : Nat) (u fn : State) (L : List Event) : Prop where
  walk : Walk e.base e.sha (ret e) u fn L
  good : GoodB e m a L
  len : L.length ≤ n
  back : Returned e fn
  res : result m a (fn.readReg64 (x 0)).toNat (fun p => fn.mem.read8 p)
  kept : ∀ p, ¬writable m a p → ¬stack e p → fn.mem.read8 p = m p

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The loop-level reference on the caller's level. -/
abbrev walkRef (m : Bytes) (a : Args) : Except Nat (List ByteArray) :=
  buildProofWalk (descriptorAt m a.type) m
    (Ssz.Reference.valueLevelWalk (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlotRef m a.type a.value))
    (index m a) (decide (scratchNeed m a.type ≤ scratchSize m a.scratch)) (branchSize m a.branch)

/-- A refusal of the reference is the contract result of its status. -/
theorem res_error (he : entry m a) {c : Nat} (h : walkRef m a = .error c) (m' : Bytes) : result m a c m' := by
  have := (Ssz.Proofs.Reference.BuildProofWalk.BuildProof.result_iff_walk m a c m' he).mpr
  unfold walkRef at h
  rw [h] at this
  exact this rfl

theorem walk_zero (h : index m a = 0) : walkRef m a = .error Status.NOT_A_GINDEX := by
  unfold walkRef buildProofWalk; rw [if_pos h]

theorem walk_one (h : index m a = 1) : walkRef m a = .error Status.ROOT_HAS_NO_BRANCH := by
  unfold walkRef buildProofWalk; rw [if_neg (by omega), if_pos h]

theorem walk_small (h0 : index m a ≠ 0) (h1 : index m a ≠ 1)
    (sm : scratchSize m a.scratch < (rootNode m a.type).scratch) : walkRef m a = .error Status.BUFFER_TOO_SMALL := by
  unfold walkRef buildProofWalk
  rw [if_neg h0, if_neg h1, if_pos]
  unfold scratchNeed
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
  exact sm

/-- A status label reached under `Ctx` with the memory after ENTER: the rest of the run. -/
theorem refuse_end (A : Adm e m a) {v : State} (cv : Ctx e.base e.sha (s0 e.state) F18 (W0 e) v)
    (mv : v.mem = m0 e.state) {o : Nat} {imm : BitVec 16} {off : BitVec 64}
    (pc : v.pc = e.base + BitVec.ofNat 64 o) (ho : HPlain o) (hb : HPlain (o + 4))
    (i0 : instrAt o = some (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0)) (i1 : instrAt (o + 4) = some (.b off))
    (hd : BitVec.ofNat 64 (o + 4) + off = BitVec.ofNat 64 3232)
    (hres : ∀ m', result m a (imm.zeroExtend 64).toNat m') :
    ∃ fn L, Rest e m a 9 v fn L := by
  obtain ⟨fn, w, out⟩ := tail_status cv pc ho hb i0 i1 hd (al0 A) (frame_out A (fun _ h => h.elim)) (frame_perm A)
  refine ⟨fn, _, ⟨w, (good_pev2 A o (o + 4)).append (good_leave A), ?_,
    ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_, ?_⟩⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, leaveTrace]
    omega
  · rw [out.x0]; exact hres _
  · intro p hw hs
    rw [out.mem, mv]
    exact m0_byte A hs

/-- The refusals: the checks end at a status label. -/
theorem refusals (he : entry m a) (A : Adm e m a) {v : State} (cv : Ctx e.base e.sha (s0 e.state) F18 (W0 e) v)
    (mv : v.mem = m0 e.state)
    (hv : (gW e.state = 0#64 ∧ v.pc = e.base + BitVec.ofNat 64 3204) ∨
      (gW e.state ≠ 0#64 ∧ gW e.state = 1#64 ∧ v.pc = e.base + BitVec.ofNat 64 3196) ∨
      (gW e.state ≠ 0#64 ∧ gW e.state ≠ 1#64 ∧
        ConditionHolds .CC (Ssz.ARM64.ssz_verify_merkle_proof.subFlags (szW e.state) (needW e.state)) = true ∧
        v.pc = e.base + BitVec.ofNat 64 3188)) :
    ∃ fn L, Rest e m a 9 v fn L := by
  rcases hv with ⟨h0, pc⟩ | ⟨_, h1, pc⟩ | ⟨h0, h1, hc, pc⟩
  · have hi := (gW_zero he A).mp h0
    exact refuse_end A cv mv pc (by decide) (by decide) i3204 i3208 (by decide)
      (fun m' => res_error he (walk_zero hi) m')
  · have hi := (gW_one he A).mp h1
    exact refuse_end A cv mv pc (by decide) (by decide) i3196 i3200 (by decide)
      (fun m' => res_error he (walk_one hi) m')
  · have i0 : index m a ≠ 0 := fun h => h0 ((gW_zero he A).mpr h)
    have i1 : index m a ≠ 1 := fun h => h1 ((gW_one he A).mpr h)
    rw [cc_iff he A] at hc
    have sm := of_decide_eq_true hc
    exact refuse_end A cv mv pc (by decide) (by decide) i3188 i3192 (by decide)
      (fun m' => res_error he (walk_small i0 i1 sm) m')

end

end Ssz.ARM64.ssz_build_proof

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The state at SETUP_CTX (2592), after the checks passed. -/
structure AtSetup (e : Env) (m : Bytes) (a : Args) (u v : State) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (W0 e) v
  head : HeadOut e.base e.state u
  mem : v.mem = m0 e.state
  regs : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)
  pc : v.pc = e.base + BitVec.ofNat 64 2592
  two : 2 ≤ index m a
  big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch

/-- From the entry: a refusal before SETUP_CTX, closed, or SETUP_CTX reached with the
index at least 2 and enough `scratch`. -/
theorem early (he : entry m a) (A : Adm e m a) :
    (∃ fn L, Rest e m a 34 e.state fn L) ∨
    ∃ u v L, Seg e.base e.sha (ret e) e.state v L ∧ GoodB e m a L ∧ L.length ≤ 25 ∧ AtSetup e m a u v := by
  obtain ⟨u, v, L, sv, cv, ho, mv, rv, lv, ev, ce⟩ := pre_all (ret := ret e) he A
  have G0 : GoodB e m a ((enterTrace e.base 2496 e.state.sp 192 ++ headTr e.base e.state) ++ L) :=
    ((good_enter A).append (good_head he A)).append (good_chk he A ev)
  have l0 : ((enterTrace e.base 2496 e.state.sp 192 ++ headTr e.base e.state) ++ L).length ≤ 25 := by
    simp only [List.length_append, List.length_cons, List.length_nil, enterTrace, headTr]
    omega
  rcases ce with h | h | h | ⟨h0, h1, hc, pc⟩
  · obtain ⟨fn, L', R⟩ := refusals he A cv mv (Or.inl h)
    exact Or.inl ⟨fn, _, ⟨sv.walk R.walk, G0.append R.good, by rw [List.length_append]; have := R.len; omega,
      R.back, R.res, R.kept⟩⟩
  · obtain ⟨fn, L', R⟩ := refusals he A cv mv (Or.inr (Or.inl h))
    exact Or.inl ⟨fn, _, ⟨sv.walk R.walk, G0.append R.good, by rw [List.length_append]; have := R.len; omega,
      R.back, R.res, R.kept⟩⟩
  · obtain ⟨fn, L', R⟩ := refusals he A cv mv (Or.inr (Or.inr h))
    exact Or.inl ⟨fn, _, ⟨sv.walk R.walk, G0.append R.good, by rw [List.length_append]; have := R.len; omega,
      R.back, R.res, R.kept⟩⟩
  · have i0 : index m a ≠ 0 := fun h => h0 ((gW_zero he A).mpr h)
    have i1 : index m a ≠ 1 := fun h => h1 ((gW_one he A).mpr h)
    rw [cc_iff he A] at hc
    exact Or.inr ⟨u, v, _, sv, G0, l0, ⟨cv, ho, mv, rv, pc, by omega, of_decide_eq_false hc⟩⟩

end

end Ssz.ARM64.ssz_build_proof
