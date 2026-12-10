import SszProofs.ARM64.ssz_encode_value.Done

/-!
`equalAt_of_done`: `EqualAt` of the induction contract `bspec` at an admissible entry
from `Done` at label 90: ENTER (0 to 24), the body, label 90, LEAVE and RET. The ENTER
and LEAVE events touch only the frame, which is in the stack grant.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.EncodeValue
open Ssz.ARM64.ssz_value_level (Ctx pev)
open Ssz.Layout (HoldsU64 HoldsBytes)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

abbrev Adm (e : Env) (m : Bytes) (a : Args) : Prop :=
  Admissible 4880 (argList a) (levelStack m a) (readable m a) (writable m a) e m

theorem in_frame (A : Adm e m a) (he : entry m a) {p : BitVec 64} (h : (p - S0 e.state).toNat < 144) :
    Contract.stack e p := by
  have h1 := stack144 he
  have h2 := A.stackRoom
  unfold Contract.stack; rw [A.stackBytes]
  unfold S0 at h
  bv_omega

theorem frame_k (A : Adm e m a) (he : entry m a) {k : Nat} (hk : k < 144) :
    Contract.stack e (e.state.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 k) := by
  apply in_frame A he
  have : e.state.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 k - S0 e.state = BitVec.ofNat 64 k := by
    unfold S0; bv_omega
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk

theorem within_frame (A : Adm e m a) (he : entry m a) {c : Nat} (hc : c + 8 ≤ 144) {p : BitVec 64}
    (h : Within (S0 e.state + BitVec.ofNat 64 c) 8 p) : Contract.stack e p := by
  apply in_frame A he
  unfold Within at h
  have : p - (S0 e.state + BitVec.ofNat 64 c) = p - S0 e.state - BitVec.ofNat 64 c := by bv_omega
  rw [this] at h
  bv_omega

theorem ready (A : Adm e m a) (he : entry m a) : EnterReady e.base e.sha 4880 144 e.state :=
  ⟨A.linked, A.running, A.pc, A.spAligned, by decide, by decide, Nat.le_trans (stack144 he) A.stackRoom,
    fun k hk => (A.stackPerm _ (frame_k A he (by omega))).2⟩

theorem low0 (A : Adm e m a) (he : entry m a) : (e.state.sp - S0 e.state).toNat ≤ levelStack m a := by
  have h1 := stack144 he
  have h2 := A.stackRoom
  have : e.state.sp - S0 e.state = BitVec.ofNat 64 144 := by unfold S0; bv_omega
  rw [this]; exact h1

theorem good_enter (A : Adm e m a) (he : entry m a) :
    Good e (readable m a) (writable m a) ["ssz_encode_value"] (levelStack m a)
      (enterTrace e.base 4880 e.state.sp 144) := by
  apply good_of_own
  have fr : ∀ c, c + 16 ≤ 96 → ∀ p, Within (S0 e.state + BitVec.ofNat 64 c) 8 p ∨
      Within (S0 e.state + BitVec.ofNat 64 c + 8#64) 8 p → Contract.stack e p := by
    intro c hc p hp
    rcases hp with hp | hp
    · exact within_frame A he (by omega) hp
    · have : S0 e.state + BitVec.ofNat 64 c + 8#64 = S0 e.state + BitVec.ofNat 64 (c + 8) := by bv_omega
      rw [this] at hp; exact within_frame A he (by omega) hp
  have l0 := low0 A he
  simp only [enterTrace, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨ownOk_pairEvent (by rw [BitVec.sub_self]; exact Nat.zero_le _) (fun p hp => Or.inl (fr 0 (by omega) p ?_)),
    ownOk_plainEvent l0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hp
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 16 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 32 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 48 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 64 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 80 (by omega) p hp)

theorem good_leave (A : Adm e m a) (he : entry m a) :
    Good e (readable m a) (writable m a) ["ssz_encode_value"] (levelStack m a)
      (leaveTrace e.base 5828 (S0 e.state) 144) := by
  apply good_of_own
  have fr : ∀ c, c + 16 ≤ 96 → ∀ p, Within (S0 e.state + BitVec.ofNat 64 c) 8 p ∨
      Within (S0 e.state + BitVec.ofNat 64 c + 8#64) 8 p → Contract.stack e p := by
    intro c hc p hp
    rcases hp with hp | hp
    · exact within_frame A he (by omega) hp
    · have : S0 e.state + BitVec.ofNat 64 c + 8#64 = S0 e.state + BitVec.ofNat 64 (c + 8) := by bv_omega
      rw [this] at hp; exact within_frame A he (by omega) hp
  have l0 := low0 A he
  simp only [leaveTrace, pev, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ownOk_plainEvent ?_⟩
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 80 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 64 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 48 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 32 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 16 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 0 (by omega) p (by simpa using hp))
  · have : e.state.sp - (S0 e.state + BitVec.ofNat 64 144) = 0#64 := by unfold S0; bv_omega
    rw [this]; exact Nat.zero_le _

theorem good_tail (A : Adm e m a) (he : entry m a) :
    Good e (readable m a) (writable m a) ["ssz_encode_value"] (levelStack m a)
      (pev e.base 5808 (S0 e.state) :: pev e.base 5812 (S0 e.state) :: leaveTrace e.base 5828 (S0 e.state) 144) := by
  have flags : Good e (readable m a) (writable m a) ["ssz_encode_value"] (levelStack m a)
      [pev e.base 5808 (S0 e.state), pev e.base 5812 (S0 e.state)] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ownOk_plainEvent (low0 A he), ownOk_plainEvent (low0 A he)⟩
  exact flags.append (good_leave A he)

theorem walk_eq (he : EntryK m a) :
    Ssz.Reference.encodeWalk (D m a) m (nodeIndex m a) (slotRef m a) = wb m a := by
  unfold Ssz.Reference.encodeWalk
  rw [Ssz.Proofs.Reference.CallSite.EncodeChild.valueFuel_eq]; rfl

/-- `EqualAt` of the induction contract from the state at label 90. -/
theorem equalAt_of_done (he : EntryK m a) (adm : bmachine.admissible e m a)
    (d : ∃ u evs, Done e m a u evs) : EqualAt bspec stepBound bmachine e m a := by
  have A : Adm e m a := adm
  obtain ⟨u, evs, D⟩ := d
  have frameOut : ∀ p, Within (S0 e.state) 96 p → ¬Wset e (writable m a) p := by
    intro p hp hw
    have hs : Contract.stack e p := in_frame A he (by unfold Within at hp; omega)
    rcases hw with hw | ⟨_, hn⟩
    · exact (A.stackApart p hs).2.2 hw
    · exact hn hp
  have frameRd : ∀ k, k < 96 → e.state.mem.canRead (S0 e.state + BitVec.ofNat 64 k) 1 = true :=
    fun k hk => (A.stackPerm _ (frame_k A he (by omega))).1
  have al : (S0 e.state).toNat % 16 = 0 := by
    have h1 := A.spAligned; have h2 := Nat.le_trans (stack144 he.entry) A.stackRoom
    unfold S0; bv_omega
  obtain ⟨fin, tw, fmem, fsp, fpc, fregs, f18, f0⟩ := tail D.ctx D.pc (by decide) rfl frameOut frameRd al
  have seg0 := (enter (ret := ret e) (W := Wset e (writable m a)) (ready A he)).1
  have walk := seg0.walk (D.seg.walk tw)
  generalize hT : enterTrace e.base 4880 e.state.sp 144 ++
    (evs ++ pev e.base 5808 (S0 e.state) :: pev e.base 5812 (S0 e.state) :: leaveTrace e.base 5828 (S0 e.state) 144) = T at walk
  have gT : Good e (readable m a) (writable m a) ["ssz_encode_value"] (levelStack m a) T := by
    rw [← hT]; exact (good_enter A he).append (D.good.append (good_tail A he))
  have hlen : T.length ≤ stepBound m a := by
    have := D.len
    rw [← hT]; simp [enterTrace, leaveTrace]; omega
  refine ⟨⟨fin, project e fin T, T, walk.1, rfl⟩, fun f run ex => ?_⟩
  obtain ⟨rfl, rfl⟩ := exec_unique ex walk
  refine ⟨?_, fpc, fsp, fun k h1 h2 => fregs k h1 (by omega), f18⟩
  refine ⟨?_, gT.wr, gT.rd, ?_, fun h => absurd ?_ h, gT.cl, stackUse_le gT.st, hlen⟩
  · show spec.result m a (project e f T).status (project e f T).after
    rw [Ssz.Proofs.Reference.EncodeComposes.encodeValue_iff_walk m a he, walkC_eq he]
    have hs : (project e f T).status = 0 := by
      show (f.readReg64 (x 0)).toNat = 0; rw [f0]; rfl
    have ha : (project e f T).after = fun p => u.mem.read8 p := by
      show (fun p => f.mem.read8 p) = _; rw [fmem]
    rw [hs, ha]
    exact ⟨rfl, D.cur, D.out⟩
  · intro p nw ns
    show f.mem.read8 p = m p
    rw [fmem, D.ctx.same p (fun hw => by
      rcases hw with hw | ⟨hs, _⟩
      · exact nw hw
      · exact ns hs)]
    rw [(enter_regs e.state 144).2.2.2.2.2, enter_outside _ _ _ _ (fun hp => ns (in_frame A he (by
      unfold Within at hp; unfold S0; omega))), A.memory]
  · show (f.readReg64 (x 0)).toNat = 0; rw [f0]; rfl

end

end Ssz.ARM64.ssz_encode_value
