import SszProofs.ARM64.ssz_decode_value.DoneEq
import SszProofs.Reference.DecodePadding

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.Reference (DState)
open Ssz.Proofs.Reference.DecodePadding (resultKeep keep_of_walk)
open Ssz.Proofs.Reference.DecodeWalk (lastStore)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.constructorNameAsVariable false

/-- On an accepted walk, a value byte absent from the store list retains its input byte. -/
def KeepsUnstored (m : Bytes) (a : Args) (u : State) (st : DState) : Prop :=
  writes m a = true → ∀ p, valueRegion m a p → lastStore st.writes p.toNat = none → u.mem.read8 p = m p

/-- A decoder body result whose accepted case also tracks absent stores. -/
def DoneKeeping (e : Env) (m : Bytes) (a : Args) (bound : Bytes → Args → Nat) : Prop :=
  (∃ u evs st, DoneOk e m a bound u evs st ∧ KeepsUnstored m a u st) ∨
  (∃ u evs c, DoneErr e m a bound u evs c)

theorem DoneKeeping.done {e : Env} {m : Bytes} {a : Args} {bound : Bytes → Args → Nat}
    (d : DoneKeeping e m a bound) : Done e m a bound := by
  rcases d with ⟨u, evs, st, d, _⟩ | err
  · exact Or.inl ⟨u, evs, st, d⟩
  · exact Or.inr err

/-- The actual return keeps every value byte absent from the reference stores. -/
theorem resultKeep_of_done {e : Env} {m : Bytes} {a : Args} {bound : Bytes → Args → Nat}
    (he : entry m a) (adm : bmachine.admissible e m a) (d : DoneKeeping e m a bound)
    {f : State} {L : List Event} (actual : DWalk e.base e.sha 0 e.state f L) :
    resultKeep m a (f.readReg64 (x 0)).toNat (fun p => f.mem.read8 p) := by
  have ex : bmachine.exec e f (project e f L) := ⟨L, actual, rfl⟩
  have result := ((equalAt_of_done bound he adm d.done).2 f _ ex).1.result
  refine ⟨result, ?_⟩
  intro r hr hw
  obtain ⟨st, hst, _, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_reference m a he r hr
  apply keep_of_walk m a he hw r hr st hst
  intro p hp absent
  have walkOk : wv m a = .ok st := by unfold wv; exact hst
  rcases d with ⟨u, evs, st', success, kept⟩ | ⟨u, evs, c, failure⟩
  · have A : Adm e m a := adm
    have frameOut : ∀ p, Within (S0 e.state) 96 p → ¬Wset e (writable m a) p := by
      intro q hq hwrite
      have hs : Contract.stack e q := in_frame A (by unfold Within at hq; omega)
      rcases hwrite with ext | ⟨_, different⟩
      · exact (A.stackApart q hs).2.2 ext
      · exact different hq
    have frameRd : ∀ k, k < 96 → e.state.mem.canRead (S0 e.state + BitVec.ofNat 64 k) 1 = true :=
      fun k hk => (A.stackPerm _ (frame_k A (by omega))).1
    have align : (S0 e.state).toNat % 16 = 0 := by
      have h1 := A.spAligned
      have h2 := Nat.le_trans stack192 A.stackRoom
      unfold S0
      bv_omega
    obtain ⟨fin, tailSeg, fmem, _, _, _, _, _⟩ :=
      tail_ok success.ctx success.pc (by decide) rfl frameOut frameRd align
    have entered := (enter (ret := ret e) (W := Wset e (writable m a)) (ready A)).1
    have walk := entered.walk (success.seg.walk tailSeg)
    obtain ⟨same, _⟩ := actual.unique walk.1
    have stEq := Except.ok.inj (success.walk.symm.trans walkOk)
    rw [same, fmem]
    exact kept hw p hp (stEq.symm ▸ absent)
  · rw [failure.walk] at walkOk
    cases walkOk

end Ssz.ARM64.ssz_decode_value
