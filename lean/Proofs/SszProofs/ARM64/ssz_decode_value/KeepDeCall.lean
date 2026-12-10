import SszProofs.ARM64.ssz_decode_value.KeepSelfCall
import SszProofs.ARM64.ssz_decode_value.SelfCall3

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At SlotRef)
open Ssz.Reference (DState)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem de_call_keeping (en : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a) (keep : KeepIH m a)
    {u : State} {evs : List Event} (core : Core e m a u evs) {o : Nat} {rp rb rs rn : BitVec 5} {f : BitVec 16}
    (dc : DeCode o rp rb f rs rn) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o) (ho' : Plain (o + 36))
    {off : BitVec 64} (cbl : instrAt (o + 36) = some (.bl off))
    (hd : BitVec.ofNat 64 (o + 36) + off = BitVec.ofNat 64 6448)
    (hs17 : rs ≠ 17#5) (hn0 : rn ≠ 0#5) (hn17 : rn ≠ 17#5)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (vp : u.readReg64 (.gpr rp) = BitVec.ofNat 64 t.p) (vb : u.readReg64 (.gpr rb) = BitVec.ofNat 64 t.b)
    (vf : f.zeroExtend 64 = BitVec.ofNat 64 t.form) (vs : u.readReg64 (.gpr rs) = BitVec.ofNat 64 sc)
    (vn : u.readReg64 (.gpr rn) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (cur : CurAt m a u st') (si : StoresIn m a st')
    (h : TopCall m a j t sc st') (before : KeepsUnstored m a u st') :
    ∃ g evs', Core e m a g (evs ++ evs') ∧ g.pc = e.base + BitVec.ofNat 64 (o + 40) ∧
      evs'.length ≤ 10 + 2 ^ (72 * rank m a) ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      (∀ p, Within (S0 e.state + 128#64) 64 p → g.mem.read8 p = u.mem.read8 p) ∧
      (match kid m a j t sc st' with
        | .error c => (g.readReg64 (x 0)).toNat = c ∧ c ≠ 0
        | .ok st'' => g.readReg64 (x 0) = 0#64 ∧ CurAt m a g st'' ∧ StoresIn m a st'' ∧ KeepsUnstored m a g st'') := by
  obtain ⟨v, evs1, cv, hl1, pcv, x0v, x1v, x2v, x3v, wpv, wbv, wfv, wsv, kv, mv⟩ :=
    de_setup A core dc pc ho ho' hs17 hn0 hn17
  have slotSt : ∀ q, Within (S0 e.state + 96#64) 32 q → Contract.stack e q := fun q hq =>
    in_frame A (by unfold Within at hq; unfold S0 at hq ⊢; bv_omega)
  have curv : CurAt m a v st' := curAt_keep he A cur si (fun q hq => mv q (fun hw => hq (slotSt q hw)))
  have tgt : v.pc + off = e.base + BitVec.ofNat 64 6448 := by rw [pcv, BitVec.add_assoc, hd]
  have keepv : KeepsUnstored m a v st' := before.outside he A (fun q ns _ => mv q (fun h => ns (slotSt q h)))
  obtain ⟨g, evs', co, preserved⟩ := self_call_any_keeping en cs he A ih keep cv pcv ho' cbl tgt (by rw [x0v, core.x19]) (by rw [x1v, vn]) x2v
    (by rw [x3v, core.x21]) (by rw [wpv, vp]) (by rw [wbv, vb]) (by rw [wfv, vf]) (by rw [wsv, vs])
    curv h keepv
  have kept : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h1 h2
    rw [co.kept j (Or.inr ⟨h1, h2⟩)]
    apply kv j <;> intro hj <;> subst hj <;> simp at h1
  have fr : ∀ p, Within (S0 e.state + 128#64) 64 p → g.mem.read8 p = u.mem.read8 p := by
    intro p hp
    rw [co.frame p (by unfold Within at hp ⊢; unfold S0 at hp ⊢; bv_omega)]
    exact mv p (by unfold Within at hp ⊢; bv_omega)
  refine ⟨g, evs1 ++ (mkEvent e.sha (.bl off) v :: evs'), ?_, ?_, ?_, kept, fr, ?_⟩
  · have c2 := cv.ext co.seg co.ctx co.good
      (fun j hj => by rcases hj with rfl | rfl | rfl <;> exact co.kept _ (Or.inr ⟨by decide, by decide⟩))
      (fun p hp => by rw [co.frame p (by unfold Within at hp ⊢; unfold S0 at hp ⊢; bv_omega)])
    simpa only [List.append_assoc] using c2
  · rw [co.pc, show o + 36 + 4 = o + 40 by omega]
  · have := co.len
    simp only [List.length_append, List.length_cons] at this ⊢
    omega
  · have r := co.res
    cases hk : kid m a j t sc st' with
    | error c =>
      rw [hk] at r
      exact r
    | ok st'' =>
      rw [hk] at r preserved
      exact ⟨r.1, r.2, call_storesIn he h hk si, preserved⟩

end
end Ssz.ARM64.ssz_decode_value
