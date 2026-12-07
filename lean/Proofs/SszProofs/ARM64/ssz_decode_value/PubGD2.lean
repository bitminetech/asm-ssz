import SszProofs.ARM64.ssz_decode_value.PubGD1

/-!
Public trace, group D: the BL of a self call for two runs.

- `self_call_d`: `self_call` with the callee's walk (`self_call_of_d`).
- `call_pair`: both runs at the BL of a self call with the same slot `(t, sc)` and the same cursor
  state `st'`: the two segments over the call (the BL and the callee) have `SameEv` events, and each
  run has its `CallOut`. The callee entry pair is a `Pr` (`child_pr`), so the induction hypothesis
  `IHypP` gives the rest of both callee runs; the single run call segment is that callee run
  (`DWalk.unique`).
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsU64 SlotRef)
open Ssz.Reference (DState decWalk)
open Ssz.Proofs.Reference.CallSite.DecodeChild (childArgs ChildSetup TopCall)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- `self_call` with the callee's walk. -/
theorem self_call_d (en : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    {u : State} {evs : List Event} {o : Nat} {off : BitVec 64} {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bl off)) (tgt : u.pc + off = e.base + BitVec.ofNat 64 5200)
    (x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (x2 : u.readReg64 (.gpr 2#5) = S0 e.state + 96#64)
    (x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (wp : u.mem.read64 (S0 e.state + 96#64) = BitVec.ofNat 64 t.p)
    (wb : u.mem.read64 (S0 e.state + 96#64 + 8#64) = BitVec.ofNat 64 t.b)
    (wf : u.mem.read64 (S0 e.state + 96#64 + 16#64) = BitVec.ofNat 64 t.form)
    (ws : u.mem.read64 (S0 e.state + 96#64 + 24#64) = BitVec.ofNat 64 sc)
    (tp : t.p < 2 ^ 64) (tb : t.b < 2 ^ 64) (tf : t.form < 2 ^ 64) (tsc : sc < 2 ^ 64)
    (cur : CurAt m a u st') (hpos : st'.pos < 2 ^ 64) (hnext : st'.next < 2 ^ 64)
    (h : TopCall m a j t sc st') :
    ∃ f evs', CallOut e m a o u f (mkEvent e.sha (.bl off) u :: evs') (kid m a j t sc st') ∧
      DWalk e.base e.sha 0 ((program e.base e.sha).evalInst (.bl off) u) f evs' := by
  have hs := child_setup he A core wp wb wf ws tp tb tf tsc cur hpos hnext
  obtain ⟨room, ent, res, Crd, Cwr⟩ := child_pkg cs he hs h
  refine self_call_of_d en he A ih core pc ho code tgt x0 x1 x2 x3 cur
    ⟨room, ent, fun status m'' hr => ?_, Crd, Cwr, child_rank (t := t) (room := room) he hs rfl h⟩ h
  have hb := res status m'' hr
  revert hb
  cases kid m a j t sc st' with
  | error c => exact id
  | ok st'' =>
    intro hb
    obtain ⟨h1, h2, h3, h4⟩ := hb
    exact ⟨h1, h2, by rw [h3.2, Nat.mod_eq_of_lt h3.1], h4⟩

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- **The BL of a self call, two runs.** -/
theorem call_pair (EQ : bspec.Equal .arm64 stB bmachine) (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a)
    {u₁ u₂ : State} {evs₁ evs₂ : List Event} {o : Nat} {off : BitVec 64} {j : Nat} {t : SlotRef} {sc : Nat}
    {st' : DState}
    (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 o) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bl off))
    (tgt₁ : u₁.pc + off = e₁.base + BitVec.ofNat 64 5200) (tgt₂ : u₂.pc + off = e₂.base + BitVec.ofNat 64 5200)
    (x0₁ : u₁.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1₁ : u₁.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m₁ a).nodeAddr j))
    (x2₁ : u₁.readReg64 (.gpr 2#5) = S0 e₁.state + 96#64)
    (x3₁ : u₁.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (wp₁ : u₁.mem.read64 (S0 e₁.state + 96#64) = BitVec.ofNat 64 t.p)
    (wb₁ : u₁.mem.read64 (S0 e₁.state + 96#64 + 8#64) = BitVec.ofNat 64 t.b)
    (wf₁ : u₁.mem.read64 (S0 e₁.state + 96#64 + 16#64) = BitVec.ofNat 64 t.form)
    (ws₁ : u₁.mem.read64 (S0 e₁.state + 96#64 + 24#64) = BitVec.ofNat 64 sc)
    (x0₂ : u₂.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1₂ : u₂.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m₂ a).nodeAddr j))
    (x2₂ : u₂.readReg64 (.gpr 2#5) = S0 e₂.state + 96#64)
    (x3₂ : u₂.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (wp₂ : u₂.mem.read64 (S0 e₂.state + 96#64) = BitVec.ofNat 64 t.p)
    (wb₂ : u₂.mem.read64 (S0 e₂.state + 96#64 + 8#64) = BitVec.ofNat 64 t.b)
    (wf₂ : u₂.mem.read64 (S0 e₂.state + 96#64 + 16#64) = BitVec.ofNat 64 t.form)
    (ws₂ : u₂.mem.read64 (S0 e₂.state + 96#64 + 24#64) = BitVec.ofNat 64 sc)
    (tp : t.p < 2 ^ 64) (tb : t.b < 2 ^ 64) (tf : t.form < 2 ^ 64) (tsc : sc < 2 ^ 64)
    (cur₁ : CurAt m₁ a u₁ st') (cur₂ : CurAt m₂ a u₂ st') (hpos : st'.pos < 2 ^ 64) (hnext : st'.next < 2 ^ 64)
    (h₁ : TopCall m₁ a j t sc st') (h₂ : TopCall m₂ a j t sc st') :
    ∃ f₁ f₂ evs₁' evs₂', Two e₁ e₂ u₁ f₁ u₂ f₂ ∧
      CallOut e₁ m₁ a o u₁ f₁ (mkEvent e₁.sha (.bl off) u₁ :: evs₁') (kid m₁ a j t sc st') ∧
      CallOut e₂ m₂ a o u₂ f₂ (mkEvent e₂.sha (.bl off) u₂ :: evs₂') (kid m₂ a j t sc st') := by
  have ih₁ : IHyp stB m₁ a := fun e' m' a' _ ent adm => equal_at EQ ent adm
  have ih₂ : IHyp stB m₂ a := fun e' m' a' _ ent adm => equal_at EQ ent adm
  obtain ⟨f₁, evs₁', co₁, cw₁⟩ := self_call_d errNZ callStores pr.he₁ pr.A₁ ih₁ core₁ pc₁ ho code tgt₁ x0₁ x1₁ x2₁ x3₁
    wp₁ wb₁ wf₁ ws₁ tp tb tf tsc cur₁ hpos hnext h₁
  obtain ⟨f₂, evs₂', co₂, cw₂⟩ := self_call_d errNZ callStores pr.he₂ pr.A₂ ih₂ core₂ pc₂ ho code tgt₂ x0₂ x1₂ x2₂ x3₂
    wp₂ wb₂ wf₂ ws₂ tp tb tf tsc cur₂ hpos hnext h₂
  -- the callee entry pair
  have hS : S0 e₂.state = S0 e₁.state := by unfold S0; rw [pr.sp]
  have hs₁ := child_setup pr.he₁ pr.A₁ core₁ wp₁ wb₁ wf₁ ws₁ tp tb tf tsc cur₁ hpos hnext
  have hs₂ := child_setup pr.he₂ pr.A₂ core₂ wp₂ wb₂ wf₂ ws₂ tp tb tf tsc cur₂ hpos hnext
  rw [hS] at hs₂
  obtain ⟨room, ent, res, Crd, Cwr⟩ := child_pkg callStores pr.he₁ hs₁ h₁
  have hlt := child_rank (t := t) (room := room) pr.he₁ hs₁ rfl h₁
  have hj : j < (D m₁ a).nodesCount :=
    (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk pr.he₁ h₁).1.1.1.1
  have hBc : 192 + levelStack (fun q => u₁.mem.read8 q)
      (childArgs m₁ a j (S0 e₁.state + 96#64).toNat room) ≤ levelStack m₁ a := by
    rw [levelStack_eq, levelStack_eq]
    have := Nat.mul_le_mul_right 192 hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have x2₁' : u₁.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (S0 e₁.state + 96#64).toNat := by
    rw [x2₁, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have x2₂' : u₂.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (S0 e₁.state + 96#64).toNat := by
    rw [x2₂, hS, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have pc' := child_pr pr core₁ core₂ tgt₁ x0₁ x1₁ x2₁' x3₁ tgt₂ x0₂ x1₂ x2₂' x3₂ rfl hj hBc Crd Cwr hs₁ hs₂ h₁ ent
  obtain ⟨g₁, g₂, L₁, L₂, W₁, W₂, hsame⟩ := ihp _ _ _ _ _ (by omega) pc'
  obtain ⟨-, e1⟩ := cw₁.unique W₁.1
  obtain ⟨-, e2⟩ := cw₂.unique W₂.1
  have usp₁ : u₁.sp = S0 e₁.state := by rw [core₁.ctx.sp, sp_T0]
  have usp₂ : u₂.sp = S0 e₂.state := by rw [core₂.ctx.sp, sp_T0]
  have ne₁ : u₁.pc + off ≠ e₁.sha := by
    rw [tgt₁]; exact Ssz.ARM64.MerkleRec.local_ne_sha (by have ts : textBytes = 10480 := rfl; omega) pr.A₁.placed
  have hbl : mkEvent e₁.sha (.bl off) u₁ = mkEvent e₂.sha (.bl off) u₂ := by
    rw [← pr.sha]
    exact Ssz.ARM64.MerkleRec.mkEvent_bl_congr (by rw [pc₁, pc₂, pr.base]) (by rw [usp₁, usp₂, hS]) ne₁
  refine ⟨f₁, f₂, evs₁', evs₂', ⟨_, _, co₁.seg, co₂.seg, congrArg₂ List.cons hbl ?_⟩, co₁, co₂⟩
  rw [e1, e2]
  exact hsame

end

end Ssz.ARM64.ssz_decode_value.Pub
