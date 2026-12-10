import SszProofs.ARM64.ssz_decode_value.PubGB0
import SszProofs.ARM64.ssz_decode_value.PubRChild
import SszProofs.ARM64.ssz_decode_value.Equal
import SszProofs.ARM64.ssz_decode_value.PathF47J

/-!
Public trace, group F (container: pass 1, span checks, bodies): the tools.

Everything is in the namespace `Ssz.ARM64.ssz_decode_value.Pub.PF` (no clash with the other groups).

- `Acc e m a u₀ evs₀ u L`: `Core` at `u` with the events `evs₀ ++ L`, and the segment `u₀ → u` with the
  events `L` (`Acc.ext` is `Core.ext` that keeps the segment). The block lemmas of group F are stated with
  their events written out; the pair lemmas then compare the two runs' lists.
- `ErrOut`, `done_err_ev`, `done_here_ev`: the refusal ends (`DoneErrN` at 8460).
- `AtOut`: the end at 7052.
- `err_pair`, `ok_pair`: the pair endings (`tail_err_n`, `J288P`).
- the reference side of run 2: `fsl_same`, `fa_same`, `fv_same`, `kid_same`.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub.PF

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Reference (DState decStep decFinish nodeRec fieldRecs fieldVariable)
open Ssz.Proofs.Reference.CallSite.DecodeChild (childFuel TopCall)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## Segments with their events -/

section
variable {e : Env} {m : Bytes} {a : Args}

/-- `Core` at `u` after the events `evs₀ ++ L`, and the segment from `u₀` with the events `L`. -/
structure Acc (e : Env) (m : Bytes) (a : Args) (u₀ : State) (evs₀ : List Event) (u : State) (L : List Event) : Prop where
  core : Core e m a u (evs₀ ++ L)
  seg : Seg e.base e.sha (ret e) u₀ u L

theorem Acc.start {u : State} {evs : List Event} (core : Core e m a u evs) : Acc e m a u evs u [] :=
  ⟨by rw [List.append_nil]; exact core, Seg.nil u⟩

theorem Acc.of_eq {u₀ u : State} {evs₀ L L' : List Event} (h : L = L') (c : Acc e m a u₀ evs₀ u L) :
    Acc e m a u₀ evs₀ u L' := by subst h; exact c

theorem Acc.ext {u₀ u v : State} {evs₀ L evs' : List Event} (h : Acc e m a u₀ evs₀ u L)
    (sg : Seg e.base e.sha (ret e) u v evs') (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs')
    (r : ∀ j : BitVec 5, j = 19#5 ∨ j = 20#5 ∨ j = 21#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (fr : ∀ p, Within (S0 e.state + 128#64) 32 p → v.mem.read8 p = u.mem.read8 p) :
    Acc e m a u₀ evs₀ v (L ++ evs') :=
  ⟨by rw [← List.append_assoc]; exact h.core.ext sg c g r fr, h.seg.trans sg⟩

theorem Acc.ctx {u₀ u : State} {evs₀ L : List Event} (h : Acc e m a u₀ evs₀ u L) :
    Ctx e.base e.sha (T0 e) F18 (WS e m a) u := h.core.ctx
theorem Acc.x19 {u₀ u : State} {evs₀ L : List Event} (h : Acc e m a u₀ evs₀ u L) :
    u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx := h.core.x19
theorem Acc.x20 {u₀ u : State} {evs₀ L : List Event} (h : Acc e m a u₀ evs₀ u L) :
    u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 a.node := h.core.x20
theorem Acc.x21 {u₀ u : State} {evs₀ L : List Event} (h : Acc e m a u₀ evs₀ u L) :
    u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := h.core.x21

theorem Acc.reg {u₀ u v : State} {evs₀ L evs' : List Event} {o : Nat} {rd : BitVec 5} {val : BitVec 64}
    (h : Acc e m a u₀ evs₀ u L) (sg : Seg e.base e.sha (ret e) u v evs')
    (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs')
    (r : RegOut e.base o u v rd val) (hrd : rd ≠ 19#5 ∧ rd ≠ 20#5 ∧ rd ≠ 21#5 := by decide) :
    Acc e m a u₀ evs₀ v (L ++ evs') :=
  h.ext sg c g (fun j hj => r.other _ (by
    rcases hj with rfl | rfl | rfl
    · exact fun h => hrd.1 h.symm
    · exact fun h => hrd.2.1 h.symm
    · exact fun h => hrd.2.2 h.symm)) (fun p _ => by rw [r.mem])

theorem Acc.flag {u₀ u v : State} {evs₀ L evs' : List Event} {o : Nat} {ps : PState}
    (h : Acc e m a u₀ evs₀ u L) (sg : Seg e.base e.sha (ret e) u v evs')
    (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs')
    (r : FlagOut e.base o u v ps) : Acc e m a u₀ evs₀ v (L ++ evs') :=
  h.ext sg c g (fun j _ => r.regs j) (fun p _ => by rw [r.mem])

theorem Acc.jump {u₀ u v : State} {evs₀ L evs' : List Event} {d : Nat}
    (h : Acc e m a u₀ evs₀ u L) (sg : Seg e.base e.sha (ret e) u v evs')
    (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs')
    (r : JumpOut e.base d u v) : Acc e m a u₀ evs₀ v (L ++ evs') :=
  h.ext sg c g (fun j _ => r.regs j) (fun p _ => by rw [r.mem])

end

/-! ## The ends -/

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A refusal at 8460 reached by a segment with the events `L` from `u₀`. -/
def ErrOut (e : Env) (m : Bytes) (a : Args) (u₀ : State) (evs₀ L : List Event) (c : Nat) : Prop :=
  ∃ v, Seg e.base e.sha (ret e) u₀ v L ∧ DoneErrN e m a v (evs₀ ++ L) c

/-- The state at 8300 with the walk state `st`, reached by a segment with the events `L` from `u₀`. -/
def AtOut (e : Env) (m : Bytes) (a : Args) (u₀ : State) (evs₀ L : List Event) (st : DState) : Prop :=
  ∃ v, Seg e.base e.sha (ret e) u₀ v L ∧ At288 e m a v (evs₀ ++ L) st

/-- A refusal exit of the table (`pev o`, `pev (o + 4)`). -/
theorem done_err_ev {u₀ u : State} {evs₀ L : List Event} {o c : Nat} (A : Adm e m a)
    (core : Acc e m a u₀ evs₀ u L) (pc : u.pc = e.base + BitVec.ofNat 64 o) (hr : (o, c) ∈ refusals)
    (hw : wv m a = .error c) :
    ErrOut e m a u₀ evs₀ (L ++ [pev e.base o (T0 e).sp, pev e.base (o + 4) (T0 e).sp]) c := by
  obtain ⟨v, sg, cv, pv, mv, x0v, rv⟩ := refuse (ret := ret e) hr core.ctx pc rfl
  have core' : Core e m a v ((evs₀ ++ L) ++ [pev e.base o (T0 e).sp, pev e.base (o + 4) (T0 e).sp]) :=
    { seg := core.core.seg.trans sg, ctx := cv, good := core.core.good.append (good_pev2 A o (o + 4)),
      x19 := by rw [rv _ (by decide)]; exact core.x19, x20 := by rw [rv _ (by decide)]; exact core.x20,
      x21 := by rw [rv _ (by decide)]; exact core.x21, saved := fun k hk => by rw [mv]; exact core.core.saved k hk,
      slotP := by rw [mv]; exact core.core.slotP, slotForm := by rw [mv]; exact core.core.slotForm }
  refine ⟨v, core.seg.trans sg, ?_⟩
  rw [← List.append_assoc]
  exact ⟨core'.seg, core'.ctx, pv, core'.good, hw, x0v, core'.x21, core'.saved⟩

/-- At 8460 with X0 the refusal code. -/
theorem done_here_ev {u₀ u : State} {evs₀ L : List Event} {c : Nat} (core : Acc e m a u₀ evs₀ u L)
    (pc : u.pc = e.base + BitVec.ofNat 64 8460) (h0 : (u.readReg64 (x 0)).toNat = c) (hw : wv m a = .error c) :
    ErrOut e m a u₀ evs₀ L c :=
  ⟨u, core.seg, core.core.seg, core.ctx, pc, core.core.good, hw, h0, core.x21, core.core.saved⟩

/-- The state at 7052. -/
theorem at288_ev {u₀ u : State} {evs₀ L : List Event} {st : DState} (core : Acc e m a u₀ evs₀ u L)
    (pc : u.pc = e.base + BitVec.ofNat 64 8300) (cur : CurAt m a u st) : AtOut e m a u₀ evs₀ L st :=
  ⟨u, core.seg, core.core, pc, cur⟩

end

/-! ## Pair endings -/

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem S0_eq' (p : Pr e₁ e₂ m₁ m₂ a) : S0 e₂.state = S0 e₁.state := by unfold S0; rw [p.sp]

theorem T0sp_eq (p : Pr e₁ e₂ m₁ m₂ a) : (T0 e₂).sp = (T0 e₁).sp := by
  rw [sp_T0, sp_T0, S0_eq' p]

/-- Two refusals with the same events and code: the rest of both runs. -/
theorem err_pair (p : Pr e₁ e₂ m₁ m₂ a) {u₁ u₂ : State} {evs₁ evs₂ L₁ L₂ : List Event} {c : Nat}
    (h₁ : ErrOut e₁ m₁ a u₁ evs₁ L₁ c) (h₂ : ErrOut e₂ m₂ a u₂ evs₂ L₂ c) (hL : L₂ = L₁) :
    RestTwo e₁ e₂ u₁ u₂ := by
  obtain ⟨v₁, s₁, d₁⟩ := h₁
  obtain ⟨v₂, s₂, d₂⟩ := h₂
  subst hL
  have s₂' : Seg e₂.base e₂.sha (ret e₂) u₂ v₂ L₂ := s₂
  exact (Two.of_eq s₁ s₂').rest (tail_err_n e₁ e₂ m₁ m₂ a p v₁ _ v₂ _ c d₁ d₂)

/-- Two states at 8300 with the same events: the rest of both runs (`J288P`). -/
theorem ok_pair (p : Pr e₁ e₂ m₁ m₂ a) (j288 : J288P e₁ e₂ m₁ m₂ a) {u₁ u₂ : State} {evs₁ evs₂ L₁ L₂ : List Event}
    {st : DState}
    (hstep : decStep (D m₁ a) m₁ (kid m₁ a) (endAddr m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (scope m₁ a)
      (st0 m₁ a) = decFinish (slotRef m₁ a) (.ok st))
    (h₁ : AtOut e₁ m₁ a u₁ evs₁ L₁ st) (h₂ : AtOut e₂ m₂ a u₂ evs₂ L₂ st) (hL : L₂ = L₁) :
    RestTwo e₁ e₂ u₁ u₂ := by
  obtain ⟨v₁, s₁, d₁⟩ := h₁
  obtain ⟨v₂, s₂, d₂⟩ := h₂
  subst hL
  have s₂' : Seg e₂.base e₂.sha (ret e₂) u₂ v₂ L₂ := s₂
  exact (Two.of_eq s₁ s₂').rest (j288 v₁ _ v₂ _ st hstep d₁ d₂)

end

/-! ## The reference side of run 2 -/

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem agreeOn_pr (p : Pr e₁ e₂ m₁ m₂ a) :
    Ssz.Proofs.Reference.Frame.AgreeOn (DecRdN m₁ a) m₁ m₂ := fun q hq => (p.ag q hq).symm

theorem descSame_pr (p : Pr e₁ e₂ m₁ m₂ a) :
    Ssz.Proofs.Reference.Frame.DescSame (D m₁ a) (D m₂ a) :=
  (nums_frame_narrow p.he₁
    (agreeOn_pr p)).1

theorem fsl_same (p : Pr e₁ e₂ m₁ m₂ a) (hc : (nd m₁ a).kind = Ssz.Layout.kindContainer) :
    fsl m₂ a = fsl m₁ a := by
  have hS := descSame_pr p
  have rc := refAgree_of_pr p
  unfold fsl fieldRecs
  rw [rc.nd]
  apply List.map_congr_left
  intro k hk
  have hcount := fcount p.he₁ hc
  have hk' : (nd m₁ a).element + k < (D m₁ a).fieldsCount := by
    have := List.mem_range.mp hk
    omega
  have hk'' : (nd m₁ a).element + k < (D m₂ a).fieldsCount := by rw [hS.fieldsCount]; exact hk'
  have hf := hS.field ((nd m₁ a).element + k)
  unfold Ssz.Layout.Descriptor.field? at hf
  rw [if_pos hk', if_pos hk''] at hf
  exact Option.some.inj hf

theorem fa_same (p : Pr e₁ e₂ m₁ m₂ a) (k : Nat) : fa m₂ a k = fa m₁ a k := by
  have hS := descSame_pr p
  have rc := refAgree_of_pr p
  unfold fa
  rw [rc.nd, Ssz.Proofs.Reference.Frame.fieldAddr_same hS]

theorem fv_same (p : Pr e₁ e₂ m₁ m₂ a) (hc : (nd m₁ a).kind = Ssz.Layout.kindContainer)
    (k : Nat) : fv m₂ a k = fv m₁ a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold fv
    rw [ih, fa_same p k, fsl_same p hc]

theorem nodeAddr_same' (p : Pr e₁ e₂ m₁ m₂ a) (j : Nat) : (D m₂ a).nodeAddr j = (D m₁ a).nodeAddr j :=
  Ssz.Proofs.Reference.Frame.nodeAddr_same (descSame_pr p) j

/-- The walk of a child call is the same in both runs. -/
theorem kid_same (p : Pr e₁ e₂ m₁ m₂ a) {j : Nat} {t : Ssz.Layout.SlotRef} {sc : Nat} {st' : DState}
    (h : TopCall m₁ a j t sc st') : kid m₂ a j t sc st' = kid m₁ a j t sc st' := by
  have hS := descSame_pr p
  have rc := refAgree_of_pr p
  have ha := agreeOn_pr p
  obtain ⟨hco, -⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk p.he₁ h
  unfold kid
  rw [rc.endA, show childFuel (D m₂ a) = childFuel (D m₁ a) by
    unfold childFuel; rw [hS.nodesCount]]
  exact Ssz.Proofs.Reference.DecodeAgree.walk_agree_of_valid (m := m₁) (m' := m₂) (d := a.desc)
    (e := endAddr m₁ a) (pos0 := pos m₁ a) p.he₁.1.1
    (fun q hq => ha q (Or.inl hq))
    (fun q hq => ha q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq)))))) hco

end

/-! ## The single-run induction hypothesis -/

theorem ihyp_of_equalB (m : Bytes) (a : Args) : IHyp stB m a :=
  fun e' m' a' _ he' adm' => equalB e' m' a' he' adm'

end Ssz.ARM64.ssz_decode_value.Pub.PF
