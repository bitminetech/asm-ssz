import SszProofs.ARM64.ssz_decode_value.PubGF5

/-!
Public trace, group F, pass 1: the fixed field iteration for two runs (the child call is `CallPairP`),
the exit of pass 1 (label 41 with all fields done) and the loop `pass1P : J44P → J41P`.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub.PF

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass decFields decStep decFinish)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A refused call of a fixed field: the verdict of the walk is the code. -/
theorem fixErrS (A : Adm e m a) {v k : Nat} {stf st : DState} {u g : State} {evs : List Event} {c : Nat}
    (p : PS e m a v stf k st u) (hkl : k < (fsl m a).length) {f : TypeField} (hf : (fsl m a)[k]'hkl = f)
    (hfv : fieldVariable f = false) (cg : Core e m a g evs) (pcg : g.pc = e.base + BitVec.ofNat 64 6196)
    (h0 : (g.readReg64 (x 0)).toNat = c) (hc0 : c ≠ 0)
    (hR : kid m a f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩ (nodeRec (D m a) f.node).sszSize st = .error c) :
    ErrOut e m a g evs [pev e.base 6196 (T0 e).sp] c := by
  have hfv' : ¬fieldVariable f = true := by rw [hfv]; decide
  have h1 : decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take (k + 1)) stf = .error c := by
    rw [pass_succ hkl p.pass, hf, if_neg hfv', hR]
  have hw : wv m a = .error c := by
    rw [wv_fields p.hF, fields_err _ _ _ _ c (pass_err h1)]; try rfl
  exact postFixErr A cg pcg h0 hc0 hw

/-- An accepted call of a fixed field: the next record. -/
theorem fixOkS (he : entry m a) (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64)
    {v k : Nat} {stf st st'' : DState} {u w g : State} {evs : List Event} (p : PS e m a v stf k st u)
    (hkl : k < (fsl m a).length) {f : TypeField} (hf : (fsl m a)[k]'hkl = f) (hfv : fieldVariable f = false)
    (kw : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 16#5 → j ≠ 17#5 → j ≠ 24#5 → j ≠ 27#5 →
      w.readReg64 (.gpr j) = u.readReg64 (.gpr j)) (mw : w.mem = u.mem)
    (cg : Core e m a g evs) (pcg : g.pc = e.base + BitVec.ofNat 64 6196)
    (kept : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g.readReg64 (.gpr j) = w.readReg64 (.gpr j))
    (fr2 : ∀ q, Within (S0 e.state + 128#64) 64 q → g.mem.read8 q = w.mem.read8 q)
    (hR : kid m a f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩ (nodeRec (D m a) f.node).sszSize st = .ok st'')
    (h0 : g.readReg64 (x 0) = 0#64) (cur'' : CurAt m a g st'') (so'' : StoresIn m a st'') :
    ∃ f3, Acc e m a g evs f3 [pev e.base 6196 (T0 e).sp, pev e.base 6200 (T0 e).sp, pev e.base 6204 (T0 e).sp] ∧
      f3.pc = e.base + BitVec.ofNat 64 6068 ∧ PS e m a v stf (k + 1) st'' f3 := by
  have hk := p.hF.1
  have hkl2 : k < (nd m a).length := by rw [← fsl_len]; exact hkl
  have hlt := fa_lt_end he hk hkl2
  have hfv' : ¬fieldVariable f = true := by rw [hfv]; decide
  have kg : ∀ j : BitVec 5, j = 22#5 ∨ j = 25#5 ∨ j = 28#5 → g.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j hj => by
      rw [kept j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide),
        kw j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
          (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
          (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)]
  have x28g : g.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a k) := by
    rw [kg _ (Or.inr (Or.inr rfl))]; exact p.x28
  obtain ⟨f3, ac, pc3, m3, k3, x28'⟩ := postFixOk A cg pcg h0 x28g (by omega)
  obtain ⟨hpos', hpe⟩ := fix_child he p.hF hkl (by rw [hf]; exact hfv) p.pass (by rw [hf]; exact hR)
  have l : ∀ c, 160 ≤ c → c + 8 ≤ 192 →
      f3.mem.read64 (S0 e.state + BitVec.ofNat 64 c) = u.mem.read64 (S0 e.state + BitVec.ofNat 64 c) :=
    fun c h1 h2 => by
      rw [m3, ← mw]; exact read64_congr fun j hj => fr2 _ (by unfold Within; bv_omega)
  refine ⟨f3, ac, pc3, p.hF, by omega, ?_, ?_, hpe, by rw [k3 _ (by decide), kg _ (Or.inl rfl)]; exact p.x22,
    by rw [k3 _ (by decide), kg _ (Or.inr (Or.inl rfl))]; exact p.x25, ?_,
    by rw [l 184 (by omega) (by omega)]; exact p.l184,
    by rw [l 168 (by omega) (by omega)]; exact p.l168, ?_, cur''.mem_eq m3, so''⟩
  · rw [pass_succ hkl p.pass, hf, if_neg hfv', hR]
  · rw [hpos', p.pos, sum_succ _ hkl, hf]; omega
  · rw [x28', fa_succ]
  · rw [l 176 (by omega) (by omega), p.l176, fv_succ hkl, hf, if_neg (fun h => hfv' h.2)]

/-- The events of 6068 to 6076 with the exit to 6208. -/
def ev41x (base sp S : BitVec 64) : List Event :=
  [aev base 6068 sp false (S + BitVec.ofNat 64 184), pev base 6072 sp, pev base 6076 sp]

/-- 6068 with all fields done: to 6208. -/
theorem exit41S (he : entry m a) (A : Adm e m a) {v : Nat} {stf st : DState} {u : State} {evs : List Event}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 6068) (p : PS e m a v stf (nd m a).length st u) :
    ∃ w, Acc e m a u evs w (ev41x e.base (T0 e).sp (S0 e.state)) ∧ w.pc = e.base + BitVec.ofNat 64 6208 ∧
      PS e m a v stf (nd m a).length st w := by
  obtain ⟨u1, s1, c1, r1⟩ := ld_loc A core.ctx pc (by decide) i6068 rfl (by decide) (k := 184) (by omega)
  obtain ⟨u2, s2, c2, f2⟩ := step_cmp (ret := ret e) c1 r1.pc (by decide) i6072
  obtain ⟨u3, s3, c3, j3⟩ := step_bcond_taken (ret := ret e) (d := 6208) c2 f2.pc (by decide) i6076 (by decide)
    (by rw [f2.pstate, cs_iffF, r1.val, r1.other _ (by decide), p.x28, p.l184]; simp)
  have k3 : ∀ j, j ≠ 10#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [j3.regs, f2.regs, r1.other _ hj]
  have m3 : u3.mem = u.mem := by rw [j3.mem, f2.mem, r1.mem]
  have core3 := (Acc.start core).ext (s1.trans (s2.trans s3)) c3
    ((good_loc A (c := 184) (by omega) 6068 false).append ((good_pev1 A 6072).append (good_pev1 A 6076)))
    (fun j hj => k3 j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun q _ => by rw [m3])
  exact ⟨u3, Acc.of_eq (by simp [ev41x]) core3, j3.pc,
    PSx.keep he A p (fun j hj => k3 j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun q _ => by rw [m3])
      (fun q _ => by rw [m3])⟩

end

/-! ## Two runs -/

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The facts of both runs at 6208 (label 44) after all fields of pass 1, the walk state `st` (shared). -/
structure P44 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (v : Nat) (stf st : DState)
    (u₁ : State) (evs₁ : List Event) (u₂ : State) (evs₂ : List Event) : Prop where
  c₁ : Core e₁ m₁ a u₁ evs₁
  c₂ : Core e₂ m₂ a u₂ evs₂
  pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 6208
  pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 6208
  p₁ : PS e₁ m₁ a v stf (nd m₁ a).length st u₁
  p₂ : PS e₂ m₂ a v stf (nd m₂ a).length st u₂

/-- 6208 (label 44) for two runs. -/
def J44P (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop :=
  ∀ u₁ evs₁ u₂ evs₂ v stf st, P44 e₁ e₂ m₁ m₂ a v stf st u₁ evs₁ u₂ evs₂ → RestTwo e₁ e₂ u₁ u₂

/-- Pass 1 done for both runs: label 44. -/
theorem exit41P (p : Pr e₁ e₂ m₁ m₂ a) (j44 : J44P e₁ e₂ m₁ m₂ a) {v : Nat} {stf st : DState}
    {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (P : P41 e₁ e₂ m₁ m₂ a v stf (nd m₁ a).length st u₁ evs₁ u₂ evs₂)
    (h₂ : (nd m₂ a).length = (nd m₁ a).length) : RestTwo e₁ e₂ u₁ u₂ := by
  have P2 : PS e₂ m₂ a v stf (nd m₂ a).length st u₂ := by rw [h₂]; exact P.p₂
  obtain ⟨w₁, a₁, pc₁, q₁⟩ := exit41S p.he₁ p.A₁ P.c₁ P.pc₁ P.p₁
  obtain ⟨w₂, a₂, pc₂, q₂⟩ := exit41S p.he₂ p.A₂ P.c₂ P.pc₂ P2
  have hL : ev41x e₂.base (T0 e₂).sp (S0 e₂.state) = ev41x e₁.base (T0 e₁).sp (S0 e₁.state) := by
    rw [p.base, T0sp_eq p, S0_eq' p]
  rw [hL] at a₂
  exact (Two.of_eq a₁.seg a₂.seg).rest (j44 w₁ _ w₂ _ v stf st ⟨a₁.core, a₂.core, pc₁, pc₂, q₁, q₂⟩)

/-- One iteration of pass 1 on a fixed field `k`, two runs. -/
theorem iterFixP (cp : CallPairP) (p : Pr e₁ e₂ m₁ m₂ a) (ih : IHypP m₁ a) {v k : Nat} {stf st : DState}
    {u₁ u₂ : State} {evs₁ evs₂ : List Event} (P : P41 e₁ e₂ m₁ m₂ a v stf k st u₁ evs₁ u₂ evs₂)
    (hkl : k < (fsl m₁ a).length) (hfv : fieldVariable (fsl m₁ a)[k] = false)
    (next : ∀ w₁ evs₁' w₂ evs₂' st',
      P41 e₁ e₂ m₁ m₂ a v stf (k + 1) st' w₁ evs₁' w₂ evs₂' → RestTwo e₁ e₂ w₁ w₂) :
    RestTwo e₁ e₂ u₁ u₂ := by
  have hk := P.p₁.hF.1
  have hkl₂ : k < (fsl m₂ a).length := by rw [fsl_same p hk]; exact hkl
  have hfe : (fsl m₂ a)[k]'hkl₂ = (fsl m₁ a)[k]'hkl := fsl_get_same p hk hkl hkl₂
  have fend₁ := fend_of p.he₁ hk
  have fend₂ := fend_of p.he₂ P.p₂.hF.1
  have hj := (ffacts p.he₁ hk hkl).1
  have hdc₁ := DecCall.fixedField (m := m₁) (e := endAddr m₁ a) (F := childFuel (D m₁ a)) (scope := scope m₁ a)
    v stf P.p₁.hF k hkl hfv st P.p₁.pass
  have hfv₂ : fieldVariable (fsl m₂ a)[k] = false := by rw [hfe]; exact hfv
  have hdc₂ := DecCall.fixedField (m := m₂) (e := endAddr m₂ a) (F := childFuel (D m₂ a)) (scope := scope m₂ a)
    v stf P.p₂.hF k hkl₂ hfv₂ st P.p₂.pass
  let f : TypeField := (fsl m₁ a)[k]'hkl
  have hf₁ : (fsl m₁ a)[k]'hkl = f := rfl
  have hnr : nodeRec (D m₂ a) f.node = nodeRec (D m₁ a) f.node :=
    Ssz.Proofs.Reference.Frame.nodeRec_same (descSame_pr p) hj
  have hdc₂' : TopCall m₂ a f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩
      (nodeRec (D m₁ a) f.node).sszSize st := by
    have hraw : TopCall m₂ a ((fsl m₂ a)[k]'hkl₂).node ⟨v + ((fsl m₂ a)[k]'hkl₂).memOffset, v, Ssz.Layout.formPlace⟩
        (nodeRec (D m₂ a) ((fsl m₂ a)[k]'hkl₂).node).sszSize st := hdc₂
    rw [hfe] at hraw
    change TopCall m₂ a f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩
      (nodeRec (D m₂ a) f.node).sszSize st at hraw
    rwa [hnr] at hraw
  obtain ⟨w₁, ac₁, pcw₁, x10₁, x24₁, x27₁, kw₁, mw₁⟩ := fix_headS p.he₁ p.A₁ fend₁ P.c₁ P.pc₁ P.p₁ hkl hf₁ hfv
  obtain ⟨w₂, ac₂, pcw₂, x10₂, x24₂, x27₂, kw₂, mw₂⟩ := fix_headS p.he₂ p.A₂ fend₂ P.c₂ P.pc₂ P.p₂ hkl₂ hfe hfv
  rw [hnr] at x27₂
  have hLh : evFixHead e₂.base (T0 e₂).sp (S0 e₂.state) (fa m₂ a k) a.ctx ((D m₂ a).nodeAddr f.node) =
      evFixHead e₁.base (T0 e₁).sp (S0 e₁.state) (fa m₁ a k) a.ctx ((D m₁ a).nodeAddr f.node) := by
    rw [p.base, T0sp_eq p, S0_eq' p, fa_same p, nodeAddr_same' p]
  rw [hLh] at ac₂
  refine (Two.of_eq ac₁.seg ac₂.seg).rest ?_
  have vf : (0#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formPlace := by decide
  obtain ⟨g₁, g₂, ev₁, ev₂, cg₁, cg₂, tw, pcg₁, pcg₂, kept₁, kept₂, fr₁, fr₂, res₁, res₂⟩ :=
    cp e₁ e₂ m₁ m₂ a p ih w₁ w₂ _ _ ac₁.core ac₂.core 6156 10#5 22#5 27#5 24#5 0#16 dc6156 pcw₁ pcw₂
      (by decide) (by decide) _ i6192 (by decide) (by decide) (by decide) (by decide)
      f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩ (nodeRec (D m₁ a) f.node).sszSize st
      x10₁ (by rw [kw₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact P.p₁.x22)
      vf x27₁ x24₁
      x10₂ (by rw [kw₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact P.p₂.x22)
      x27₂ x24₂ (P.p₁.cur.mem_eq mw₁) (P.p₂.cur.mem_eq mw₂) P.p₁.so P.p₂.so hdc₁ hdc₂'
  refine tw.rest ?_
  rw [kid_same p hdc₁] at res₂
  have pcg₁' : g₁.pc = e₁.base + BitVec.ofNat 64 6196 := pcg₁
  have pcg₂' : g₂.pc = e₂.base + BitVec.ofNat 64 6196 := pcg₂
  revert res₁ res₂
  cases hR : kid m₁ a f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩ (nodeRec (D m₁ a) f.node).sszSize st with
  | error c =>
    intro res₁ res₂
    obtain ⟨h0₁, hc0⟩ := res₁
    obtain ⟨h0₂, -⟩ := res₂
    have e₁' := fixErrS p.A₁ P.p₁ hkl hf₁ hfv cg₁ pcg₁' h0₁ hc0 hR
    have e₂' := fixErrS p.A₂ P.p₂ hkl₂ hfe hfv cg₂ pcg₂' h0₂ hc0
      (by rw [hnr, kid_same p hdc₁]; exact hR)
    exact err_pair p e₁' e₂' (by rw [p.base, T0sp_eq p])
  | ok st'' =>
    intro res₁ res₂
    obtain ⟨h0₁, cur₁, so₁⟩ := res₁
    obtain ⟨h0₂, cur₂, so₂⟩ := res₂
    obtain ⟨f₁, a₁, pcf₁, ps₁⟩ := fixOkS p.he₁ p.A₁ fend₁ P.p₁ hkl hf₁ hfv kw₁ mw₁ cg₁ pcg₁' kept₁ fr₁ hR h0₁ cur₁ so₁
    obtain ⟨f₂, a₂, pcf₂, ps₂⟩ := fixOkS p.he₂ p.A₂ fend₂ P.p₂ hkl₂ hfe hfv kw₂ mw₂ cg₂ pcg₂' kept₂ fr₂
      (by rw [hnr, kid_same p hdc₁]; exact hR) h0₂ cur₂ so₂
    have hL : [pev e₂.base 6196 (T0 e₂).sp, pev e₂.base 6200 (T0 e₂).sp, pev e₂.base 6204 (T0 e₂).sp] =
        [pev e₁.base 6196 (T0 e₁).sp, pev e₁.base 6200 (T0 e₁).sp, pev e₁.base 6204 (T0 e₁).sp] := by
      rw [p.base, T0sp_eq p]
    rw [hL] at a₂
    exact (Two.of_eq a₁.seg a₂.seg).rest (next f₁ _ f₂ _ st'' ⟨a₁.core, a₂.core, pcf₁, pcf₂, ps₁, ps₂⟩)

/-- Pass 1: from 6068 after `k` fields to label 44, by the fields left. -/
theorem pass1P (cp : CallPairP) (p : Pr e₁ e₂ m₁ m₂ a) (ih : IHypP m₁ a) (j44 : J44P e₁ e₂ m₁ m₂ a) :
    J41P e₁ e₂ m₁ m₂ a := by
  have h₂ : (nd m₂ a).length = (nd m₁ a).length := by rw [(refAgree_of_pr p).nd]
  have loop : ∀ n k (st : DState) (u₁ : State) (evs₁ : List Event) (u₂ : State) (evs₂ : List Event) (v : Nat)
      (stf : DState), (nd m₁ a).length - k = n →
      P41 e₁ e₂ m₁ m₂ a v stf k st u₁ evs₁ u₂ evs₂ → RestTwo e₁ e₂ u₁ u₂ := by
    intro n
    induction n with
    | zero =>
      intro k st u₁ evs₁ u₂ evs₂ v stf hn P
      have hk : k = (nd m₁ a).length := by have := P.p₁.hk; omega
      subst hk
      exact exit41P p j44 P h₂
    | succ n ih' =>
      intro k st u₁ evs₁ u₂ evs₂ v stf hn P
      have hkl : k < (fsl m₁ a).length := by rw [fsl_len]; omega
      by_cases hv : fieldVariable ((fsl m₁ a)[k]) = true
      · exact iterVarP p P hkl hv fun w₁ evs₁' w₂ evs₂' Q =>
          ih' (k + 1) _ w₁ evs₁' w₂ evs₂' v stf (by omega) Q
      · exact iterFixP cp p ih P hkl (by simpa using hv) fun w₁ evs₁' w₂ evs₂' st' Q =>
          ih' (k + 1) st' w₁ evs₁' w₂ evs₂' v stf (by omega) Q
  intro u₁ evs₁ u₂ evs₂ v stf k st P
  exact loop _ k st u₁ evs₁ u₂ evs₂ v stf rfl P

end

end Ssz.ARM64.ssz_decode_value.Pub.PF
