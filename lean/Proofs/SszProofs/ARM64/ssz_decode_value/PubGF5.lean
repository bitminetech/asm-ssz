import SszProofs.ARM64.ssz_decode_value.PubGF3

/-!
Public trace, group F, pass 1 on a fixed field, one run, with the events written out.

- `CallPairP`: the child call `DE_CHILD` for two runs (the statement of `de_call_any` for both runs
  with the segments of the two runs having the same events). The proof is in `PubGF8` (open here).
- `evFixHead`, `fix_headS`: 7316 to 7404 for a fixed field.
- `postFixErr`, `postFixOk`: 7444 after the call.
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
set_option maxHeartbeats 4000000

/-- The child call `DE_CHILD` at `o` for two runs: both runs end at `o + 40` (the statement of `de_call_any`
for each), the segments of the two runs have the same events. -/
def CallPairP : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), Pr e₁ e₂ m₁ m₂ a → IHypP m₁ a →
  ∀ (u₁ u₂ : State) (evs₁ evs₂ : List Event), Core e₁ m₁ a u₁ evs₁ → Core e₂ m₂ a u₂ evs₂ →
  ∀ (o : Nat) (rp rb rs rn : BitVec 5) (f : BitVec 16), DeCode o rp rb f rs rn →
    u₁.pc = e₁.base + BitVec.ofNat 64 o → u₂.pc = e₂.base + BitVec.ofNat 64 o → Plain o → Plain (o + 36) →
  ∀ (off : BitVec 64), instrAt (o + 36) = some (.bl off) → BitVec.ofNat 64 (o + 36) + off = BitVec.ofNat 64 6448 →
    rs ≠ 17#5 → rn ≠ 0#5 → rn ≠ 17#5 →
  ∀ (j : Nat) (t : SlotRef) (sc : Nat) (st' : DState),
    u₁.readReg64 (.gpr rp) = BitVec.ofNat 64 t.p → u₁.readReg64 (.gpr rb) = BitVec.ofNat 64 t.b →
    f.zeroExtend 64 = BitVec.ofNat 64 t.form → u₁.readReg64 (.gpr rs) = BitVec.ofNat 64 sc →
    u₁.readReg64 (.gpr rn) = BitVec.ofNat 64 ((D m₁ a).nodeAddr j) →
    u₂.readReg64 (.gpr rp) = BitVec.ofNat 64 t.p → u₂.readReg64 (.gpr rb) = BitVec.ofNat 64 t.b →
    u₂.readReg64 (.gpr rs) = BitVec.ofNat 64 sc →
    u₂.readReg64 (.gpr rn) = BitVec.ofNat 64 ((D m₂ a).nodeAddr j) →
    CurAt m₁ a u₁ st' → CurAt m₂ a u₂ st' → StoresIn m₁ a st' → StoresIn m₂ a st' →
    TopCall m₁ a j t sc st' → TopCall m₂ a j t sc st' →
    ∃ (g₁ g₂ : State) (evs₁' evs₂' : List Event),
      Core e₁ m₁ a g₁ (evs₁ ++ evs₁') ∧ Core e₂ m₂ a g₂ (evs₂ ++ evs₂') ∧ Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
      g₁.pc = e₁.base + BitVec.ofNat 64 (o + 40) ∧ g₂.pc = e₂.base + BitVec.ofNat 64 (o + 40) ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g₁.readReg64 (.gpr j) = u₁.readReg64 (.gpr j)) ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g₂.readReg64 (.gpr j) = u₂.readReg64 (.gpr j)) ∧
      (∀ p, Within (S0 e₁.state + 128#64) 64 p → g₁.mem.read8 p = u₁.mem.read8 p) ∧
      (∀ p, Within (S0 e₂.state + 128#64) 64 p → g₂.mem.read8 p = u₂.mem.read8 p) ∧
      (match kid m₁ a j t sc st' with
        | .error c => (g₁.readReg64 (x 0)).toNat = c ∧ c ≠ 0
        | .ok st'' => g₁.readReg64 (x 0) = 0#64 ∧ CurAt m₁ a g₁ st'' ∧ StoresIn m₁ a st'') ∧
      (match kid m₂ a j t sc st' with
        | .error c => (g₂.readReg64 (x 0)).toNat = c ∧ c ≠ 0
        | .ok st'' => g₂.readReg64 (x 0) = 0#64 ∧ CurAt m₂ a g₂ st'' ∧ StoresIn m₂ a st'')

/-- The events of 7316 to 7404 for a fixed field (`fk`: the record, `na`: the field's node address). -/
def evFixHead (base sp S : BitVec 64) (fk ctx na : Nat) : List Event :=
  ev41 base sp S fk ++ [aev base 7376 sp false (BitVec.ofNat 64 fk + BitVec.ofNat 64 8), pev base 7380 sp,
    aev base 7384 sp false (BitVec.ofNat 64 fk + BitVec.ofNat 64 0),
    aev base 7388 sp false (BitVec.ofNat 64 ctx + 0#64), pev base 7392 sp, pev base 7396 sp,
    aev base 7400 sp false (BitVec.ofNat 64 na + 24#64)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- 7316 to 7404 for a fixed field `k` (record `f`). -/
theorem fix_headS (he : entry m a) (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64)
    {v k : Nat} {stf st : DState} {u : State} {evs : List Event} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 7316) (p : PS e m a v stf k st u) (hkl : k < (fsl m a).length)
    {f : TypeField} (hf : (fsl m a)[k]'hkl = f) (hfv : fieldVariable f = false) :
    ∃ w, Acc e m a u evs w (evFixHead e.base (T0 e).sp (S0 e.state) (fa m a k) a.ctx ((D m a).nodeAddr f.node)) ∧
      w.pc = e.base + BitVec.ofNat 64 7404 ∧
      w.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (v + f.memOffset) ∧
      w.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((D m a).nodeAddr f.node) ∧
      w.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (nodeRec (D m a) f.node).sszSize ∧
      (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 16#5 → j ≠ 17#5 → j ≠ 24#5 → j ≠ 27#5 →
        w.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      w.mem = u.mem := by
  have hk := p.hF.1
  have hkl2 : k < (nd m a).length := by rw [← fsl_len]; exact hkl
  have hfa : u64At m (fa m a k + 8) = f.memOffset ∧ u64At m (fa m a k + 0) = f.node := by
    rw [← hf, fsl_get]; exact ⟨rfl, rfl⟩
  have hj : f.node < (D m a).nodesCount := by rw [← hf]; exact (ffacts he hk hkl).1
  obtain ⟨w0, cw, pcw, mw, kw⟩ := head41S he A fend core pc p hkl2
  have hfv' : fieldVariable ((fsl m a)[k]'(by rw [fsl_len]; exact hkl2)) = false := by rw [hf]; exact hfv
  rw [if_neg (by rw [hfv']; decide)] at pcw
  have x28 : w0.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a k) := by rw [kw _ (by decide)]; exact p.x28
  -- 7376: mem_offset
  obtain ⟨ok1, val1, g1⟩ := frec he A hk hkl2 (c := 8) (by omega) 7376
  rw [← ofNat_add] at ok1 val1 g1
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret e) cw.ctx pcw (by decide) i7376 rfl (by decide) x28 ok1
  -- 7380: v + mem_offset
  obtain ⟨u2, s2, c2, r2⟩ := step_addr (ret := ret e) c1 r1.pc (by decide) i7380 rfl (by decide)
  have v10 : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (v + f.memOffset) := by
    rw [r2.val, r1.other _ (by decide), kw _ (by decide), p.x22, r1.val, val1, hfa.1, ofNat_add]
  -- 7384: the field's node
  obtain ⟨ok3, val3, g3⟩ := frec he A hk hkl2 (c := 0) (by omega) 7384
  rw [← ofNat_add] at ok3 val3 g3
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := ret e) c2 r2.pc (by decide) i7384 rfl (by decide)
    (by rw [r2.other _ (by decide), r1.other _ (by decide)]; exact x28) ok3
  have v11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 f.node := by rw [r3.val, val3, hfa.2]
  -- 7388: ctx.nodes
  obtain ⟨ok4, val4, g4⟩ := nodes_T0 he A 7388
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret e) c3 r3.pc (by decide) i7388 rfl (by decide)
    (by rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide), kw _ (by decide)]; exact core.x19)
    ok4
  obtain ⟨u5, s5, c5, r5⟩ := step_movz (ret := ret e) c4 r4.pc (by decide) i7392 rfl (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_madd (ret := ret e) c5 r5.pc (by decide) i7396 rfl (by decide)
  have v24 : u6.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((D m a).nodeAddr f.node) := by
    rw [r6.val, r5.other _ (by decide), r4.val, val4, r5.other _ (by decide), r4.other _ (by decide), v11, r5.val]
    unfold Ssz.Layout.Descriptor.nodeAddr
    have hb : (D m a).base = a.desc := rfl
    rw [hb]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul, Ssz.Layout.nodeStride]
    omega
  -- 7400: the node's ssz_size
  obtain ⟨ok7, val7, g7⟩ := node_rec he A hj 7400
  obtain ⟨u7, s7, c7, r7⟩ := step_ld (ret := ret e) c6 r6.pc (by decide) i7400 rfl (by decide) v24 ok7
  have k7 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 16#5 → j ≠ 17#5 → j ≠ 24#5 → j ≠ 27#5 →
      u7.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a1 a2 a3 a4 a5 a6 => by
    rw [r7.other _ a6, r6.other _ a5, r5.other _ a4, r4.other _ a3, r3.other _ a2, r2.other _ a1, r1.other _ a1,
      kw _ a1]
  have m7 : u7.mem = u.mem := by rw [r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem, mw]
  have g := g1.append ((good_pev1 A 7380).append (g3.append (g4.append ((good_pev1 A 7392).append
    ((good_pev1 A 7396).append g7)))))
  have core7 := cw.ext (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))) c7 g
    (fun j hj => by
      rw [k7 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide),
        kw j (by rcases hj with rfl | rfl | rfl <;> decide)])
    (fun q _ => by rw [m7, mw])
  refine ⟨u7, Acc.of_eq (by simp [evFixHead, ev41]) core7, r7.pc, ?_, ?_, ?_, k7, m7⟩
  · rw [r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide),
      r3.other _ (by decide)]; exact v10
  · rw [r7.other _ (by decide)]; exact v24
  · rw [r7.val, val7]

/-- 7444 after a refused call: X0 is not 0, the verdict of the walk is the code. -/
theorem postFixErr (A : Adm e m a) {g : State} {evs : List Event} {c : Nat}
    (cg : Core e m a g evs) (pcg : g.pc = e.base + BitVec.ofNat 64 7444)
    (h0 : (g.readReg64 (x 0)).toNat = c) (hc0 : c ≠ 0) (hw : wv m a = .error c) :
    ErrOut e m a g evs [pev e.base 7444 (T0 e).sp] c := by
  obtain ⟨f1, s1, c1, j1⟩ := step_cbnz_taken (ret := ret e) (d := 8460) cg.ctx pcg (by decide) i7444 (by decide)
    (show g.readReg64 (.gpr 0#5) ≠ 0#64 by
      intro h; apply hc0; rw [← h0]; show (g.readReg64 (.gpr 0#5)).toNat = 0; rw [h]; try rfl)
  have c1' := (Acc.start cg).ext s1 c1 (good_pev1 A 7444) (fun j _ => j1.regs j) (fun q _ => by rw [j1.mem])
  exact ErrOut.of_eq (by simp) (done_here_ev c1' j1.pc (by show (f1.readReg64 (.gpr 0#5)).toNat = c; rw [j1.regs]; exact h0) hw)

/-- 7444 after an accepted call: the next record. -/
theorem postFixOk (A : Adm e m a) {g : State} {evs : List Event} {fk : Nat}
    (cg : Core e m a g evs) (pcg : g.pc = e.base + BitVec.ofNat 64 7444)
    (h0 : g.readReg64 (x 0) = 0#64) (x28 : g.readReg64 (.gpr 28#5) = BitVec.ofNat 64 fk) (hfk : fk + 32 < 2 ^ 64) :
    ∃ f3, Acc e m a g evs f3 [pev e.base 7444 (T0 e).sp, pev e.base 7448 (T0 e).sp, pev e.base 7452 (T0 e).sp] ∧
      f3.pc = e.base + BitVec.ofNat 64 7316 ∧ f3.mem = g.mem ∧
      (∀ j : BitVec 5, j ≠ 28#5 → f3.readReg64 (.gpr j) = g.readReg64 (.gpr j)) ∧
      f3.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fk + 32) := by
  obtain ⟨f1, s1, c1, j1⟩ := step_cbnz_next (ret := ret e) cg.ctx pcg (by decide) i7444 h0
  obtain ⟨f2, s2, c2, r2⟩ := step_addi (ret := ret e) c1 j1.pc (by decide) i7448 rfl (by decide)
  obtain ⟨f3, s3, c3, j3⟩ := step_b (ret := ret e) (d := 7316) c2 r2.pc (by decide) i7452 (by decide)
  have m3 : f3.mem = g.mem := by rw [j3.mem, r2.mem, j1.mem]
  have k3 : ∀ j, j ≠ 28#5 → f3.readReg64 (.gpr j) = g.readReg64 (.gpr j) := fun j h => by
    rw [j3.regs, r2.other _ h, j1.regs]
  have core3 := (Acc.start cg).ext (s1.trans (s2.trans s3)) c3 ((good_pev1 A 7444).append ((good_pev1 A 7448).append
    (good_pev1 A 7452))) (fun j hj => k3 j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun q _ => by rw [m3])
  refine ⟨f3, Acc.of_eq (by simp) core3, j3.pc, m3, k3, ?_⟩
  rw [j3.regs, r2.val, j1.regs, x28]
  apply BitVec.eq_of_toNat_eq; simp <;> omega

end

end Ssz.ARM64.ssz_decode_value.Pub.PF
