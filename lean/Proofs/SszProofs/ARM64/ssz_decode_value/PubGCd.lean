import SszProofs.ARM64.ssz_decode_value.PubGCc
import SszProofs.ARM64.ssz_decode_value.PubGB0
import SszProofs.ARM64.ssz_decode_value.PathC

/-!
Public trace, group C (label 20), part 4: the one-run pieces of the vector loop with the events written out.

- `CIn`: `CInv` (PathC) without the event count.
- `c_head_ok`, `c_head_err`: 6720 to 6748 (the scope check passes: the first loop state) and the scope refusal.
- `c_pre`, `c_post_ok`, `c_post_err`, `c_exit_run`: the steps of one entry before the call (6752, 6756),
  after an accepted call (6800 to 6816), after a refused call (6800, then label 280), and the loop end.
- `kid_agree`, `pr_nodeAddr`, `c_elfix`: facts for the second run.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At SlotRef TypeNode)
open Ssz.Reference (DState decStep decFinish decFixedEntries DecChild nodeRec)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The state at 6752 after `k` entries (`CInv` without the event count). -/
structure CIn (e : Env) (m : Bytes) (a : Args) (k : Nat) (u : State) (evs : List Event) (stk : DState) :
    Prop where
  core : Core e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 6752
  kle : k ≤ (nd m a).length
  x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 ((nd m a).length - k)
  x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((slotRef m a).p + k * (el m a).memSize)
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element)
  x23 : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).b
  cur : CurAt m a u stk
  si : StoresIn m a stk
  walk : decFixedEntries (kid m a) (nd m a).element k (slotRef m a).p (el m a).memSize (slotRef m a).b
    (el m a).sszSize (st0 m a) = .ok stk

/-- The events of 6720 to 5500. -/
def cHeadEv (base sp0 : BitVec 64) (node ctx : Nat) : List Event :=
  [pev base 6720 sp0, pev base 6724 sp0, aev base 6728 sp0 false (BitVec.ofNat 64 node + 16#64),
    aev base 6732 sp0 false (BitVec.ofNat 64 ctx + 0#64), pev base 6736 sp0, pev base 6740 sp0,
    aev base 6744 sp0 false (BitVec.ofNat 64 node + 8#64), pev base 6748 sp0]

/-- The events before the call of one entry (6752, 6756). -/
def preEv (base sp0 : BitVec 64) (na : Nat) : List Event :=
  [pev base 6752 sp0, aev base 6756 sp0 false (BitVec.ofNat 64 na + 24#64)]

/-- The events after an accepted call (6800 to 6816). -/
def postOkEv (base sp0 : BitVec 64) (na : Nat) : List Event :=
  [pev base 6800 sp0, aev base 6804 sp0 false (BitVec.ofNat 64 na + 32#64), pev base 6808 sp0, pev base 6812 sp0,
    pev base 6816 sp0]

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem pr_nodeAddr (pr : Pr e₁ e₂ m₁ m₂ a) (j : Nat) : (D m₂ a).nodeAddr j = (D m₁ a).nodeAddr j := by
  have he₁ := pr.he₁
  have haC : Ssz.Proofs.Reference.Frame.AgreeOn (DecRdN m₁ a) m₁ m₂ := fun q hq => (pr.ag q hq).symm
  obtain ⟨hS, -⟩ := nums_frame_narrow he₁ haC
  exact Ssz.Proofs.Reference.Frame.nodeAddr_same hS j

/-- The children's walks of the two runs agree at a call of the first run's reference. -/
theorem kid_agree (pr : Pr e₁ e₂ m₁ m₂ a) {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (h : TopCall m₁ a j t sc st') : kid m₂ a j t sc st' = kid m₁ a j t sc st' := by
  have he₁ := pr.he₁
  have haC : Ssz.Proofs.Reference.Frame.AgreeOn (DecRdN m₁ a) m₁ m₂ := fun q hq => (pr.ag q hq).symm
  obtain ⟨hS, -⟩ := nums_frame_narrow he₁ haC
  have ra := refAgree_of_pr pr
  obtain ⟨hco, -⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he₁ h
  have hF : childFuel (D m₂ a) = childFuel (D m₁ a) := by
    have h1 := Ssz.Proofs.Reference.Frame.valueFuel_same hS
    have e1 := Ssz.Proofs.Reference.CallSite.DecodeChild.valueFuel_eq (D m₁ a)
    have e2 := Ssz.Proofs.Reference.CallSite.DecodeChild.valueFuel_eq (D m₂ a)
    omega
  unfold kid
  rw [ra.endA, hF]
  exact Ssz.Proofs.Reference.DecodeAgree.walk_agree_of_valid (m := m₁) (m' := m₂) (d := a.desc)
    (e := endAddr m₁ a) (pos0 := pos m₁ a) he₁.1.1
    (fun q hq => haC q (Or.inl hq))
    (fun q hq => haC q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq)))))) hco

end

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The element of a fixed size vector has a fixed size. -/
theorem c_elfix (he : entry m a) (hs : (nd m a).sszSize ≠ 0) (hk7 : (nd m a).kind = Ssz.Layout.kindVector) :
    (el m a).sszSize ≠ 0 := by
  have hi := (node_of he).1
  obtain ⟨_, hN, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  have hn := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hi
  obtain ⟨en, hen, _, hsz⟩ :=
    Ssz.Proofs.Reference.EncodeComposes.vector_facts (D m a) hN (nodeIndex m a) (nd m a) hn hk7
  have hre := Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hen
  show (nodeRec (D m a) (nd m a).element).sszSize ≠ 0
  rw [hre]
  intro h
  rw [h] at hsz
  simp at hsz
  exact hs hsz

/-- 6720 to 6748 with the scope as expected: the first state of the loop. -/
theorem c_head_ok (he : entry m a) (A : Adm e m a) {u : State} {evs : List Event} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 6720) (hpl : (slotRef m a).form = Ssz.Layout.formPlace)
    (hs : (nd m a).sszSize ≠ 0) (hk7 : (nd m a).kind = Ssz.Layout.kindVector)
    (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (x10 : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize) (cur : CurAt m a u (st0 m a))
    (hsc : scope m a = (nd m a).sszSize) :
    ∃ u8 evs8, Seg e.base e.sha (ret e) u u8 (cHeadEv e.base (T0 e).sp a.node a.ctx) ∧
      CIn e m a 0 u8 evs8 (st0 m a) := by
  have ssl : (nd m a).sszSize < 2 ^ 64 := by rw [nd, (node_of he).2.2]; exact u64_lt m _
  obtain ⟨u1, q1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (by decide) i6720
  have core1 := core.ext q1 c1 (good_pev1 A 6720) (fun j _ => f1.regs j) (fun p _ => by rw [f1.mem])
  obtain ⟨u2, q2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i6724
    (by rw [f1.pstate, ne_iff', pr.x25, x10, hsc]; simp)
  have core2 := core1.ext q2 c2 (good_pev1 A 6724) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
  have k2 : ∀ j, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
  have F := c_facts he hpl hs hk7 hsc
  obtain ⟨ok3, val3, g3⟩ := node_word he A (c := 16) (by omega) 6728
  obtain ⟨u3, q3, c3, r3⟩ := step_ld (ret := ret e) c2 j2.pc (by decide) i6728 (by decide) (by decide)
    (by rw [k2]; exact core.x20) ok3
  have core3 := core2.ext q3 c3 g3 (fun j hj => r3.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r3.mem])
  have v11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (nd m a).element := by
    rw [r3.val, val3, nd, (node_of he).2.2]; rfl
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have rc : ∀ q, Ssz.Layout.Within (a.ctx + 0) 8 q → RdV m a q := fun q hq =>
    Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  have ok4 := rdok he A (x := a.ctx + 0) (by omega) rc
  have v4 := rd_val0 A (x := a.ctx + 0) (by omega) rc
  have g4 := good_rd A (x := a.ctx + 0) (by omega) rc 6732
  rw [← ofNat_add] at ok4 v4 g4
  obtain ⟨u4, q4, c4, r4⟩ := step_ld (ret := ret e) c3 r3.pc (by decide) i6732 (by decide) (by decide)
    (by rw [r3.other 19#5 (by decide), k2]; exact core.x19) ok4
  have core4 := core3.ext q4 c4 g4 (fun j hj => r4.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r4.mem])
  have v16 : u4.readReg64 (.gpr 16#5) = BitVec.ofNat 64 ((D m a).base + (D m a).nodesOffset) := by
    rw [r4.val, v4]
    have h2 : Ssz.Layout.ctxNodes m a.ctx = a.desc + (Ssz.Layout.descriptorAt m a.desc).nodesOffset :=
      he.1.2.2.2.1
    unfold Ssz.Layout.ctxNodes at h2
    rw [Nat.add_zero, h2]; rfl
  obtain ⟨u5, q5, c5, r5⟩ := step_movz (ret := ret e) c4 r4.pc (by decide) i6736 (by decide) (by decide)
  have core5 := core4.ext q5 c5 (good_pev1 A 6736)
    (fun j hj => r5.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r5.mem])
  obtain ⟨u6, q6, c6, r6⟩ := step_madd (ret := ret e) c5 r5.pc (by decide) i6740 (by decide) (by decide)
  have core6 := core5.ext q6 c6 (good_pev1 A 6740)
    (fun j hj => r6.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r6.mem])
  have v26 : u6.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element) := by
    rw [r6.val, r5.other 16#5 (by decide), v16, r5.other 11#5 (by decide), r4.other 11#5 (by decide), v11, r5.val]
    exact c_naddr m a _
  obtain ⟨ok7, val7, g7⟩ := node_word he A (c := 8) (by omega) 6744
  obtain ⟨u7, q7, c7, r7⟩ := step_ld (ret := ret e) c6 r6.pc (by decide) i6744 (by decide) (by decide)
    (by rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), k2]
        exact core.x20) ok7
  have core7 := core6.ext q7 c7 g7 (fun j hj => r7.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r7.mem])
  have v27 : u7.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (nd m a).length := by
    rw [r7.val, val7, nd, (node_of he).2.2]; rfl
  obtain ⟨u8, q8, c8, r8⟩ := step_mov (ret := ret e) c7 r7.pc (by decide) i6748 (by decide) (by decide)
  have core8 := core7.ext q8 c8 (good_pev1 A 6748)
    (fun j hj => r8.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r8.mem])
  have kk : ∀ j : BitVec 5, j.toNat < 10 ∨ (17 < j.toNat ∧ j.toNat < 26) →
      u7.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j hj
    have n11 : j ≠ 11#5 := by intro h; subst h; simp at hj
    have n16 : j ≠ 16#5 := by intro h; subst h; simp at hj
    have n17 : j ≠ 17#5 := by intro h; subst h; simp at hj
    have n26 : j ≠ 26#5 := by intro h; subst h; simp at hj
    have n27 : j ≠ 27#5 := by intro h; subst h; simp at hj
    rw [r7.other _ n27, r6.other _ n26, r5.other _ n17, r4.other _ n16, r3.other _ n11, k2]
  have m8 : u8.mem = u.mem := by
    rw [r8.mem, r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, j2.mem, f1.mem]
  refine ⟨u8, _, ?_, core8, r8.pc, Nat.zero_le _, ?_, ?_, ?_, ?_, g_cur cur m8, storesIn_nil m a _ _, rfl⟩
  · exact ((((((q1.trans q2).trans q3).trans q4).trans q5).trans q6).trans q7).trans q8
  · rw [r8.other _ (by decide), v27, Nat.sub_zero]
  · rw [r8.val, kk _ (by decide), Nat.zero_mul, Nat.add_zero]; exact pr.x22
  · rw [r8.other _ (by decide), r7.other _ (by decide), v26]
  · rw [r8.other _ (by decide), kk _ (by decide)]; exact pr.x23

/-- 6720 to 8460 when the scope is not the vector's size: the refusal 2. -/
theorem c_head_err (he : entry m a) (A : Adm e m a) {u : State} {evs : List Event} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 6720) (hpl : (slotRef m a).form = Ssz.Layout.formPlace)
    (hs : (nd m a).sszSize ≠ 0) (hk7 : (nd m a).kind = Ssz.Layout.kindVector)
    (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (x10 : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize) (hsc : ¬scope m a = (nd m a).sszSize) :
    ∃ v evsv, Seg e.base e.sha (ret e) u v
        [pev e.base 6720 (T0 e).sp, pev e.base 6724 (T0 e).sp, pev e.base 8344 (T0 e).sp,
          pev e.base (8344 + 4) (T0 e).sp] ∧ DoneErrN e m a v evsv 2 := by
  have ssl : (nd m a).sszSize < 2 ^ 64 := by rw [nd, (node_of he).2.2]; exact u64_lt m _
  have scl : scope m a < 2 ^ 64 := u64_lt m _
  obtain ⟨u1, q1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (by decide) i6720
  have core1 := core.ext q1 c1 (good_pev1 A 6720) (fun j _ => f1.regs j) (fun p _ => by rw [f1.mem])
  obtain ⟨u2, q2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 8344) c1 f1.pc (by decide) i6724 (by decide)
    (by rw [f1.pstate, ne_iff', pr.x25, x10]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro h
        exact hsc ((ofNat_eq_iff scl ssl).mp h))
  have core2 := core1.ext q2 c2 (good_pev1 A 6724) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
  have hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer := by rw [hk7]; decide
  have hw : wv m a = .error 2 := by
    rw [wv_eq, c_step _ _ _ _ _ _ _ _ hpl hs hk9 hk7, if_pos hsc]
    rfl
  obtain ⟨v, sg, cv, pv, mv, x0v, rv⟩ := refuse (ret := ret e) (o := 8344) (n := 2) (by decide) core2.ctx j2.pc rfl
  have core' : Core e m a v (_ ++ [pev e.base 8344 (T0 e).sp, pev e.base (8344 + 4) (T0 e).sp]) :=
    { seg := core2.seg.trans sg, ctx := cv, good := core2.good.append (good_pev2 A 8344 (8344 + 4)),
      x19 := by rw [rv _ (by decide)]; exact core2.x19, x20 := by rw [rv _ (by decide)]; exact core2.x20,
      x21 := by rw [rv _ (by decide)]; exact core2.x21, saved := fun k hk => by rw [mv]; exact core2.saved k hk,
      slotP := by rw [mv]; exact core2.slotP, slotForm := by rw [mv]; exact core2.slotForm }
  exact ⟨v, _, (q1.trans q2).trans sg, core'.seg, core'.ctx, pv, core'.good, hw, x0v, core'.x21, core'.saved⟩

/-- 6752 and 6756: the entry is not the last, the element node's size into X24. -/
theorem c_pre (he : entry m a) (A : Adm e m a) (F : CFacts m a) {k : Nat} {u : State} {evs : List Event}
    {stk : DState} (I : CIn e m a k u evs stk) (hkl : k < (nd m a).length) :
    ∃ u2 evs2, Core e m a u2 evs2 ∧
      Seg e.base e.sha (ret e) u u2 (preEv e.base (T0 e).sp ((D m a).nodeAddr (nd m a).element)) ∧
      u2.pc = e.base + BitVec.ofNat 64 6760 ∧
      u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (el m a).sszSize ∧
      (∀ j : BitVec 5, j ≠ 24#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧ u2.mem = u.mem := by
  obtain ⟨u1, q1, c1, j1⟩ := step_cbz_next (ret := ret e) I.core.ctx I.pc (by decide) i6752
    (by have := F.lenlt; rw [I.x27]; intro h; have := (ofNat_eq_iff (by omega) (by decide)).mp h; omega)
  have core1 := I.core.ext q1 c1 (good_pev1 A 6752) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
  obtain ⟨nf, nr⟩ := node_bytes he _ F.hel 24 (by omega)
  have ok := rdok he A nf nr
  have v := rd_val0 A nf nr
  have g := good_rd A nf nr 6756
  rw [← ofNat_add] at ok v g
  obtain ⟨u2, q2, c2, r2⟩ := step_ld (ret := ret e) c1 j1.pc (by decide) i6756 (by decide) (by decide)
    (by rw [j1.regs]; exact I.x26) ok
  have core2 := core1.ext q2 c2 g (fun j hj => r2.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r2.mem])
  have k2 : ∀ j : BitVec 5, j ≠ 24#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [r2.other _ hj, j1.regs]
  have x24 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (el m a).sszSize := by rw [r2.val, v]; rfl
  exact ⟨u2, _, core2, q1.trans q2, r2.pc, x24, k2, by rw [r2.mem, j1.mem]⟩

/-- After a refused call: 6800 to label 280. -/
theorem c_post_err (A : Adm e m a) {g : State} {evsg : List Event} (core : Core e m a g evsg)
    (pc : g.pc = e.base + BitVec.ofNat 64 6800) {c : Nat} (h0 : (g.readReg64 (x 0)).toNat = c) (hc : c ≠ 0)
    (hw : wv m a = .error c) :
    ∃ u4 evs4, Seg e.base e.sha (ret e) g u4 [pev e.base 6800 (T0 e).sp] ∧ DoneErrN e m a u4 evs4 c := by
  obtain ⟨u4, q4, c4, j4⟩ := step_cbnz_taken (ret := ret e) (d := 8460) core.ctx pc (by decide) i6800 (by decide)
    (by rw [c_rr]; intro hz; apply hc; rw [← h0]; show (g.readReg64 (.gpr 0#5)).toNat = 0; rw [hz]; rfl)
  have core4 := core.ext q4 c4 (good_pev1 A 6800) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
  exact ⟨u4, _, q4, core4.seg, core4.ctx, j4.pc, core4.good, hw, by rw [x, j4.regs]; exact h0, core4.x21,
    core4.saved⟩

/-- After an accepted call: 6800 to 6816, back at 6752 with `k + 1` entries. -/
theorem c_post_ok (he : entry m a) (A : Adm e m a) (F : CFacts m a) {k : Nat} {u : State} {evs : List Event}
    {stk st'' : DState} (I : CIn e m a k u evs stk) (hkl : k < (nd m a).length) {g : State} {evsg : List Event}
    (core : Core e m a g evsg) (pc : g.pc = e.base + BitVec.ofNat 64 6800)
    (kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 24#5 → g.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (h0 : g.readReg64 (x 0) = 0#64) (cur : CurAt m a g st'') (si : StoresIn m a st'')
    (hk : kid m a (nd m a).element ⟨(slotRef m a).p + k * (el m a).memSize, (slotRef m a).b,
      Ssz.Layout.formPlace⟩ (el m a).sszSize stk = .ok st'') :
    ∃ u8 evs8, Seg e.base e.sha (ret e) g u8 (postOkEv e.base (T0 e).sp ((D m a).nodeAddr (nd m a).element)) ∧
      CIn e m a (k + 1) u8 evs8 st'' := by
  obtain ⟨u4, q4, c4, j4⟩ := step_cbnz_next (ret := ret e) core.ctx pc (by decide) i6800 (by rw [c_rr]; exact h0)
  have core4 := core.ext q4 c4 (good_pev1 A 6800) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
  obtain ⟨nf5, nr5⟩ := node_bytes he _ F.hel 32 (by omega)
  have ok5 := rdok he A nf5 nr5
  have v5 := rd_val0 A nf5 nr5
  have g5 := good_rd A nf5 nr5 6804
  rw [← ofNat_add] at ok5 v5 g5
  obtain ⟨u5, q5, c5, r5⟩ := step_ld (ret := ret e) c4 j4.pc (by decide) i6804 (by decide) (by decide)
    (by rw [j4.regs, kk _ (by decide) (by decide) (by decide)]; exact I.x26) ok5
  have core5 := core4.ext q5 c5 g5 (fun j hj => r5.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r5.mem])
  have x10 : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (el m a).memSize := by rw [r5.val, v5]; rfl
  obtain ⟨u6, q6, c6, r6⟩ := step_addr (ret := ret e) c5 r5.pc (by decide) i6808 (by decide) (by decide)
  have core6 := core5.ext q6 c6 (good_pev1 A 6808)
    (fun j hj => r6.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r6.mem])
  obtain ⟨u7, q7, c7, r7⟩ := step_subi (ret := ret e) c6 r6.pc (by decide) i6812 (by decide) (by decide)
  have core7 := core6.ext q7 c7 (good_pev1 A 6812)
    (fun j hj => r7.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r7.mem])
  obtain ⟨u8, q8, c8, j8⟩ := step_b (ret := ret e) (d := 6752) c7 r7.pc (by decide) i6816 (by decide)
  have core8 := core7.ext q8 c8 (good_pev1 A 6816) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
  have m8 : u8.mem = g.mem := by rw [j8.mem, r7.mem, r6.mem, r5.mem, j4.mem]
  have y28 : u5.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((slotRef m a).p + k * (el m a).memSize) := by
    rw [r5.other _ (by decide), j4.regs, kk _ (by decide) (by decide) (by decide), I.x28]
  have y27 : u6.readReg64 (.gpr 27#5) = BitVec.ofNat 64 ((nd m a).length - k) := by
    rw [r6.other _ (by decide), r5.other _ (by decide), j4.regs, kk _ (by decide) (by decide) (by decide), I.x27]
  refine ⟨u8, _, ((q4.trans q5).trans q6 |>.trans q7).trans q8, core8, j8.pc, by omega, ?_, ?_, ?_, ?_,
    g_cur cur m8, si, ?_⟩
  · rw [j8.regs, r7.val, y27]
    have hl := F.lenlt
    rw [show ((1#12 : BitVec 12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      g_sub_ofN (by omega) (by omega)]
    congr 1
  · rw [j8.regs, r7.other _ (by decide), r6.val, y28, x10, ofNat_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · rw [j8.regs, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs,
      kk _ (by decide) (by decide) (by decide)]
    exact I.x26
  · rw [j8.regs, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs,
      kk _ (by decide) (by decide) (by decide)]
    exact I.x23
  · rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ, I.walk]; exact hk

/-- The end of the loop: 6752 to label 288. -/
theorem c_exit_run (A : Adm e m a) (F : CFacts m a) {u : State} {evs : List Event} {stk : DState}
    (I : CIn e m a (nd m a).length u evs stk) :
    ∃ u1 evs1, Seg e.base e.sha (ret e) u u1 [pev e.base 6752 (T0 e).sp] ∧ Core e m a u1 evs1 ∧
      u1.pc = e.base + BitVec.ofNat 64 8300 ∧ CurAt m a u1 stk ∧
      decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
        decFinish (slotRef m a) (.ok stk) := by
  obtain ⟨u1, q1, c1, j1⟩ := step_cbz_taken (ret := ret e) (d := 8300) I.core.ctx I.pc (by decide) i6752 (by decide)
    (by rw [I.x27, Nat.sub_self])
  have core1 := I.core.ext q1 c1 (good_pev1 A 6752) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
  refine ⟨u1, _, q1, core1, j1.pc, g_cur I.cur j1.mem, ?_⟩
  rw [c_step _ _ _ _ _ _ _ _ F.hpl F.hs F.hk9 F.hk7, if_neg (fun h => h F.hsc), I.walk]

end

end Ssz.ARM64.ssz_decode_value.Pub
