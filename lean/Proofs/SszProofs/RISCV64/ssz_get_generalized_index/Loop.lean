import SszProofs.RISCV64.ssz_get_generalized_index.Iter

/-! The whole loop over the path steps, by induction on the steps left. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.ssz_get_generalized_index.Listed

set_option maxHeartbeats 4000000

theorem steps_length (P : Pub) : P.steps.length = P.cnt := by
  simp [Pub.steps, pathSteps, Pub.cnt]

theorem steps_get (P : Pub) (k : Nat) (hk : k < P.steps.length) : P.steps[k] = stepAt P k := by
  simp [Pub.steps, pathSteps, stepAt, Pub.p0]

theorem drop_cons (P : Pub) {k : Nat} (hk : k < P.cnt) : P.steps.drop k = stepAt P k :: P.steps.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [steps_length]; exact hk), steps_get]

theorem drop_empty (P : Pub) (k : Nat) : (P.steps.drop (k + 1)).isEmpty = true ↔ k + 1 = P.cnt ∨ P.cnt < k + 1 := by
  rw [List.isEmpty_iff, List.drop_eq_nil_iff, steps_length]; omega

/-- What the loop runs to from step `k`, by the result of `runA`. -/
def LoopRun (P : Pub) (k : Nat) (st : GState) (c : Nat) : Except Nat GState → Prop
  | .error code => RunB P 0x1714 (headR P k st) 0x1860 (regsOf [(10, BitVec.ofNat 64 code)]) c
  | .ok st' => RunB P 0x1714 (headR P k st) 0x1840
      (regsOf [(10, BitVec.ofNat 64 st'.index), (18, b2 st'.over), (0, 0)]) c ∧ st'.index < 2 ^ 64

theorem loop_end {P : Pub} (hg : Good P) (st : GState) :
    RunB P 0x1714 (headR P P.cnt st) 0x1840 (regsOf [(10, BitVec.ofNat 64 st.index), (18, b2 st.over), (0, 0)]) 1 := by
  have cF : P.cnt < 2 ^ 64 := by have := hg.p0F; omega
  exact RunB.of (Run.weaken (brT at_44 (by img) (by decide) rfl rfl (geu_true cF cF (le_refl _)) (by decide))
    (by unfold headR vw; wk)) (le_refl _)

theorem loop_step {P : Pub} (k : Nat) (st : GState) (s : Nat) (rest : List Nat) {C : Nat}
    (it : OutRun P k st turnBound (stepA P.D st s rest.isEmpty))
    (ih : ∀ st', st'.node < P.D.nodesCount → st'.index < 2 ^ 64 → LoopRun P (k + 1) st' C (runA P.D st' rest)) :
    LoopRun P k st (turnBound + C) (runA P.D st (s :: rest)) := by
  unfold runA
  revert it
  cases stepA P.D st s rest.isEmpty with
  | fail c => intro it; exact RunB.mono it (by omega)
  | stop st' => intro it; exact ⟨RunB.mono it.1 (by omega), it.2⟩
  | next st' =>
    intro it
    obtain ⟨r1, hn, hx'⟩ := it
    have r2 := ih st' hn hx'
    show LoopRun P k st _ (runA P.D st' rest)
    revert r2
    cases runA P.D st' rest with
    | error c => intro r2; exact r1.trans r2
    | ok st'' => intro r2; exact ⟨r1.trans r2.1, r2.2⟩

theorem loop {P : Pub} (hg : Good P) : ∀ (r k : Nat) (st : GState), k + r = P.cnt → st.node < P.D.nodesCount →
    st.index < 2 ^ 64 → LoopRun P k st ((r + 1) * turnBound) (runA P.D st (P.steps.drop k)) := by
  intro r
  induction r with
  | zero =>
    intro k st hk _ hx
    have : P.steps.drop k = [] := by rw [List.drop_eq_nil_iff, steps_length]; omega
    rw [this]
    subst hk
    exact ⟨(loop_end hg st).mono (by unfold turnBound; omega), hx⟩
  | succ r ih =>
    intro k st hk hi hx
    rw [drop_cons P (by omega)]
    have it := iter hg k st (by omega) hi hx (P.steps.drop (k + 1)).isEmpty (by rw [drop_empty]; omega)
    have h := loop_step k st (stepAt P k) (P.steps.drop (k + 1)) it
      (fun st' hn hx' => ih (k + 1) st' (by omega) hn hx')
    rwa [show turnBound + (r + 1) * turnBound = (r + 1 + 1) * turnBound by rw [Nat.succ_mul (r + 1)]; omega] at h

end Ssz.RISCV64.GG
