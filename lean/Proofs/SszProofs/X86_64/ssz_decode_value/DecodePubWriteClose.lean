import SszProofs.X86_64.ssz_decode_value.DecodePubCases
import SszProofs.X86_64.ssz_decode_value.DecodePubWriteCall
import SszProofs.X86_64.ssz_decode_value.DecodePubWriteFinish

/-! Writer trace composition around the checked paired decoder body. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- Paired body executions between label 74 and the start of LEAVE. -/
def WriteBodyAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true → At74 e₁ m₁ a u₁ → At74 e₂ m₂ a u₂ →
    ∃ n t₁ g₁ t₂ g₂, DPiece e₁ m₁ a u₁ g₁ t₁ n ∧ DPiece e₂ m₂ a u₂ g₂ t₂ n ∧
      Exit e₁ g₁ ∧ Exit e₂ g₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd))

theorem write_trace_at_of_body {m₁ : Bytes} {a : Args} (B : WriteBodyAt m₁ a) : WriteTraceAt m₁ a := by
  intro e₁ e₂ m₂ f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ hz₁ hz₂ E ag ex₁ ex₂
  have h₁ : Setup e₁ m₁ a := ⟨he₁, adm₁.1, adm₁.2⟩
  have h₂ : Setup e₂ m₂ a := ⟨he₂, adm₂.1, adm₂.2⟩
  have A := inputs_agree he₁ ag
  obtain ⟨t₁, u₁, t₂, u₂, p₁, p₂, e₁', e₂', S⟩ := enter_same h₁ h₂ E
  obtain ⟨htr₁, v₁, htr₂, v₂, hP₁, hP₂, at₁, at₂, Sh⟩ := head_same h₁ h₂ E e₁' e₂'
  obtain ⟨n, b₁, g₁, b₂, g₂, q₁, q₂, x₁, x₂, T⟩ := B h₁ h₂ E A hz₁ hz₂ at₁ at₂
  obtain ⟨y₁, F₁, y₂, F₂, R₁, C₁, R₂, C₂, U, L⟩ := leave_same h₁ h₂ E x₁ x₂
  have front₁ := p₁.append hP₁
  have front₂ := p₂.append hP₂
  have SF := SameObs.run_app p₁.run p₂.run S Sh
  have pre₁ := front₁.append q₁
  have pre₂ := front₂.append q₂
  have closed₁ : closes 0 (((t₁ ++ htr₁) ++ b₁) ++ y₁) = true := by rw [pre₁.closes, C₁]
  have closed₂ : closes 0 (((t₂ ++ htr₂) ++ b₂) ++ y₂) = true := by rw [pre₂.closes, C₂]
  obtain ⟨_, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨_, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ (pre₁.run.append R₁) closed₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ (pre₂.run.append R₂) closed₂
  apply sameRun_of_obs (SameObs.run_app pre₁.run pre₂.run (SameObs.run_app front₁.run front₂.run SF T) U)
  simp only [List.length_append, p₁.len, p₂.len, hP₁.len, hP₂.len, q₁.len, q₂.len, L]

/-- The remaining paired execution from the form branch to success or rollback. -/
def WritePathsAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true → BodyStart e₁ m₁ a u₁ → BodyStart e₂ m₂ a u₂ →
    ∃ n t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ n ∧ DPiece e₂ m₂ a u₂ v₂ t₂ n ∧
      BodyEnd e₁ e₂ m₁ m₂ a v₁ v₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd))

theorem write_trace_at_of_paths {m₁ : Bytes} {a : Args} (P : WritePathsAt m₁ a) : WriteTraceAt m₁ a := by
  apply write_trace_at_of_body
  intro e₁ e₂ m₂ u₁ u₂ h₁ h₂ E A mode₁ mode₂ at₁ at₂
  obtain ⟨x₁, s₁, x₂, s₂, p₁, p₂, c₁, c₂, m₁', m₂', r₁, r₂, pc₁, pc₂, S⟩ :=
    form_dispatch_same h₁ h₂ E A at₁ at₂
  have pc₂' : s₂.rip = pcOf dv e₂.link (bodyStart m₂ a) := by
    unfold bodyStart
    rw [A.slot]
    exact pc₂
  obtain ⟨n, b₁, v₁, b₂, v₂, q₁, q₂, last, T⟩ :=
    P h₁ h₂ E A mode₁ mode₂ (BodyStart.of_dispatch at₁ c₁ pc₁ m₁' r₁)
      (BodyStart.of_dispatch at₂ c₂ pc₂' m₂' r₂)
  have front₁ := p₁.append q₁
  have front₂ := p₂.append q₂
  have front := SameObs.run_app p₁.run p₂.run S T
  cases last with
  | success C₁ C₂ pc₁' pc₂' cur₁ cur₂ =>
      obtain ⟨k, t₁, g₁, t₂, g₂, f₁, f₂, ex₁, ex₂, U⟩ :=
        finish_write_same h₁ h₂ E A C₁ C₂ pc₁' pc₂' cur₁ cur₂ mode₁ mode₂
      exact ⟨_, _, _, _, _, front₁.append f₁, front₂.append f₂, ex₁, ex₂,
        SameObs.run_app front₁.run front₂.run front U⟩
  | refusal _ _ _ _ _ _ _ _ _ bad₁ _ =>
      rw [pa_meas_of_err h₁.entry bad₁] at mode₁
      cases mode₁

/-- The pair of recursive path proofs after the checked dispatcher. -/
structure WriteCasesAt (m₁ : Bytes) (a : Args) : Prop where
  placed : ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true → (slotRef m₁ a).form = formPlace →
    PlacedState e₁ m₁ a u₁ → PlacedState e₂ m₂ a u₂ → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂
  nonplace : ∀ {e₁ e₂ : Env} {m₂ : Bytes} {b₁ b₂ u₁ u₂ : Cpu},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true → (slotRef m₁ a).form ≠ formPlace →
    NonplaceState e₁ m₁ a b₁ u₁ → NonplaceState e₂ m₂ a b₂ u₂ → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

theorem write_trace_at_of_cases {m₁ : Bytes} {a : Args} (C : WriteCasesAt m₁ a) : WriteTraceAt m₁ a := by
  apply write_trace_at_of_paths
  intro e₁ e₂ m₂ u₁ u₂ h₁ h₂ E A w₁ w₂ B₁ B₂
  have ndEq : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  by_cases place : (slotRef m₁ a).form = formPlace
  · obtain ⟨n, t₁, v₁, t₂, v₂, p₁, p₂, c₁, c₂, m₁', m₂', r₁, r₂, pc₁, pc₂, S⟩ :=
      placed_dispatch_same h₁ h₂ E A B₁ B₂ place
    rw [← ndEq] at pc₂ r₂
    obtain ⟨k, x₁, z₁, x₂, z₂, q₁, q₂, ended, T⟩ := C.placed h₁ h₂ E A w₁ w₂ place
      (PlacedState.of_dispatch B₁ c₁ pc₁ m₁' r₁) (PlacedState.of_dispatch B₂ c₂ pc₂ m₂' r₂)
    exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, ended, SameObs.run_app p₁.run p₂.run S T⟩
  · obtain ⟨n, t₁, v₁, t₂, v₂, p₁, p₂, c₁, c₂, pc₁, pc₂, dst₁, dst₂, base₁, base₂, scope₁, scope₂, m₁', m₂', S⟩ :=
      nonplace_dispatch_same h₁ h₂ E A B₁ B₂ place
    rw [← ndEq] at pc₂
    rw [← ndEq, ← A.slot] at dst₂ base₂ m₂'
    rw [← A.scope] at scope₂
    obtain ⟨k, x₁, z₁, x₂, z₂, q₁, q₂, ended, T⟩ := C.nonplace h₁ h₂ E A w₁ w₂ place
      ⟨B₁, c₁, pc₁, dst₁, base₁, scope₁, m₁'⟩ ⟨B₂, c₂, pc₂, dst₂, base₂, scope₂, m₂'⟩
    exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, ended, SameObs.run_app p₁.run p₂.run S T⟩

theorem write_trace_of_inductive_cases (step : ∀ m a, WriteTraceIH m a → WriteCasesAt m a) :
    ∀ m a, WriteTraceAt m a := by
  have all : ∀ k (m : Bytes) (a : Args), rank m a = k → WriteTraceAt m a := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro m a eq
      apply write_trace_at_of_cases
      apply step
      intro mc ca less
      rw [eq] at less
      exact ih _ less mc ca rfl
  exact fun m a => all _ m a rfl

end Ssz.X86_64.ssz_decode_value.DecodePub
