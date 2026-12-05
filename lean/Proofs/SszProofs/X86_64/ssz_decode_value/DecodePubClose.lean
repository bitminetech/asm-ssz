import SszProofs.X86_64.ssz_decode_value.DecodePubHead
import SszProofs.X86_64.ssz_decode_value.DecodePubLeave

/-! The two-run decoder body suffices for the bounded measurement trace contract. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (bmachine DecodeMeasureTrace decodePublicBytes)

/-- The bounded measurement trace at one reference entry. -/
def TraceAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ (e₁ e₂ : Env) (m₂ : Bytes) (f₁ f₂ : Cpu) (r₁ r₂ : Ssz.Contract.Run),
    entry m₁ a → entry m₂ a → bmachine.admissible e₁ m₁ a → bmachine.admissible e₂ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → SameEnv e₁ e₂ →
    (∀ p, decodePublicBytes m₁ a p → m₁ p = m₂ p) →
    Exec e₁ f₁ r₁ → Exec e₂ f₂ r₂ → SameRun r₁ r₂

private theorem setup_measure {e : Env} {m : Bytes} {a : Args} (he : entry m a)
    (hadm : bmachine.admissible e m a) (hz : ctxWrite m a.ctx = 0) : Setup e m a := by
  have noWrites : writes m a = false := by simp [writes, hz]
  refine ⟨he, admissible_sub ?_ ?_ hadm.1, hadm.2⟩
  · intro p hp
    rcases hp with read | ⟨w, _⟩
    · exact Or.inl read
    · simp [noWrites] at w
  · intro p hp
    rcases hp with cur | ⟨w, _⟩
    · exact Or.inl cur
    · simp [noWrites] at w

/-- Paired body executions between label 74 and the start of LEAVE. -/
def MeasureBodyAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → At74 e₁ m₁ a u₁ → At74 e₂ m₂ a u₂ →
    ∃ n t₁ g₁ t₂ g₂, DPiece e₁ m₁ a u₁ g₁ t₁ n ∧ DPiece e₂ m₂ a u₂ g₂ t₂ n ∧
      Exit e₁ g₁ ∧ Exit e₂ g₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd))

abbrev MeasureBody : Prop := ∀ {m₁ a}, MeasureBodyAt m₁ a

theorem measure_trace_at_of_body {m₁ : Bytes} {a : Args} (B : MeasureBodyAt m₁ a) : TraceAt m₁ a := by
  intro e₁ e₂ m₂ f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ hz₁ hz₂ E ag ex₁ ex₂
  have h₁ := setup_measure he₁ adm₁ hz₁
  have h₂ := setup_measure he₂ adm₂ hz₂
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

theorem measure_trace_of_body (B : MeasureBody) : DecodeMeasureTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂
  exact measure_trace_at_of_body (B (m₁ := m₁) (a := a)) e₁ e₂ m₂ f₁ f₂ r₁ r₂

end Ssz.X86_64.ssz_decode_value.DecodePub
