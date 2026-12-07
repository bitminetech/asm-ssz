import SszProofs.X86_64.ssz_decode_value.DecodePubClose
import SszProofs.X86_64.ssz_decode_value.DecodePubFinish
import SszProofs.X86_64.ssz_decode_value.DecodePubRefuse

/-! Reduction of the bounded decoder trace to its paired paths after the form test and before
the final success or refusal blocks. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (DecodeMeasureTrace)
open Ssz.X86_64.ssz_level_root (nv)

def bodyStart (m : Bytes) (a : Args) : Nat :=
  if (slotRef m a).form = formPlace then 113 else 79

/-- The result of the form dispatch, with the original slot and cursor facts. -/
structure BodyStart (e : Env) (m : Bytes) (a : Args) (v : Cpu) : Prop where
  core : Core e m a v
  rip : v.rip = pcOf dv e.link (bodyStart m a)
  dst : v.regs.get .r14 = nv (slotRef m a).p
  base : v.regs.get .r15 = nv (slotRef m a).b
  scope : v.regs.get .rbp = nv (scope m a)
  form : v.regs.get .rax = nv (slotRef m a).form
  kind : v.regs.get .rcx = nv (nd m a).kind
  cursor : CurAt e m a v (st0 m a)

theorem BodyStart.of_dispatch {e : Env} {m : Bytes} {a : Args} {u v : Cpu}
    (A : At74 e m a u) (C : Core e m a v) (pc : v.rip = pcOf dv e.link (bodyStart m a))
    (read : v.mem = u.mem) (regs : v.regs = u.regs) : BodyStart e m a v :=
  ⟨C, pc, by rw [regs, A.dst], by rw [regs, A.base], by rw [regs, A.scope], by rw [regs, A.form],
    by rw [regs, A.kind], CurAt.same A.cursor read⟩

/-- The shared outcome selects the last block of both measurement runs. -/
inductive BodyEnd (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (v₁ v₂ : Cpu) : Prop where
  | success {s₁ s₂ : DState} :
      Core e₁ m₁ a v₁ → Core e₂ m₂ a v₂ →
      v₁.rip = pcOf dv e₁.link 1994 → v₂.rip = pcOf dv e₂.link 1994 →
      CurAt e₁ m₁ a v₁ s₁ → CurAt e₂ m₂ a v₂ s₂ →
      BodyEnd e₁ e₂ m₁ m₂ a v₁ v₂
  | refusal {c : Nat} :
      Fr e₁ a v₁ → Fr e₂ a v₂ →
      v₁.rip = pcOf dv e₁.link 2131 → v₂.rip = pcOf dv e₂.link 2131 →
      KeepM e₁ m₁ a v₁.mem → KeepM e₂ m₂ a v₂.mem →
      c < 2 ^ 64 → v₁.regs.get .rax = nv c → v₂.regs.get .rax = nv c →
      walk m₁ a = .error c → walk m₂ a = .error c →
      BodyEnd e₁ e₂ m₁ m₂ a v₁ v₂

/-- The remaining paired execution from the form branch to success or rollback. -/
def MeasurePathsAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → BodyStart e₁ m₁ a u₁ → BodyStart e₂ m₂ a u₂ →
    ∃ n t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ n ∧ DPiece e₂ m₂ a u₂ v₂ t₂ n ∧
      BodyEnd e₁ e₂ m₁ m₂ a v₁ v₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd))

abbrev MeasurePaths : Prop := ∀ {m₁ a}, MeasurePathsAt m₁ a

theorem measure_trace_at_of_paths {m₁ : Bytes} {a : Args} (P : MeasurePathsAt m₁ a) : TraceAt m₁ a := by
  apply measure_trace_at_of_body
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
        finish_same h₁ h₂ E A C₁ C₂ pc₁' pc₂' cur₁ cur₂ mode₁ mode₂
      exact ⟨_, _, _, _, _, front₁.append f₁, front₂.append f₂, ex₁, ex₂,
        SameObs.run_app front₁.run front₂.run front U⟩
  | refusal F₁ F₂ pc₁' pc₂' K₁ K₂ fit ax₁ ax₂ bad₁ bad₂ =>
      obtain ⟨t₁, g₁, t₂, g₂, f₁, f₂, ex₁, ex₂, U⟩ :=
        refuse_same h₁ h₂ E F₁ F₂ pc₁' pc₂' K₁ K₂ fit ax₁ ax₂ bad₁ bad₂
      exact ⟨_, _, _, _, _, front₁.append f₁, front₂.append f₂, ex₁, ex₂,
        SameObs.run_app front₁.run front₂.run front U⟩

theorem measure_trace_of_paths (P : MeasurePaths) : DecodeMeasureTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂
  exact measure_trace_at_of_paths (P (m₁ := m₁) (a := a)) e₁ e₂ m₂ f₁ f₂ r₁ r₂

end Ssz.X86_64.ssz_decode_value.DecodePub
