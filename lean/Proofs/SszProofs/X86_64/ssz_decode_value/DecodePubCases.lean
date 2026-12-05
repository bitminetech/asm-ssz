import SszProofs.X86_64.ssz_decode_value.DecodePubNonplace

/-! The two-run decoder proof after dispatch. The remaining cases start at the container,
part, fixed vector or leaf path. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (DecodeMeasureTrace)
open Ssz.X86_64.ssz_level_root (nv)

structure PlacedState (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  core : Core e m a u
  pc : u.rip = pcOf dv e.link (placedTarget (nd m a))
  dst : u.regs.get .r14 = nv (slotRef m a).p
  base : u.regs.get .r15 = nv (slotRef m a).b
  scope : u.regs.get .rbp = nv (scope m a)
  size : u.regs.get .rdx = nv (nd m a).sszSize
  kind : u.regs.get .rcx = nv (nd m a).kind
  cursor : CurAt e m a u (st0 m a)

theorem PlacedState.of_dispatch {e : Env} {m : Bytes} {a : Args} {u v : Cpu}
    (B : BodyStart e m a u) (C : Core e m a v) (pc : v.rip = pcOf dv e.link (placedTarget (nd m a)))
    (mem : v.mem = u.mem) (r : v.regs = u.regs.set .rdx (nv (nd m a).sszSize)) :
    PlacedState e m a v := by
  refine ⟨C, pc, ?_, ?_, ?_, ?_, ?_, CurAt.same B.cursor mem⟩
  · rw [r, Regs.get_set_ne _ _ _ _ (by decide), B.dst]
  · rw [r, Regs.get_set_ne _ _ _ _ (by decide), B.base]
  · rw [r, Regs.get_set_ne _ _ _ _ (by decide), B.scope]
  · rw [r, Regs.get_set_same]
  · rw [r, Regs.get_set_ne _ _ _ _ (by decide), B.kind]

structure NonplaceState (e : Env) (m : Bytes) (a : Args) (u v : Cpu) : Prop where
  before : BodyStart e m a u
  core : Core e m a v
  pc : v.rip = pcOf dv e.link (nonplaceTarget (nd m a))
  dst : v.regs.get .r14 = nv (nonplaceDst (slotRef m a) (nd m a))
  base : v.regs.get .r15 = nv (nonplaceBase (slotRef m a) (nd m a))
  scope : v.regs.get .rbp = nv (scope m a)
  cursorWrite : v.mem = u.mem.writeSize .q (nv (a.cursor + 8)) (nv ((slotRef m a).p + (nd m a).valueFixed))

def PairedRest (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (u₁ u₂ : Cpu) : Prop :=
  ∃ n t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ n ∧ DPiece e₂ m₂ a u₂ v₂ t₂ n ∧
    BodyEnd e₁ e₂ m₁ m₂ a v₁ v₂ ∧
    SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd))

/-- The pair of recursive path proofs after the checked dispatcher. -/
structure MeasureCasesAt (m₁ : Bytes) (a : Args) : Prop where
  placed : ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → (slotRef m₁ a).form = formPlace →
    PlacedState e₁ m₁ a u₁ → PlacedState e₂ m₂ a u₂ → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂
  nonplace : ∀ {e₁ e₂ : Env} {m₂ : Bytes} {b₁ b₂ u₁ u₂ : Cpu},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → (slotRef m₁ a).form ≠ formPlace →
    NonplaceState e₁ m₁ a b₁ u₁ → NonplaceState e₂ m₂ a b₂ u₂ → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

abbrev MeasureCases : Prop := ∀ {m₁ a}, MeasureCasesAt m₁ a

theorem measure_trace_at_of_cases {m₁ : Bytes} {a : Args} (C : MeasureCasesAt m₁ a) : TraceAt m₁ a := by
  apply measure_trace_at_of_paths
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

theorem measure_trace_of_cases (C : MeasureCases) : DecodeMeasureTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂
  exact measure_trace_at_of_cases (C (m₁ := m₁) (a := a)) e₁ e₂ m₂ f₁ f₂ r₁ r₂

end Ssz.X86_64.ssz_decode_value.DecodePub
