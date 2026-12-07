import SszProofs.X86_64.ssz_decode_value.DecodePubVector
import SszProofs.X86_64.ssz_decode_value.DecodePubPartHead

/-! The remaining composite paths, reached with public region addresses, codec scope and
matching live cursor words. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (DecodeMeasureTrace)
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt FieldsAt)

structure FieldsState (e : Env) (m : Bytes) (a : Args) (u : Cpu) (v : Nat) (s : DState) : Prop where
  core : Core e m a u
  pc : u.rip = pcOf dv e.link 842
  atFields : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v s
  dest : u.regs.get .r14 = nv v
  scope : u.regs.get .rbp = nv (scope m a)
  cursor : CurAt e m a u s

/-- The paired part and container algorithms. The trace induction hypothesis accounts for
the actual executions of their smaller child calls. -/
structure CompositeCasesAt (m₁ : Bytes) (a : Args) : Prop where
  part : ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → PartState e₁ m₁ a u₁ r b s₁ → PartState e₂ m₂ a u₂ r b s₂ →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂
  fields : ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {v : Nat} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → FieldsState e₁ m₁ a u₁ v s₁ → FieldsState e₂ m₂ a u₂ v s₂ →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

set_option maxHeartbeats 2000000 in
theorem measure_trace_of_composites (functional : specW.Equal .x86_64 stepBound machineW)
    (P : ∀ m a, TraceIH m a → CompositeCasesAt m a) : DecodeMeasureTrace := by
  have runs (m : Bytes) (a : Args) : IH stepBound m a := by
    intro mc ca less entry e adm
    exact functional e mc ca entry adm
  apply measure_trace_of_inductive_cases
  intro m₁ a H
  have Q := P m₁ a H
  constructor
  · intro e₁ e₂ m₂ u₁ u₂ h₁ h₂ E A w₁ w₂ place goal B₁ B₂
    have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
    have place₂ : (slotRef m₂ a).form = formPlace := by rwa [A.slot]
    have posEq : (st0 m₂ a).pos = (st0 m₁ a).pos := A.cursorPos
    have nextEq : (st0 m₂ a).next % 2 ^ 64 = (st0 m₁ a).next % 2 ^ 64 := by
      change next m₂ a % 2 ^ 64 = next m₁ a % 2 ^ 64
      rw [A.cursorNext place]
    by_cases z : (nd m₁ a).sszSize = 0
    · have z₂ : (nd m₂ a).sszSize = 0 := by rwa [node]
      exact Q.part h₁ h₂ E A w₁ w₂ posEq nextEq
        ⟨B₁.core, by simpa [placedTarget, z] using B₁.pc, Or.inr ⟨place, z, rfl, rfl, rfl⟩,
          B₁.dst, B₁.base, B₁.scope, B₁.cursor⟩
        ⟨B₂.core, by simpa [placedTarget, z₂] using B₂.pc,
          Or.inr ⟨place₂, z₂, by rw [A.slot], by rw [A.slot], rfl⟩,
          by rw [B₂.dst, A.slot], by rw [B₂.base, A.slot], B₂.scope, B₂.cursor⟩
    · by_cases c : (nd m₁ a).kind = kindContainer
      · have z₂ : (nd m₂ a).sszSize ≠ 0 := by rwa [node]
        have c₂ : (nd m₂ a).kind = kindContainer := by rwa [node]
        exact Q.fields h₁ h₂ E A w₁ w₂ posEq nextEq
          ⟨B₁.core, by simpa [placedTarget, z, c] using B₁.pc, ⟨c, rfl, Or.inr ⟨place, z, rfl⟩⟩,
            B₁.dst, B₁.scope, B₁.cursor⟩
          ⟨B₂.core, by simpa [placedTarget, z₂, c₂] using B₂.pc, ⟨c₂, by rw [A.slot], Or.inr ⟨place₂, z₂, rfl⟩⟩,
            by rw [B₂.dst, A.slot], B₂.scope, B₂.cursor⟩
      · have vec : (nd m₁ a).kind = kindVector := goal.resolve_left z |>.resolve_left c
        exact fixed_vector_case h₁ h₂ E A (runs m₁ a) (runs m₂ a) H B₁ B₂ place z vec w₁ w₂
  · intro e₁ e₂ m₂ b₁ b₂ u₁ u₂ h₁ h₂ E A w₁ w₂ np B₁ B₂
    have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
    have np₂ : (slotRef m₂ a).form ≠ formPlace := by rwa [A.slot]
    let s₁ := { st0 m₁ a with next := (slotRef m₁ a).p + (nd m₁ a).valueFixed }
    let s₂ := { st0 m₂ a with next := (slotRef m₂ a).p + (nd m₂ a).valueFixed }
    have c₁ : CurAt e₁ m₁ a u₁ s₁ := h₁.pa_cur_next B₁.before.cursor B₁.cursorWrite
    have c₂ : CurAt e₂ m₂ a u₂ s₂ := h₂.pa_cur_next B₂.before.cursor B₂.cursorWrite
    have posEq : s₂.pos = s₁.pos := A.cursorPos
    have nextEq : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 := by
      change ((slotRef m₂ a).p + (nd m₂ a).valueFixed) % 2 ^ 64 = _
      rw [A.slot, node]
    by_cases container : (nd m₁ a).kind = kindContainer
    · have container₂ : (nd m₂ a).kind = kindContainer := by rwa [node]
      exact Q.fields h₁ h₂ E A w₁ w₂ posEq nextEq
        ⟨B₁.core, by simpa [nonplaceTarget, container] using B₁.pc, ⟨container, rfl, Or.inl ⟨np, rfl⟩⟩,
          by simpa [nonplaceDst, container] using B₁.dst, B₁.scope, c₁⟩
        ⟨B₂.core, by simpa [nonplaceTarget, container₂] using B₂.pc,
          ⟨container₂, by rw [A.slot], Or.inl ⟨np₂, rfl⟩⟩,
          by simpa [nonplaceDst, container₂, A.slot] using B₂.dst, B₂.scope, c₂⟩
    · have container₂ : (nd m₂ a).kind ≠ kindContainer := by rwa [node]
      exact Q.part h₁ h₂ E A w₁ w₂ posEq nextEq
        ⟨B₁.core, by simpa [nonplaceTarget, container] using B₁.pc, Or.inl ⟨np, container, rfl, rfl, rfl⟩,
          by simpa [nonplaceDst, container] using B₁.dst, by simpa [nonplaceBase, container] using B₁.base, B₁.scope, c₁⟩
        ⟨B₂.core, by simpa [nonplaceTarget, container₂] using B₂.pc,
          Or.inl ⟨np₂, container₂, by rw [A.slot], by rw [A.slot], rfl⟩,
          by simpa [nonplaceDst, container₂, A.slot] using B₂.dst, by simpa [nonplaceBase, container₂, A.slot] using B₂.base,
          B₂.scope, c₂⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
