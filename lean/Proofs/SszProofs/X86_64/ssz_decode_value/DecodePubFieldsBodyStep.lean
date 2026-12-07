import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsBodyPrepare
import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsAddr


/-! A paired variable-field body performs the recursive call and its observed continuation. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

inductive FieldBodyPairEnd (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (u₁ u₂ : Cpu)
    (v : Nat) (p₁ p₂ s₁ s₂ : DState) (f0 : TypeField) (rest : List TypeField) (q : Nat) : Prop where
  | done : BodyEnd e₁ e₂ m₁ m₂ a u₁ u₂ → FieldBodyPairEnd e₁ e₂ m₁ m₂ a u₁ u₂ v p₁ p₂ s₁ s₂ f0 rest q
  | next {V₁ V₂ : Nat → Val} {r₁ r₂ : DState} {j : Nat} :
      P491 e₁ m₁ a u₁ V₁ v p₁ s₁ f0 rest j (q + 1) r₁ → P491 e₂ m₂ a u₂ V₂ v p₂ s₂ f0 rest j (q + 1) r₂ →
      r₂.pos = r₁.pos → r₂.next % 2 ^ 64 = r₁.next % 2 ^ 64 → FieldBodyPairEnd e₁ e₂ m₁ m₂ a u₁ u₂ v p₁ p₂ s₁ s₂ f0 rest q

private theorem return_plain (last : Prop) [Decidable last] : ∀ i ∈ fieldBodyReturnCode last, isCall i = false := by
  intro i hi
  have plain : (fieldBodyReturnCode last).all (fun i => !isCall i) = true := by
    unfold fieldBodyReturnCode
    by_cases b : last <;> simp only [b, if_true, if_false] <;> decide
  have found := List.all_eq_true.mp plain i hi
  rwa [Bool.not_eq_true'] at found

set_option maxHeartbeats 10000000 in
theorem field_body_iter_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {V₁ V₂ : Nat → Val} {p₁ p₂ s₁ s₂ cur₁ cur₂ : DState} {f0 : TypeField} {rest : List TypeField} {v i q : Nat}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (traceIH : TraceIH m₁ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
    (start : p₂.pos = p₁.pos) (posEq : cur₂.pos = cur₁.pos) (next : cur₂.next % 2 ^ 64 = cur₁.next % 2 ^ 64)
    (L₁ : P491 e₁ m₁ a u₁ V₁ v p₁ s₁ f0 rest i q cur₁) (L₂ : P491 e₂ m₂ a u₂ V₂ v p₂ s₂ f0 rest i q cur₂) :
    ∃ n t₁ w₁ t₂ w₂, DPiece e₁ m₁ a u₁ w₁ t₁ n ∧ DPiece e₂ m₂ a u₂ w₂ t₂ n ∧
      FieldBodyPairEnd e₁ e₂ m₁ m₂ a w₁ w₂ v p₁ p₂ s₁ s₂ f0 rest q ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have kind₁ := L₁.hF.1
  have kind₂ := L₂.hF.1
  have hi₁ := L₁.hP.1
  have hi₂ := L₂.hP.1
  let f := (fsl m₁ a).get ⟨i, hi₁⟩
  have recEq := @InputsAgree.fieldRecord m₁ m₂ a A h₁.entry kind₁ i hi₁ hi₂
  have hf₁ := (@List.get_eq_getElem TypeField (fsl m₁ a) ⟨i, hi₁⟩).symm
  have hf₂ := (@List.get_eq_getElem TypeField (fsl m₂ a) ⟨i, hi₂⟩).symm.trans recEq
  obtain ⟨n, t₁, w₁, c₁, W₁, stop₁, t₂, w₂, c₂, W₂, stop₂, P₁, P₂, L, seen⟩ :=
    @field_body_prepare_same e₁ e₂ m₁ m₂ a u₁ u₂ V₁ V₂ v i q p₁ p₂ s₁ s₂ cur₁ cur₂ f0 f rest
      h₁ h₂ E A start L₁ L₂ hf₁ hf₂
  let slot : SlotRef := ⟨v + f.memOffset, v, formPlace⟩
  let scope₁ := stop₁ - u32At m₁ (p₁.pos + f.sszOffset)
  let scope₂ := stop₂ - u32At m₂ (p₂.pos + f.sszOffset)
  have site : CallSite 1322 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨tr₁, ret₁, n₁, Q₁, _, AC₁, O₁⟩ := h₁.self_call_observed h₁.regionOffStack ih₁
    (K := 2 ^ (72 * rank m₁ a)) (fun _ _ less => stepBound_child less) site L.left.point L.left.allowed
  obtain ⟨tr₂, ret₂, n₂, Q₂, _, AC₂, O₂⟩ := h₂.self_call_observed h₂.regionOffStack ih₂
    (K := 2 ^ (72 * rank m₂ a)) (fun _ _ less => stepBound_child less) site L.right.point L.right.allowed
  have eqScope : scope₂ = scope₁ := L.scopeEq
  have req₂ : CallAt e₂ m₂ a c₂ 1322 f.node slot scope₁ cur₂ := eqScope ▸ L.right.point
  have noWrite₁ : writes m₁ a = false := by simp [writes, mode₁]
  have noWrite₂ : writes m₂ a = false := by simp [writes, mode₂]
  obtain ⟨called, steps⟩ :=
    self_call_same h₁ h₂ E A traceIH site mode₁ mode₂ L.left.point req₂ posEq (fun _ => next) O₁ O₂
  obtain ⟨status, cursors⟩ := self_call_results_same h₁ h₂ E A ih₁ ih₂ noWrite₁ noWrite₂
    L.left.point req₂ posEq (fun _ => next) O₁ O₂
  have countEq : n₁ = n₂ := by rwa [Q₁.len, Q₂.len] at steps
  have front₁ := P₁.append Q₁
  have front₂ := P₂.append (countEq.symm ▸ Q₂)
  have seen := SameObs.run_app P₁.run P₂.run seen called
  have out₁ := AC₁.res
  have out₂ := AC₂.res
  cases X₁ : kid m₁ a f.node slot scope₁ cur₁ with
  | error err =>
    rw [X₁] at out₁
    obtain ⟨ax₁, fit₁, keep₁⟩ := out₁
    have good := (Ssz.Proofs.Reference.DecodeRequests2.child_err m₁ a _ _ _ _ err h₁.entry L.left.point.top X₁).1
    have ne₁ : ret₁.regs.get .rax ≠ 0 := by rw [ax₁]; exact fun eq => good ((nv_eq_lit fit₁ (by decide)).mp eq)
    have ne₂ : ret₂.regs.get .rax ≠ 0 := status ▸ ne₁
    cases X₂ : kid m₂ a f.node slot scope₂ cur₂ with
    | ok s => rw [X₂] at out₂; exact absurd out₂.1 ne₂
    | error err₂ =>
      rw [X₂] at out₂
      obtain ⟨ax₂, fit₂, keep₂⟩ := out₂
      have eq : err₂ = err := (nv_eq_lit fit₂ fit₁).mp (ax₂.symm.trans (status.symm.trans ax₁))
      subst err₂
      obtain ⟨x₁, z₁, R₁, C₁, rip₁, Rg₁, M₁, I₁⟩ := field_body_error_suffix h₁ AC₁.core AC₁.rip ne₁
      obtain ⟨x₂, z₂, R₂, C₂, rip₂, Rg₂, M₂, I₂⟩ := field_body_error_suffix h₂ AC₂.core AC₂.rip ne₂
      have O : SameObs e₁ e₂ (observe ret₁ (x₁.map Prod.snd)) (observe ret₂ (x₂.map Prod.snd)) := by
        apply ssz_subtree_root.sameObs_block (s₁ := ret₁) (s₂ := ret₂) E I₁ I₂
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> rfl
        · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
      have K₁ : KeepM e₁ m₁ a z₁.mem := by rw [M₁]; exact keep₁ noWrite₁
      have K₂ : KeepM e₂ m₂ a z₂.mem := by rw [M₂]; exact keep₂ noWrite₂
      exact ⟨_, _, _, _, _, front₁.append R₁, front₂.append R₂,
        .done (BodyEnd.refusal C₁.fr C₂.fr rip₁ rip₂ K₁ K₂ fit₁ (by rw [Rg₁, ax₁]) (by rw [Rg₂, ax₂])
          (PF.walk_err_of_kid L.left.point.top X₁) (PF.walk_err_of_kid L.right.point.top X₂)),
        SameObs.run_app front₁.run front₂.run seen O⟩
  | ok r₁ =>
    rw [X₁] at out₁
    obtain ⟨ax₁, cur₁'⟩ := out₁
    have ax₂ : ret₂.regs.get .rax = 0 := status.symm.trans ax₁
    cases X₂ : kid m₂ a f.node slot scope₂ cur₂ with
    | error err =>
      rw [X₂] at out₂
      obtain ⟨ax, fit, _⟩ := out₂
      have nz := (Ssz.Proofs.Reference.DecodeRequests2.child_err m₂ a _ _ _ _ err h₂.entry L.right.point.top X₂).1
      exact absurd ((nv_eq_lit fit (by decide)).mp (ax.symm.trans ax₂)) nz
    | ok r₂ =>
      rw [X₂] at out₂
      have ⟨pos, next'⟩ := cursors ax₁
      rw [cur₁'.pos, out₂.2.pos] at pos
      rw [cur₁'.next, out₂.2.next] at next'
      obtain ⟨x₁, z₁, k₁, R₁, C₁, I₁, A₁⟩ := field_body_ok_suffix h₁ L₁ L.left AC₁ X₁ ax₁ cur₁'
      obtain ⟨x₂, z₂, k₂, R₂, C₂, I₂, A₂⟩ := field_body_ok_suffix h₂ L₂ L.right AC₂ X₂ ax₂ out₂.2
      have len : k₂ = k₁ := by
        rw [← R₂.len, ← R₁.len, ← List.length_map (f := Prod.snd) (as := x₁),
          ← List.length_map (f := Prod.snd) (as := x₂), I₁, I₂]
      have O : SameObs e₁ e₂ (observe ret₁ (x₁.map Prod.snd)) (observe ret₂ (x₂.map Prod.snd)) := by
        apply ssz_subtree_root.sameObs_block (s₁ := ret₁) (s₂ := ret₂) E I₁ I₂ (return_plain _)
        rw [I₁] at A₁
        rw [I₂] at A₂
        have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
        rw [A₁, A₂, sp]
      have CONT : FieldBodyPairEnd e₁ e₂ m₁ m₂ a z₁ z₂ v p₁ p₂ s₁ s₂ f0 rest q := by
        cases C₁ with
        | done last FR₁ ip₁ U₁ =>
          cases C₂ with
          | done _ FR₂ ip₂ U₂ => exact .done (BodyEnd.success FR₁ FR₂ ip₁ ip₂ U₁ U₂)
          | next noLast _ _ => exact (noLast last).elim
        | next notLast saved₁ P₁ =>
          cases C₂ with
          | done last _ _ _ => exact (notLast last).elim
          | next _ saved₂ P₂ =>
            have jEq := same_field_address h₁.entry h₂.entry A kind₁ kind₂ P₁.hP.1 P₂.hP.1
              (saved₂.symm.trans (L.nextReg.trans saved₁))
            exact .next P₁ (jEq ▸ P₂) pos.symm next'.symm
      exact ⟨_, _, _, _, _, front₁.append R₁, front₂.append (len ▸ R₂), CONT, SameObs.run_app front₁.run front₂.run seen O⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
