import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsBranch

/-! Containers without variable fields complete after the first pass. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_decode_value.PF (fsl fv fa)

def ContainerVariableAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {v i₁ i₂ : Nat} {V₁ V₂ : Nat → Val} {p₁ p₂ s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → p₂.pos = p₁.pos → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    P46 e₁ m₁ a u₁ V₁ v p₁ s₁ i₁ → P46 e₂ m₂ a u₂ V₂ v p₂ s₂ i₂ →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

private theorem first_branch_plain (m : Bytes) (a : Args) (p s : DState) :
    ∀ i ∈ fieldsFirstBranchCode m a p s, isCall i = false := by
  intro i hi
  have plain : (fieldsFirstBranchCode m a p s).all (fun i => !isCall i) = true := by
    unfold fieldsFirstBranchCode
    by_cases var : fv m a (nd m a).length = 0 <;> by_cases scopeEq : scope m a = s.pos - p.pos <;>
      simp only [var, scopeEq, if_true, if_false] <;> decide
  have found := List.all_eq_true.mp plain i hi
  rwa [Bool.not_eq_true'] at found

set_option maxHeartbeats 5000000 in
theorem container_of_variable_fields {m₁ : Bytes} {a : Args}
    (tail : ContainerVariableAt m₁ a) : ContainerAfterFirstPassAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ v V₁ V₂ p₁ p₂ s₁ s₂ h₁ h₂ E A mode₁ mode₂ firstPos pos next L₁ L₂
  have kind₁ := L₁.hF.1
  have kind₂ := L₂.hF.1
  obtain ⟨t₁, v₁, P₁, C₁, I₁, A₁⟩ := fields_first_exit_run h₁ kind₁ L₁
  obtain ⟨t₂, v₂, P₂, C₂, I₂, A₂⟩ := fields_first_exit_run h₂ kind₂ L₂
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  have head : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [I₁] at A₁
      rw [I₂] at A₂
      rw [A₁, A₂, sp]
  apply paired_prefix P₁ P₂ head
  obtain ⟨x₁, z₁, n₁, Q₁, B₁, J₁, K₁⟩ := fields_first_branch_run h₁ kind₁ L₁ C₁
  obtain ⟨x₂, z₂, n₂, Q₂, B₂, J₂, K₂⟩ := fields_first_branch_run h₂ kind₂ L₂ C₂
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have first : fv m₂ a (nd m₂ a).length = fv m₁ a (nd m₁ a).length := by
    rw [node]
    exact A.firstVariable h₁.entry kind₁ (by rw [PF.fsl_len])
  have code : fieldsFirstBranchCode m₂ a p₂ s₂ = fieldsFirstBranchCode m₁ a p₁ s₁ := by
    unfold fieldsFirstBranchCode
    rw [first, A.scope, firstPos, pos]
  rw [code] at J₂
  have len : n₂ = n₁ := by
    rw [← Q₂.len, ← Q₁.len, ← List.length_map (f := Prod.snd) (as := x₁),
      ← List.length_map (f := Prod.snd) (as := x₂), J₁, J₂]
  have S : SameObs e₁ e₂ (observe v₁ (x₁.map Prod.snd)) (observe v₂ (x₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E J₁ J₂ (first_branch_plain m₁ a p₁ s₁)
    rw [J₁] at K₁
    rw [J₂] at K₂
    rw [K₁, K₂]
  apply paired_prefix Q₁ (len ▸ Q₂) S
  have span : scope m₂ a = s₂.pos - p₂.pos ↔ scope m₁ a = s₁.pos - p₁.pos := by rw [A.scope, firstPos, pos]
  cases B₁ with
  | fixedOk none₁ size₁ C₁ ip₁ U₁ =>
    cases B₂ with
    | fixedOk _ _ C₂ ip₂ U₂ =>
      refine ⟨0, [], z₁, [], z₂, MerkleRec.Piece.nil z₁, MerkleRec.Piece.nil z₂, BodyEnd.success C₁ C₂ ip₁ ip₂ U₁ U₂, ?_⟩
      simpa [observe] using SameObs.nil e₁ e₂
    | fixedScope _ bad _ _ _ _ => exact (bad (span.mpr size₁)).elim
    | vars var₂ _ => exact (var₂ (first.trans none₁)).elim
  | fixedScope none₁ bad₁ C₁ ip₁ U₁ X₁ =>
    cases B₂ with
    | fixedOk _ size₂ _ _ _ => exact (bad₁ (span.mp size₂)).elim
    | fixedScope _ _ C₂ ip₂ U₂ _ =>
      exact paired_refusal_stub h₁ h₂ E A C₁ C₂ U₁ U₂ mode₁ mode₂ ip₁ ip₂ X₁
        (by decide) i2028_l i2033_l (by decide) (by rw [offset_eq]; rfl)
    | vars var₂ _ => exact (var₂ (first.trans none₁)).elim
  | vars var₁ L₁ =>
    cases B₂ with
    | fixedOk none₂ _ _ _ _ => exact (var₁ (first.symm.trans none₂)).elim
    | fixedScope none₂ _ _ _ _ _ => exact (var₁ (first.symm.trans none₂)).elim
    | vars _ L₂ => exact tail h₁ h₂ E A mode₁ mode₂ firstPos pos next L₁ L₂

end Ssz.X86_64.ssz_decode_value.DecodePub
