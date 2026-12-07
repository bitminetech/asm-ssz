import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsSpanLoop

/-! A valid writer entry rules out the first-pass and span refusals. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

def ContainerAfterFirstWriteAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {v : Nat} {V₁ V₂ : Nat → Val} {p₁ p₂ s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true → p₂.pos = p₁.pos → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    P41 e₁ m₁ a u₁ V₁ v p₁ (nd m₁ a).length s₁ → P41 e₂ m₂ a u₂ V₂ v p₂ (nd m₂ a).length s₂ →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

def ContainerVariableWriteAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {v i₁ i₂ : Nat} {V₁ V₂ : Nat → Val} {p₁ p₂ s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true → p₂.pos = p₁.pos → s₂.pos = s₁.pos →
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
theorem container_write_of_variable_fields {m₁ : Bytes} {a : Args}
    (tail : ContainerVariableWriteAt m₁ a) : ContainerAfterFirstWriteAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ v V₁ V₂ p₁ p₂ s₁ s₂ h₁ h₂ E A wr₁ wr₂ firstPos pos next L₁ L₂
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
  cases B₁ with
  | fixedOk none₁ _ C₁ ip₁ U₁ =>
    cases B₂ with
    | fixedOk _ _ C₂ ip₂ U₂ =>
      refine ⟨0, [], z₁, [], z₂, MerkleRec.Piece.nil z₁, MerkleRec.Piece.nil z₂,
        BodyEnd.success C₁ C₂ ip₁ ip₂ U₁ U₂, ?_⟩
      simpa [observe] using SameObs.nil e₁ e₂
    | fixedScope _ _ _ _ _ bad => exact (h₂.pf_noerr wr₂ bad).elim
    | vars var₂ _ => exact (var₂ (first.trans none₁)).elim
  | fixedScope _ _ _ _ _ bad => exact (h₁.pf_noerr wr₁ bad).elim
  | vars var₁ L₁ =>
    cases B₂ with
    | fixedOk none₂ _ _ _ _ => exact (var₁ (first.symm.trans none₂)).elim
    | fixedScope _ _ _ _ _ bad => exact (h₂.pf_noerr wr₂ bad).elim
    | vars _ L₂ => exact tail h₁ h₂ E A wr₁ wr₂ firstPos pos next L₁ L₂

def ContainerSpansWriteAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {v i : Nat} {V₁ V₂ : Nat → Val}
    {p₁ p₂ s₁ s₂ : DState} {f : TypeField} {rest₁ rest₂ : List TypeField},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ → InputsAgree m₁ m₂ a →
    writes m₁ a = true → writes m₂ a = true → p₂.pos = p₁.pos → s₂.pos = s₁.pos →
    s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
    P47 e₁ m₁ a u₁ V₁ v p₁ s₁ f rest₁ i i 0 → P47 e₂ m₂ a u₂ V₂ v p₂ s₂ f rest₂ i i 0 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

set_option maxHeartbeats 3500000 in
private theorem first_field_index_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {v i₁ i₂ : Nat} {V₁ V₂ : Nat → Val} {p₁ p₂ s₁ s₂ : DState}
    (h : entry m₁ a) (A : InputsAgree m₁ m₂ a)
    (P₁ : P46 e₁ m₁ a u₁ V₁ v p₁ s₁ i₁) (P₂ : P46 e₂ m₂ a u₂ V₂ v p₂ s₂ i₂) : i₂ = i₁ := by
  have fields := A.fieldList h P₁.hF.1
  by_cases lt : i₂ < i₁
  · have l₁ : i₂ < (fsl m₁ a).length := by have := P₁.hi; omega
    have eq := @InputsAgree.fieldRecord m₁ m₂ a A h P₁.hF.1 i₂ l₁ P₂.hi
    simp only [List.get_eq_getElem] at eq
    have inactive := P₁.hb i₂ l₁ lt
    have : true = false := P₂.hv.symm.trans ((congrArg fieldVariable eq).trans inactive)
    exact Bool.noConfusion this
  · by_cases gt : i₁ < i₂
    · have l₂ : i₁ < (fsl m₂ a).length := by have := P₂.hi; omega
      have eq := @InputsAgree.fieldRecord m₁ m₂ a A h P₁.hF.1 i₁ P₁.hi l₂
      simp only [List.get_eq_getElem] at eq
      have inactive := P₂.hb i₁ l₂ gt
      have : true = false := P₁.hv.symm.trans ((congrArg fieldVariable eq).symm.trans inactive)
      exact Bool.noConfusion this
    · omega

private theorem first_offset_plain (m : Bytes) (p s : DState) (f : TypeField) :
    ∀ i ∈ fields_first_gate_code m p s f, isCall i = false := by
  intro i hi
  have plain : (fields_first_gate_code m p s f).all (fun i => !isCall i) = true := by
    unfold fields_first_gate_code
    by_cases first : u32At m (p.pos + f.sszOffset) = s.pos - p.pos <;>
      simp only [first, if_true, if_false] <;> decide
  have found := List.all_eq_true.mp plain i hi
  rwa [Bool.not_eq_true'] at found

set_option maxHeartbeats 5500000 in
theorem container_write_of_span_validator {m₁ : Bytes} {a : Args}
    (tail : ContainerSpansWriteAt m₁ a) : ContainerVariableWriteAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ v i₁ i₂ V₁ V₂ p₁ p₂ s₁ s₂ h₁ h₂ E A wr₁ wr₂ initialPos posEq next P₁ P₂
  have same := @first_field_index_same e₁ e₂ m₁ m₂ a u₁ u₂ v i₁ i₂ V₁ V₂ p₁ p₂ s₁ s₂ h₁.entry A P₁ P₂
  subst i₂
  have kind₁ := P₁.hF.1
  have kind₂ := P₂.hF.1
  let f := (fsl m₁ a).get ⟨i₁, P₁.hi⟩
  have recEq := @InputsAgree.fieldRecord m₁ m₂ a A h₁.entry kind₁ i₁ P₁.hi P₂.hi
  have hf₁ := (@List.get_eq_getElem TypeField (fsl m₁ a) ⟨i₁, P₁.hi⟩).symm
  have hf₂ := (@List.get_eq_getElem TypeField (fsl m₂ a) ⟨i₁, P₂.hi⟩).symm.trans recEq
  have hof := PF.offFit h₁.entry kind₁ P₁.hF P₁.pos P₁.pe i₁ P₁.hi P₁.hv
  have readEq : u32At m₂ (p₂.pos + f.sszOffset) = u32At m₁ (p₁.pos + f.sszOffset) := by
    rw [initialPos]
    apply A.offset32
    exact hof
  obtain ⟨t₁, v₁, n₁, Q₁, C₁, I₁, O₁⟩ := @fields_first_gate_run e₁ m₁ a u₁ V₁ v p₁ s₁ i₁ f h₁ kind₁ P₁ hf₁
  obtain ⟨t₂, v₂, n₂, Q₂, C₂, I₂, O₂⟩ := @fields_first_gate_run e₂ m₂ a u₂ V₂ v p₂ s₂ i₁ f h₂ kind₂ P₂ hf₂
  have code : fields_first_gate_code m₂ p₂ s₂ f = fields_first_gate_code m₁ p₁ s₁ f := by
    unfold fields_first_gate_code
    rw [readEq, posEq, initialPos]
  rw [code] at I₂
  have len : n₂ = n₁ := by
    rw [← Q₂.len, ← Q₁.len, ← List.length_map (f := Prod.snd) (as := t₁),
      ← List.length_map (f := Prod.snd) (as := t₂), I₁, I₂]
  have O : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ (first_offset_plain m₁ p₁ s₁ f)
    rw [I₁] at O₁
    rw [I₂] at O₂
    rw [O₁, O₂]
    have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
    unfold fields_first_gate_access
    rw [readEq, posEq, initialPos, A.fieldAddr h₁.entry, sp]
  apply paired_prefix Q₁ (len ▸ Q₂) O
  cases C₁ with
  | bad _ _ _ bad₁ => exact (h₁.pf_noerr wr₁ bad₁).elim
  | good _ F₁ =>
    cases C₂ with
    | bad _ _ _ bad₂ => exact (h₂.pf_noerr wr₂ bad₂).elim
    | good _ F₂ => exact tail h₁ h₂ E A wr₁ wr₂ initialPos posEq next F₁ F₂

private theorem span_plain (bad last : Prop) [Decidable bad] [Decidable last] :
    ∀ i ∈ spanTailCode bad last, isCall i = false := by
  intro i hi
  have allPlain : (spanTailCode bad last).all (fun i => !isCall i) = true := by
    unfold spanTailCode
    by_cases b : bad <;> by_cases l : last <;> simp only [b, l, if_true, if_false] <;> decide
  have found := List.all_eq_true.mp allPlain i hi
  rwa [Bool.not_eq_true'] at found

set_option maxHeartbeats 10000000 in
theorem field_span_write_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {V₁ V₂ : Nat → Val}
    {p₁ p₂ s₁ s₂ : DState} {f0 : TypeField} {rest : List TypeField} {v i0 i q : Nat}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (wr₁ : writes m₁ a = true) (wr₂ : writes m₂ a = true) (posEq : p₂.pos = p₁.pos)
    (L₁ : P47 e₁ m₁ a u₁ V₁ v p₁ s₁ f0 rest i0 i q) (L₂ : P47 e₂ m₂ a u₂ V₂ v p₂ s₂ f0 rest i0 i q) :
    ∃ n t₁ z₁ t₂ z₂, DPiece e₁ m₁ a u₁ z₁ t₁ n ∧ DPiece e₂ m₂ a u₂ z₂ t₂ n ∧
      SpanPairEnd e₁ e₂ m₁ m₂ a z₁ z₂ v p₁ p₂ s₁ s₂ f0 rest i0 q ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have kind₁ := L₁.hF.1
  have kind₂ := L₂.hF.1
  have hi₁ := L₁.hP.1
  have hi₂ := L₂.hP.1
  have len : i < (nd m₁ a).length := by rwa [← PF.fsl_len]
  let f := (fsl m₁ a).get ⟨i, hi₁⟩
  have recEq := @InputsAgree.fieldRecord m₁ m₂ a A h₁.entry kind₁ i hi₁ hi₂
  have hf₁ := (@List.get_eq_getElem TypeField (fsl m₁ a) ⟨i, hi₁⟩).symm
  have hf₂ := (@List.get_eq_getElem TypeField (fsl m₂ a) ⟨i, hi₂⟩).symm.trans recEq
  have B₁ : NextEndFacts e₁ m₁ a V₁ p₁ := ⟨kind₁, L₁.l58, L₁.l68, L₁.hoff⟩
  have B₂ : NextEndFacts e₂ m₂ a V₂ p₂ := ⟨kind₂, L₂.l58, L₂.l68, L₂.hoff⟩
  obtain ⟨n, t₁, v₁, t₂, v₂, P₁, P₂, C₁, C₂, r8, r9, obs⟩ :=
    next_end_same h₁ h₂ E A ne1097 L₁.fs L₂.fs B₁ B₂ L₁.rip L₂.rip len L₁.l48 L₂.l48 L₁.rbp L₂.rbp posEq
  obtain ⟨x₁, z₁, Q₁, D₁, I₁, O₁⟩ := @field_span_read_run e₁ m₁ a u₁ v₁ V₁ v i0 i q p₁ s₁ f0 f rest h₁ kind₁ L₁ C₁ hf₁
  obtain ⟨x₂, z₂, Q₂, D₂, I₂, O₂⟩ := @field_span_read_run e₂ m₂ a u₂ v₂ V₂ v i0 i q p₂ s₂ f0 f rest h₂ kind₂ L₂ C₂ hf₂
  have S : SameObs e₁ e₂ (observe v₁ (x₁.map Prod.snd)) (observe v₂ (x₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E I₁ I₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> rfl
    · rw [I₁] at O₁
      rw [I₂] at O₂
      have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
      rw [O₁, O₂, A.fieldAddr h₁.entry, sp, posEq]
  have pQ₁ := P₁.append Q₁
  have pQ₂ := P₂.append Q₂
  have front := SameObs.run_app P₁.run P₂.run obs S
  have M₁ := @field_span_bounds e₁ m₁ a u₁ v₁ z₁ V₁ v i0 i q p₁ s₁ f0 f rest h₁ kind₁ L₁ C₁ D₁ hf₁
  have M₂ := @field_span_bounds e₂ m₂ a u₂ v₂ z₂ V₂ v i0 i q p₂ s₂ f0 f rest h₂ kind₂ L₂ C₂ D₂ hf₂
  have r8Eq : z₂.regs.get .r8 = z₁.regs.get .r8 := D₂.r8.trans (r8.trans D₁.r8.symm)
  have r9Eq : z₂.regs.get .r9 = z₁.regs.get .r9 := D₂.r9.trans (r9.trans D₁.r9.symm)
  have sameStop := (nv_eq_lit M₂.stopFit M₁.stopFit).mp (M₂.stopReg.symm.trans (r9Eq.trans M₁.stopReg))
  have startFit₁ : u32At m₁ (p₁.pos + f.sszOffset) < 2 ^ 64 := by have := PF.u32_lt m₁ (p₁.pos + f.sszOffset); omega
  have startFit₂ : u32At m₂ (p₂.pos + f.sszOffset) < 2 ^ 64 := by have := PF.u32_lt m₂ (p₂.pos + f.sszOffset); omega
  have region₁ := L₁.hoff _ hi₁ L₁.hP.2.1
  have sameStart : u32At m₂ (p₂.pos + f.sszOffset) = u32At m₁ (p₁.pos + f.sszOffset) := by
    rw [posEq]; exact A.offset32 region₁
  obtain ⟨y₁, k₁, a₁, R₁, T₁, J₁, B₁'⟩ := field_span_tail_run h₁ h₁.regionOffStack L₁ D₁.fs D₁.r14 D₁.rbp D₁.pc
    M₁.stopReg D₁.start M₁.qlt M₁.start rfl M₁.stopFit startFit₁ M₁.last M₁.next
  obtain ⟨y₂, k₂, a₂, R₂, T₂, J₂, B₂'⟩ := field_span_tail_run h₂ h₂.regionOffStack L₂ D₂.fs D₂.r14 D₂.rbp D₂.pc
    M₂.stopReg D₂.start M₂.qlt M₂.start rfl M₂.stopFit startFit₂ M₂.last M₂.next
  simp only [sameStop, sameStart] at J₂ B₂'
  have lenEq : a₂ = a₁ := by
    rw [← R₂.len, ← R₁.len, ← List.length_map (f := Prod.snd) (as := y₁),
      ← List.length_map (f := Prod.snd) (as := y₂), J₁, J₂]
  have U : SameObs e₁ e₂ (observe z₁ (y₁.map Prod.snd)) (observe z₂ (y₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := z₁) (s₂ := z₂) E J₁ J₂ (span_plain _ _)
    rw [J₁] at B₁'
    rw [J₂] at B₂'
    rw [B₁', B₂']
    have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
    unfold spanTailAccess
    rw [sp]
  have head₁ := pQ₁.append R₁
  have head₂ := pQ₂.append (lenEq ▸ R₂)
  have seen := SameObs.run_app pQ₁.run pQ₂.run front U
  cases T₁ with
  | past _ _ _ _ bad | unordered _ _ _ _ bad => exact (h₁.pf_noerr wr₁ bad).elim
  | done _ last F₁ =>
    cases T₂ with
    | past _ _ _ _ bad | unordered _ _ _ _ bad => exact (h₂.pf_noerr wr₂ bad).elim
    | done _ _ F₂ => exact ⟨_, _, _, _, _, head₁, head₂, .done F₁ F₂, seen⟩
    | next _ notLast _ _ => exact (notLast last).elim
  | next _ notLast nr₁ F₁ =>
    cases T₂ with
    | past _ _ _ _ bad | unordered _ _ _ _ bad => exact (h₂.pf_noerr wr₂ bad).elim
    | done _ last _ => exact (notLast last).elim
    | next _ _ nr₂ F₂ =>
      have jEq := same_field_address h₁.entry h₂.entry A kind₁ kind₂ F₁.hP.1 F₂.hP.1 (nr₂.symm.trans (r8Eq.trans nr₁))
      exact ⟨_, _, _, _, _, head₁, head₂, .next F₁ (jEq ▸ F₂), seen⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
