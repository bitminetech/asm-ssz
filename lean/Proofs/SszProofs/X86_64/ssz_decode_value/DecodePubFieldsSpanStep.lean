import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsSpanBounds
import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsAddr
import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsNextEnd

/-! A paired variable-field span check either refuses identically or advances validation. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

inductive SpanPairEnd (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (u₁ u₂ : Cpu) (base : Nat)
    (p₁ p₂ s₁ s₂ : DState) (f0 : TypeField) (rest : List TypeField) (i0 q : Nat) : Prop where
  | refusal : BodyEnd e₁ e₂ m₁ m₂ a u₁ u₂ → SpanPairEnd e₁ e₂ m₁ m₂ a u₁ u₂ base p₁ p₂ s₁ s₂ f0 rest i0 q
  | done {V₁ V₂ : Nat → Val} : P49 e₁ m₁ a u₁ V₁ base p₁ s₁ f0 rest i0 → P49 e₂ m₂ a u₂ V₂ base p₂ s₂ f0 rest i0 →
      SpanPairEnd e₁ e₂ m₁ m₂ a u₁ u₂ base p₁ p₂ s₁ s₂ f0 rest i0 q
  | next {V₁ V₂ : Nat → Val} {j : Nat} :
      P47 e₁ m₁ a u₁ V₁ base p₁ s₁ f0 rest i0 j (q + 1) → P47 e₂ m₂ a u₂ V₂ base p₂ s₂ f0 rest i0 j (q + 1) →
      SpanPairEnd e₁ e₂ m₁ m₂ a u₁ u₂ base p₁ p₂ s₁ s₂ f0 rest i0 q

private theorem span_plain (bad last : Prop) [Decidable bad] [Decidable last] :
    ∀ i ∈ spanTailCode bad last, isCall i = false := by
  intro i hi
  have allPlain : (spanTailCode bad last).all (fun i => !isCall i) = true := by
    unfold spanTailCode
    by_cases b : bad <;> by_cases l : last <;> simp only [b, l, if_true, if_false] <;> decide
  have found := List.all_eq_true.mp allPlain i hi
  rwa [Bool.not_eq_true'] at found

set_option maxHeartbeats 10000000 in
theorem field_span_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {V₁ V₂ : Nat → Val}
    {p₁ p₂ s₁ s₂ : DState} {f0 : TypeField} {rest : List TypeField} {v i0 i q : Nat}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (w₁ : ctxWrite m₁ a.ctx = 0) (w₂ : ctxWrite m₂ a.ctx = 0) (posEq : p₂.pos = p₁.pos)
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
  have badEq : stopOf m₂ p₂.pos (scope m₂ a) (f0 :: rest) q < u32At m₂ (p₂.pos + f.sszOffset) ↔
    stopOf m₁ p₁.pos (scope m₁ a) (f0 :: rest) q < u32At m₁ (p₁.pos + f.sszOffset) := by rw [sameStop, sameStart]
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
  | past bad last F₁ ip₁ badWalk =>
    cases T₂ with
    | past _ _ F₂ ip₂ _ =>
      obtain ⟨_, _, _, _, _, S₁, S₂, out, same⟩ := paired_refusal_stub h₁ h₂ E A F₁.core F₂.core F₁.cur F₂.cur w₁ w₂
        ip₁ ip₂ badWalk (by decide) i2119_l i2124_l (by decide) (by rw [offset_eq]; rfl)
      exact ⟨_, _, _, _, _, head₁.append S₁, head₂.append S₂, .refusal out, SameObs.run_app head₁.run head₂.run seen same⟩
    | unordered _ noLast _ _ _ => exact (noLast last).elim
    | done good _ _ | next good _ _ _ => exact (good (badEq.mpr bad)).elim
  | unordered bad notLast F₁ ip₁ badWalk =>
    cases T₂ with
    | past _ last _ _ _ => exact (notLast last).elim
    | unordered _ _ F₂ ip₂ _ =>
      obtain ⟨_, _, _, _, _, S₁, S₂, out, same⟩ := unordered_same h₁ h₂ E A w₁ w₂
        ⟨F₁.core, F₁.cur, ip₁⟩ ⟨F₂.core, F₂.cur, ip₂⟩ badWalk
      exact ⟨_, _, _, _, _, head₁.append S₁, head₂.append S₂, .refusal out, SameObs.run_app head₁.run head₂.run seen same⟩
    | done good _ _ | next good _ _ _ => exact (good (badEq.mpr bad)).elim
  | done good last F₁ =>
    cases T₂ with
    | past bad _ _ _ _ | unordered bad _ _ _ _ => exact (good (badEq.mp bad)).elim
    | done _ _ F₂ => exact ⟨_, _, _, _, _, head₁, head₂, .done F₁ F₂, seen⟩
    | next _ notLast _ _ => exact (notLast last).elim
  | next good notLast nr₁ F₁ =>
    cases T₂ with
    | past bad _ _ _ _ | unordered bad _ _ _ _ => exact (good (badEq.mp bad)).elim
    | done _ last _ => exact (notLast last).elim
    | next _ _ nr₂ F₂ =>
      have jEq := same_field_address h₁.entry h₂.entry A kind₁ kind₂ F₁.hP.1 F₂.hP.1 (nr₂.symm.trans (r8Eq.trans nr₁))
      exact ⟨_, _, _, _, _, head₁, head₂, .next F₁ (jEq ▸ F₂), seen⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
