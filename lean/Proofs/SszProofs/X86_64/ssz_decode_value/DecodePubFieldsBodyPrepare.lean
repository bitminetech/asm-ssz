import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsBodyReturn
import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsNextEnd

/-! The variable-field child preparations use the same physical arguments. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

structure FieldBodyPrepared (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (w₁ w₂ c₁ c₂ : Cpu)
    (W₁ W₂ : Nat → Val) (v : Nat) (p₁ p₂ s₁ s₂ cur₁ cur₂ : DState) (f0 f : TypeField) (rest : List TypeField)
    (i q stop₁ stop₂ : Nat) : Prop where
  left : FieldsChildReady e₁ m₁ a c₁ w₁ W₁ v p₁ s₁ cur₁ f0 f rest i q stop₁
  right : FieldsChildReady e₂ m₂ a c₂ w₂ W₂ v p₂ s₂ cur₂ f0 f rest i q stop₂
  nextReg : w₂.regs.get .r8 = w₁.regs.get .r8
  scopeEq : stop₂ - u32At m₂ (p₂.pos + f.sszOffset) = stop₁ - u32At m₁ (p₁.pos + f.sszOffset)

set_option maxHeartbeats 8000000 in
theorem field_body_prepare_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {V₁ V₂ : Nat → Val}
    {v i q : Nat} {p₁ p₂ s₁ s₂ cur₁ cur₂ : DState} {f0 f : TypeField} {rest : List TypeField}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (posEq : p₂.pos = p₁.pos) (L₁ : P491 e₁ m₁ a u₁ V₁ v p₁ s₁ f0 rest i q cur₁)
    (L₂ : P491 e₂ m₂ a u₂ V₂ v p₂ s₂ f0 rest i q cur₂)
    (hf₁ : (fsl m₁ a)[i]'L₁.hP.1 = f) (hf₂ : (fsl m₂ a)[i]'L₂.hP.1 = f) :
    ∃ n t₁ w₁ c₁ W₁ stop₁ t₂ w₂ c₂ W₂ stop₂, DPiece e₁ m₁ a u₁ c₁ t₁ n ∧ DPiece e₂ m₂ a u₂ c₂ t₂ n ∧
      FieldBodyPrepared e₁ e₂ m₁ m₂ a w₁ w₂ c₁ c₂ W₁ W₂ v p₁ p₂ s₁ s₂ cur₁ cur₂ f0 f rest i q stop₁ stop₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have kind₁ := L₁.hF.1
  have kind₂ := L₂.hF.1
  have lt₁ : i < (nd m₁ a).length := by rw [← PF.fsl_len]; exact L₁.hP.1
  have B₁ : NextEndFacts e₁ m₁ a V₁ p₁ := ⟨kind₁, L₁.l58, L₁.l68, L₁.hoff⟩
  have B₂ : NextEndFacts e₂ m₂ a V₂ p₂ := ⟨kind₂, L₂.l58, L₂.l68, L₂.hoff⟩
  obtain ⟨n, t₁, w₁, t₂, w₂, P₁, P₂, C₁, C₂, r8, r9, obs⟩ :=
    next_end_same h₁ h₂ E A ne1200 L₁.fs L₂.fs B₁ B₂ L₁.rip L₂.rip lt₁ L₁.l48 L₂.l48 L₁.rbp L₂.rbp posEq
  obtain ⟨x₁, c₁, W₁, stop₁, Q₁, F₁, I₁, O₁⟩ := @field_body_call_run e₁ m₁ a u₁ w₁ V₁ v i q p₁ s₁ cur₁ f0 f rest
    h₁ kind₁ L₁ C₁ hf₁
  obtain ⟨x₂, c₂, W₂, stop₂, Q₂, F₂, I₂, O₂⟩ := @field_body_call_run e₂ m₂ a u₂ w₂ V₂ v i q p₂ s₂ cur₂ f0 f rest
    h₂ kind₂ L₂ C₂ hf₂
  have S : SameObs e₁ e₂ (observe w₁ (x₁.map Prod.snd)) (observe w₂ (x₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := w₁) (s₂ := w₂) E I₁ I₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [I₁] at O₁
      rw [I₂] at O₂
      have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
      rw [O₁, O₂, A.fieldAddr h₁.entry, sp, posEq]
  have stop : stop₂ = stop₁ := (nv_eq_lit F₂.stopFit F₁.stopFit).mp (F₂.stopReg.symm.trans (r9.trans F₁.stopReg))
  have region := L₁.hoff _ L₁.hP.1 L₁.hP.2.1
  have read : u32At m₂ (p₂.pos + f.sszOffset) = u32At m₁ (p₁.pos + f.sszOffset) := by
    rw [posEq]
    apply A.offset32
    rwa [hf₁] at region
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, P₁.append Q₁, P₂.append Q₂, ⟨F₁, F₂, r8, by rw [stop, read]⟩,
    SameObs.run_app P₁.run P₂.run obs S⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
