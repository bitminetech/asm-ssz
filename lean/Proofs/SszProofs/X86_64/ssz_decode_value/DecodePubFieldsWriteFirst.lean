import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsChild
import SszProofs.X86_64.ssz_decode_value.DecodePubCallPair

/-! The container writer's first pass uses the checked field preparations and paired recursive calls. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF (fsl fa fv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)

set_option maxHeartbeats 3000000 in
private theorem variable_plain {m : Bytes} {a : Args} {s : DState} {k : Nat} :
    ∀ i ∈ variableFieldCode m a s k, isCall i = false := by
  intro i hi
  have allPlain : (variableFieldCode m a s k).all (fun op => !isCall op) = true := by
    unfold variableFieldCode
    by_cases first : fv m a k = 0 <;> by_cases short : endAddr m a < s.pos + 4 <;>
      simp only [first, short, if_true, if_false] <;> decide
  have plain := List.all_eq_true.mp allPlain i hi
  rwa [Bool.not_eq_true'] at plain

set_option maxHeartbeats 3500000 in
theorem variable_field_write_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {V₁ V₂ : Nat → Val} {v k : Nat} {s₁ s₂ p₁ p₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (wr₁ : writes m₁ a = true) (wr₂ : writes m₂ a = true)
    (L₁ : P41 e₁ m₁ a u₁ V₁ v p₁ k s₁) (L₂ : P41 e₂ m₂ a u₂ V₂ v p₂ k s₂)
    (lt₁ : k < (fsl m₁ a).length) (hv₁ : fieldVariable (fsl m₁ a)[k] = true)
    (pos : s₂.pos = s₁.pos) (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64) :
    ∃ t₁ w₁ t₂ w₂ n, DPiece e₁ m₁ a u₁ w₁ t₁ n ∧ DPiece e₂ m₂ a u₂ w₂ t₂ n ∧
      FirstPassEnd e₁ e₂ m₁ m₂ a w₁ w₂ v k p₁ p₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have lt₂ : k < (fsl m₂ a).length := by rwa [A.fieldList h₁.entry L₁.hF.1]
  have recEq := @InputsAgree.fieldRecord m₁ m₂ a A h₁.entry L₁.hF.1 k lt₁ lt₂
  simp only [List.get_eq_getElem, Fin.val_mk] at recEq
  have hv₂ := (congrArg fieldVariable recEq).trans hv₁
  obtain ⟨t₁, w₁, n₁, _, P₁, C₁, I₁, O₁⟩ :=
    @Setup.pf_iter_var_observed e₁ m₁ a h₁ h₁.regionOffStack L₁.hF.1 u₁ V₁ v p₁ s₁ k L₁ lt₁ hv₁
  obtain ⟨t₂, w₂, n₂, _, P₂, C₂, I₂, O₂⟩ :=
    @Setup.pf_iter_var_observed e₂ m₂ a h₂ h₂.regionOffStack L₂.hF.1 u₂ V₂ v p₂ s₂ k L₂ lt₂ hv₂
  have first := A.firstVariable h₁.entry L₁.hF.1 (Nat.le_of_lt lt₁)
  have code : variableFieldCode m₂ a s₂ k = variableFieldCode m₁ a s₁ k := by
    unfold variableFieldCode
    rw [first, A.endAddr, pos]
  rw [code] at I₂
  have len : n₂ = n₁ := by
    rw [← P₂.len, ← P₁.len, ← List.length_map (f := Prod.snd) (as := t₁),
      ← List.length_map (f := Prod.snd) (as := t₂), I₁, I₂]
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ variable_plain ?_
    rw [I₁] at O₁
    rw [I₂] at O₂
    rw [O₁, O₂]
    have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
    unfold variableFieldAccess
    rw [sp, first, pos, A.endAddr, A.fieldAddr h₁.entry]
  cases C₁ with
  | short _ _ _ bad₁ => exact (h₁.pf_noerr wr₁ bad₁).elim
  | next _ N₁ =>
    cases C₂ with
    | short _ _ _ bad₂ => exact (h₂.pf_noerr wr₂ bad₂).elim
    | next _ N₂ =>
      exact ⟨_, _, _, _, _, P₁, len ▸ P₂, FirstPassEnd.next N₁ N₂
        (by change s₂.pos + 4 = s₁.pos + 4; rw [pos]) next, S⟩

private theorem fixed_flags_zero (f : TypeField) (fixed : fieldVariable f = false) : f.flags % 2 = 0 := by
  have noOne : f.flags % 2 ≠ 1 := fun eq => by
    have yes := (PF.fvar_iff _).mpr eq
    rw [fixed] at yes
    exact Bool.noConfusion yes
  omega

set_option maxHeartbeats 5000000 in
theorem fixed_field_write_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {V₁ V₂ : Nat → Val} {v k : Nat} {s₁ s₂ p₁ p₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (pair : SelfCallPairAt m₁ a)
    (wr₁ : writes m₁ a = true) (wr₂ : writes m₂ a = true)
    (L₁ : P41 e₁ m₁ a u₁ V₁ v p₁ k s₁) (L₂ : P41 e₂ m₂ a u₂ V₂ v p₂ k s₂)
    (lt₁ : k < (fsl m₁ a).length) (fixed₁ : fieldVariable (fsl m₁ a)[k] = false)
    (pos : s₂.pos = s₁.pos) (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64) :
    ∃ t₁ w₁ t₂ w₂ n, DPiece e₁ m₁ a u₁ w₁ t₁ n ∧ DPiece e₂ m₂ a u₂ w₂ t₂ n ∧
      FirstPassEnd e₁ e₂ m₁ m₂ a w₁ w₂ v k p₁ p₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have ck₁ := L₁.hF.1
  have ck₂ := L₂.hF.1
  have lt₂ : k < (fsl m₂ a).length := by rwa [A.fieldList h₁.entry ck₁]
  have recEq := @InputsAgree.fieldRecord m₁ m₂ a A h₁.entry ck₁ k lt₁ lt₂
  simp only [List.get_eq_getElem] at recEq
  have fixed₂ := (congrArg fieldVariable recEq).trans fixed₁
  let f := (fsl m₁ a).get ⟨k, lt₁⟩
  have fList₁ : f = (fsl m₁ a)[k]'lt₁ := List.get_eq_getElem
  have fList₂ : f = (fsl m₂ a)[k]'lt₂ := fList₁.trans recEq.symm
  have fAt₁ := fList₁.trans (PF.fsl_get lt₁)
  have fAt₂ := fList₂.trans (PF.fsl_get lt₂)
  have len₁ : k < (nd m₁ a).length := by rw [← PF.fsl_len]; exact lt₁
  have len₂ : k < (nd m₂ a).length := by rw [← PF.fsl_len]; exact lt₂
  have j₁ : f.node < (D m₁ a).nodesCount := by rw [fList₁]; exact (PF.ffacts h₁.entry ck₁ lt₁).1
  have j₂ : f.node < (D m₂ a).nodesCount := by rw [fList₂]; exact (PF.ffacts h₂.entry ck₂ lt₂).1
  let slot : SlotRef := ⟨v + f.memOffset, v, formPlace⟩
  let size₁ := (nodeRec (D m₁ a) f.node).sszSize
  let size₂ := (nodeRec (D m₂ a) f.node).sszSize
  have top₁ : TopCall m₁ a f.node slot size₁ s₁ := by
    unfold slot size₁
    rw [fList₁]
    exact DecCall.fixedField v p₁ L₁.hF k lt₁ fixed₁ s₁ L₁.pass
  have top₂ : TopCall m₂ a f.node slot size₂ s₂ := by
    unfold slot size₂
    rw [fList₂]
    exact DecCall.fixedField v p₂ L₂.hF k lt₂ fixed₂ s₂ L₂.pass
  have cin₁ := childIn_fixed h₁.entry L₁.hF lt₁ fixed₁ L₁.pass
  have cin₂ := childIn_fixed h₂.entry L₂.hF lt₂ fixed₂ L₂.pass
  rw [← fList₁] at cin₁
  rw [← fList₂] at cin₂
  obtain ⟨t₁, w₁, t₂, w₂, P₁, P₂, C₁, C₂, reg₁, reg₂, flag₁, flag₂, T⟩ :=
    @first_field_head_same e₁ e₂ m₁ m₂ a u₁ u₂ V₁ V₂ v k s₁ s₂ p₁ p₂ h₁ h₂ E A L₁ L₂ lt₁ lt₂
  have inv := fixed_flags_zero ((fsl m₁ a).get ⟨k, lt₁⟩) fixed₁
  simp only [List.get_eq_getElem] at inv
  have br₁ : Cc.e.eval w₁.flags = true := by rw [flag₁, inv]; rfl
  have br₂ : Cc.e.eval w₂.flags = true := by rw [flag₂, inv]; rfl
  have d₁ : w₁.regs.get .r14 = nv v := by rw [reg₁ .r14 (by decide), L₁.r14]
  have d₂ : w₂.regs.get .r14 = nv v := by rw [reg₂ .r14 (by decide), L₂.r14]
  have bp₁ : w₁.regs.get .rbp = nv (scope m₁ a) := by rw [reg₁ .rbp (by decide), L₁.rbp]
  have bp₂ : w₂.regs.get .rbp = nv (scope m₂ a) := by rw [reg₂ .rbp (by decide), L₂.rbp]
  obtain ⟨x₁, c₁, W₁, x₂, c₂, W₂, Q₁, Q₂, K₁, K₂, locals, S⟩ :=
    @fixed_field_setup_same e₁ e₂ m₁ m₂ a w₁ w₂ V₁ V₂ s₁ s₂ k v f h₁ h₂ E A C₁ C₂
      br₁ br₂ ck₁ ck₂ fAt₁ fAt₂ len₁ len₂ j₁ j₂ d₁ d₂ top₁ top₂
  have site : CallSite 1014 := Or.inr (Or.inr (Or.inl rfl))
  obtain ⟨tr₁, ret₁, n₁, R₁, _, AC₁, O₁⟩ := h₁.self_call_observed h₁.regionOffStack ih₁
    (K := 2 ^ (72 * rank m₁ a)) (fun _ _ less => stepBound_child less) site K₁.call cin₁
  obtain ⟨tr₂, ret₂, n₂, R₂, _, AC₂, O₂⟩ := h₂.self_call_observed h₂.regionOffStack ih₂
    (K := 2 ^ (72 * rank m₂ a)) (fun _ _ less => stepBound_child less) site K₂.call cin₂
  have sizes : size₂ = size₁ := by
    unfold size₂ size₁
    exact congrArg TypeNode.sszSize (Ssz.Proofs.Reference.Frame.nodeRec_same
      (Ssz.Proofs.Reference.Frame.descSame_of_agree h₁.entry.1.1 A.descriptor) j₁)
  have call₂ : CallAt e₂ m₂ a c₂ 1014 f.node slot size₁ s₂ := sizes ▸ K₂.call
  obtain ⟨call, length, status, cursors⟩ := pair h₁ h₂ E A site K₁.call call₂ pos (fun _ => next) O₁ O₂
  have steps : n₁ = n₂ := by rwa [R₁.len, R₂.len] at length
  have head₁ := P₁.append Q₁
  have head₂ := P₂.append Q₂
  have front₁ := head₁.append R₁
  have front₂ := head₂.append (steps.symm ▸ R₂)
  have both := SameObs.run_app head₁.run head₂.run (SameObs.run_app P₁.run P₂.run T S) call
  have out₁ := AC₁.res
  have out₂ := AC₂.res
  cases X₁ : kid m₁ a f.node slot size₁ s₁ with
  | error err => exact (h₁.pf_noerr wr₁ (PF.walk_err_of_kid top₁ X₁)).elim
  | ok s₁' =>
    rw [X₁] at out₁
    obtain ⟨ax₁, cur₁⟩ := out₁
    have ax₂ : ret₂.regs.get .rax = 0 := status.symm.trans ax₁
    cases X₂ : kid m₂ a f.node slot size₂ s₂ with
    | error err => exact (h₂.pf_noerr wr₂ (PF.walk_err_of_kid top₂ X₂)).elim
    | ok s₂' =>
      rw [X₂] at out₂
      have ⟨eqPos, eqNext⟩ := cursors ax₁
      rw [cur₁.pos, out₂.2.pos] at eqPos
      rw [cur₁.next, out₂.2.next] at eqNext
      obtain ⟨p₁', z₁, _, J₁, U₁, I₁, A₁⟩ := fixed_field_advance h₁ L₁ lt₁ fList₁ fixed₁ K₁ d₁ bp₁
        (fun d hd => (locals d hd).1) AC₁ X₁ ax₁ cur₁
      obtain ⟨p₂', z₂, _, J₂, U₂, I₂, A₂⟩ := fixed_field_advance h₂ L₂ lt₂ fList₂ fixed₂ K₂ d₂ bp₂
        (fun d hd => (locals d hd).2) AC₂ X₂ ax₂ out₂.2
      have Obs : SameObs e₁ e₂ (observe ret₁ (p₁'.map Prod.snd)) (observe ret₂ (p₂'.map Prod.snd)) := by
        apply ssz_subtree_root.sameObs_block (s₁ := ret₁) (s₂ := ret₂) E I₁ I₂
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> rfl
        · have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
          rw [I₁] at A₁
          rw [I₂] at A₂
          rw [A₁, A₂, sp]
      exact ⟨_, _, _, _, _, front₁.append J₁, front₂.append J₂,
        FirstPassEnd.next U₁ U₂ eqPos.symm eqNext.symm, SameObs.run_app front₁.run front₂.run both Obs⟩


end Ssz.X86_64.ssz_decode_value.DecodePub
