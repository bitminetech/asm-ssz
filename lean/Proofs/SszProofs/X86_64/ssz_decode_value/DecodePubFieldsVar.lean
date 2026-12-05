import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsFirst
import SszProofs.X86_64.ssz_decode_value.PathF6

/-! A variable field in pass one records the first offset and advances the public input cursor. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF (fv fsl fv_succ)

theorem InputsAgree.firstVariable {m₁ m₂ : Bytes} {a : Args} (A : InputsAgree m₁ m₂ a)
    (h : entry m₁ a) (kind : (nd m₁ a).kind = kindContainer) {k : Nat} (kle : k ≤ (fsl m₁ a).length) :
    fv m₂ a k = fv m₁ a k := by
  induction k with
  | zero => rfl
  | succ k IH =>
    have lt₁ : k < (fsl m₁ a).length := by omega
    have lt₂ : k < (fsl m₂ a).length := by rwa [A.fieldList h kind]
    have recEq := @InputsAgree.fieldRecord m₁ m₂ a A h kind k lt₁ lt₂
    simp only [List.get_eq_getElem, Fin.val_mk] at recEq
    rw [fv_succ lt₂, fv_succ lt₁, IH (by omega), recEq, A.fieldAddr h]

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

inductive FirstPassEnd (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args)
    (u₁ u₂ : Cpu) (v k : Nat) (p₁ p₂ : DState) : Prop where
  | refusal : BodyEnd e₁ e₂ m₁ m₂ a u₁ u₂ → FirstPassEnd e₁ e₂ m₁ m₂ a u₁ u₂ v k p₁ p₂
  | next {V₁ V₂ : Nat → Val} {s₁ s₂ : DState} :
      P41 e₁ m₁ a u₁ V₁ v p₁ (k + 1) s₁ → P41 e₂ m₂ a u₂ V₂ v p₂ (k + 1) s₂ →
      s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 →
      FirstPassEnd e₁ e₂ m₁ m₂ a u₁ u₂ v k p₁ p₂

set_option maxHeartbeats 3500000 in
theorem variable_field_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {V₁ V₂ : Nat → Val} {v k : Nat} {s₁ s₂ p₁ p₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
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
  have span : endAddr m₂ a < s₂.pos + 4 ↔ endAddr m₁ a < s₁.pos + 4 := by rw [A.endAddr, pos]
  cases C₁ with
  | short span₁ F₁ ip₁ bad₁ =>
    cases C₂ with
    | short _ F₂ ip₂ bad₂ =>
      obtain ⟨x₁, z₁, x₂, z₂, Q₁, Q₂, H₁, H₂, r₁, r₂, M₁, M₂, ax₁, ax₂, T⟩ :=
        refusal_code_same h₁ h₂ E F₁.core.fr F₂.core.fr (c := Ssz.Status.TRUNCATED) i2035_l i2040_l (by decide)
          (by rw [offset_eq]; rfl) ip₁ ip₂
      have K₁ : KeepM e₁ m₁ a z₁.mem := by rw [M₁]; exact F₁.cur.keepM (by simp [writes, mode₁])
      have K₂ : KeepM e₂ m₂ a z₂.mem := by rw [M₂]; exact F₂.cur.keepM (by simp [writes, mode₂])
      have right := len ▸ P₂
      exact ⟨_, _, _, _, _, P₁.append Q₁, right.append Q₂,
        FirstPassEnd.refusal (BodyEnd.refusal H₁ H₂ r₁ r₂ K₁ K₂ (by decide) ax₁ ax₂ bad₁ bad₂),
        SameObs.run_app P₁.run right.run S T⟩
    | next ok _ => exact (ok (span.mpr span₁)).elim
  | next ok₁ N₁ =>
    cases C₂ with
    | short span₂ _ _ _ => exact (ok₁ (span.mp span₂)).elim
    | next _ N₂ =>
      exact ⟨_, _, _, _, _, P₁, len ▸ P₂, FirstPassEnd.next N₁ N₂ (by change s₂.pos + 4 = s₁.pos + 4; rw [pos]) next, S⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
