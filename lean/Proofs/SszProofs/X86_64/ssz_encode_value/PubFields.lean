import SszProofs.X86_64.ssz_encode_value.PubFieldPatch

/-! Both passes of a container, in order, with matching encoder observations. -/
namespace Ssz.X86_64.ssz_encode_value

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varStep)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

private theorem field_pass1 (hc : TwoCall) (P : Pr e₁ e₂ m₁ m₂ a) (ihp : ChildPub m₁ a) {v : Nat}
    (body : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v) :
    ∀ fuel k s₁ s₂, (FS m₁ a).length - k = fuel → LoopF1 e₁ m₁ a s₁ v k → LoopF1 e₂ m₂ a s₂ v k →
      fixedPre (cw m₂ a) v (FS m₂ a) k .empty = fixedPre (cw m₁ a) v (FS m₁ a) k .empty →
      ∃ t₁ t₂, Two e₁ e₂ s₁ t₁ s₂ t₂ ∧ LoopF2 e₁ m₁ a t₁ v 0 ∧ LoopF2 e₂ m₂ a t₂ v 0 ∧
        varBefore (cw m₂ a) v (FS m₂ a) 0 .empty = varBefore (cw m₁ a) v (FS m₁ a) 0 .empty := by
  intro fuel
  induction fuel with
  | zero =>
    intro k s₁ s₂ rem L₁ L₂ pre
    have end₁ : k = (FS m₁ a).length := by have := L₁.hk; omega
    have end₂ : k = (FS m₂ a).length := end₁.trans P.fsLen.symm
    rw [end₁] at L₁ L₂
    obtain ⟨t₁, t₂, T, A₁, A₂⟩ := pc_two_f1exit P body L₁ L₂
    have before := pre
    rw [end₂, fixed_all] at before
    rw [P.fsLen, fixed_all] at before
    exact ⟨t₁, t₂, T.two, A₁, A₂, by rw [var_zero, var_zero]; exact before⟩
  | succ fuel next =>
    intro k s₁ s₂ rem L₁ L₂ pre
    have hk₁ : k < (FS m₁ a).length := by omega
    have hk₂ := P.lt₂ hk₁
    have step : ∃ t₁ t₂, Two e₁ e₂ s₁ t₁ s₂ t₂ ∧ LoopF1 e₁ m₁ a t₁ v (k + 1) ∧
        LoopF1 e₂ m₂ a t₂ v (k + 1) ∧
        fixedPre (cw m₂ a) v (FS m₂ a) (k + 1) .empty = fixedPre (cw m₁ a) v (FS m₁ a) (k + 1) .empty := by
      cases hv : fieldVariable (FS m₁ a)[k]
      · exact pc_two_f1fixed hc P ihp body L₁ L₂ hk₁ hk₂ hv pre
      · obtain ⟨t₁, t₂, T, A₁, A₂⟩ := pc_two_f1var P body L₁ L₂ hk₁ hk₂ hv
        have hv₂ : fieldVariable (FS m₂ a)[k] = true := by rw [P.fieldEq body hk₁ hk₂]; exact hv
        refine ⟨t₁, t₂, T.two, A₁, A₂, ?_⟩
        rw [fixed_succ _ _ _ _ hk₂, fixed_succ _ _ _ _ hk₁]
        unfold fixedStep
        rw [if_pos hv₂, if_pos hv, pre]
    obtain ⟨t₁, t₂, T, A₁, A₂, pre'⟩ := step
    obtain ⟨z₁, z₂, U, B₁, B₂, first⟩ := next (k + 1) t₁ t₂ (by omega) A₁ A₂ pre'
    exact ⟨z₁, z₂, T.append U, B₁, B₂, first⟩

private theorem var_fixed {m : Bytes} {a : Args} {v k : Nat} (hk : k < (FS m a).length)
    (hv : fieldVariable (FS m a)[k] = false) :
    varBefore (cw m a) v (FS m a) (k + 1) .empty = varBefore (cw m a) v (FS m a) k .empty := by
  rw [var_succ _ _ _ _ hk]
  unfold varStep
  rw [if_neg (by rw [hv]; decide)]

private theorem field_pass2 (hc : TwoCall) (P : Pr e₁ e₂ m₁ m₂ a) (ihp : ChildPub m₁ a) {v : Nat}
    (body : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v) :
    ∀ fuel k s₁ s₂, (FS m₁ a).length - k = fuel → LoopF2 e₁ m₁ a s₁ v k → LoopF2 e₂ m₂ a s₂ v k →
      varBefore (cw m₂ a) v (FS m₂ a) k .empty = varBefore (cw m₁ a) v (FS m₁ a) k .empty →
      ∃ t₁ t₂, Two e₁ e₂ s₁ t₁ s₂ t₂ ∧ DoneC e₁ m₁ a t₁ (varLoopR m₁ a v k) ∧ DoneC e₂ m₂ a t₂ (varLoopR m₂ a v k) := by
  intro fuel
  have body₂ := P.bodyEq body
  induction fuel with
  | zero =>
    intro k s₁ s₂ rem L₁ L₂ _
    have end₁ : k = (FS m₁ a).length := by have := L₁.hk; omega
    have end₂ : k = (FS m₂ a).length := end₁.trans P.fsLen.symm
    rw [end₁] at L₁ L₂
    obtain ⟨t₁, t₂, T, A₁, A₂⟩ := pc_two_f2exit P L₁ L₂
    exact ⟨t₁, t₂, T.two, by rw [end₁, P.h₁.varLoopR_end, DoneC_ok, P.h₁.w0_fields body]; exact A₁,
      by rw [end₂, P.h₂.varLoopR_end, DoneC_ok, P.h₂.w0_fields body₂]; exact A₂⟩
  | succ fuel next =>
    intro k s₁ s₂ rem L₁ L₂ pre
    have hk₁ : k < (FS m₁ a).length := by omega
    have hk₂ := P.lt₂ hk₁
    have field := P.fieldEq body hk₁ hk₂
    cases hv : fieldVariable (FS m₁ a)[k]
    · have hv₂ : fieldVariable (FS m₂ a)[k] = false := by rw [field]; exact hv
      obtain ⟨t₁, t₂, T, A₁, A₂⟩ := pc_two_f2fixed P body L₁ L₂ hk₁ hk₂ hv
      have v₁ := var_fixed (v := v) hk₁ hv
      have v₂ := var_fixed (v := v) hk₂ hv₂
      obtain ⟨z₁, z₂, U, Z₁, Z₂⟩ := next (k + 1) t₁ t₂ (by omega) A₁ A₂ (by rw [v₁, v₂, pre])
      exact ⟨z₁, z₂, T.two.append U,
        by rw [P.h₁.varLoopR_ok hk₁ (P.h₁.stepF_fixed hk₁ hv) v₁.symm]; exact Z₁,
        by rw [P.h₂.varLoopR_ok hk₂ (P.h₂.stepF_fixed hk₂ hv₂) v₂.symm]; exact Z₂⟩
    · have hv₂ : fieldVariable (FS m₂ a)[k] = true := by rw [field]; exact hv
      obtain ⟨t₁, t₂, T, patch⟩ := two_field_patch P body L₁ L₂ hk₁ hk₂ hv pre
      rcases patch with ⟨A₁, A₂, fit⟩ | ⟨R₁, R₂, large⟩
      · have fit₂ : (varBefore (cw m₂ a) v (FS m₂ a) k .empty).size < 2 ^ 32 := by rw [pre]; exact fit
        obtain ⟨z₁, z₂, cb, ok, U, C₁, C₂⟩ := pc_two_f2call hc P ihp body hk₁ hk₂ hv A₁ A₂ pre
        obtain ⟨child₁, successor₁, _, result₁⟩ := C₁
        obtain ⟨child₂, successor₂, _, result₂⟩ := C₂
        cases ok
        · have R₁ := (result₁.resolve_left (fun h => Bool.noConfusion h.1)).2
          have R₂ := (result₂.resolve_left (fun h => Bool.noConfusion h.1)).2
          exact ⟨z₁, z₂, T.append U,
            by rw [P.h₁.varLoopR_err hk₁ (P.h₁.stepF_false hv fit child₁), DoneC_err]; exact R₁,
            by rw [P.h₂.varLoopR_err hk₂ (P.h₂.stepF_false hv₂ fit₂ child₂), DoneC_err]; exact R₂⟩
        · have Z₁ := (result₁.resolve_right (fun h => Bool.noConfusion h.1)).2
          have Z₂ := (result₂.resolve_right (fun h => Bool.noConfusion h.1)).2
          have pre' : varBefore (cw m₂ a) v (FS m₂ a) (k + 1) .empty =
              varBefore (cw m₁ a) v (FS m₁ a) (k + 1) .empty := by
            rw [successor₂, successor₁, var_pre_eq _ _ _ _ hk₂, var_pre_eq _ _ _ _ hk₁, pre, field]
          obtain ⟨w₁, w₂, V, F₁, F₂⟩ := next (k + 1) z₁ z₂ (by omega) Z₁ Z₂ pre'
          exact ⟨w₁, w₂, (T.append U).append V,
            by rw [P.h₁.varLoopR_ok hk₁ (P.h₁.stepF_ok hv fit child₁)
              (by rw [successor₁, var_pre_eq _ _ _ _ hk₁])]; exact F₁,
            by rw [P.h₂.varLoopR_ok hk₂ (P.h₂.stepF_ok hv₂ fit₂ child₂)
              (by rw [successor₂, var_pre_eq _ _ _ _ hk₂])]; exact F₂⟩
      · have large₂ : 2 ^ 32 ≤ (varBefore (cw m₂ a) v (FS m₂ a) k .empty).size := by rw [pre]; exact large
        exact ⟨t₁, t₂, T,
          by rw [P.h₁.varLoopR_err hk₁ (P.h₁.stepF_range hv large), DoneC_err]; exact R₁,
          by rw [P.h₂.varLoopR_err hk₂ (P.h₂.stepF_range hv₂ large₂), DoneC_err]; exact R₂⟩

end

theorem two_fields (hc : TwoCall) : TwoFields := by
  intro e₁ e₂ m₁ m₂ a P ih v body u₁ u₂ A₁ A₂
  obtain ⟨s₁, s₂, head, L₁, L₂⟩ := pc_two_head P A₁ A₂
  obtain ⟨t₁, t₂, first, N₁, N₂, pre⟩ := field_pass1 hc P ih body (FS m₁ a).length 0 s₁ s₂ (by simp) L₁ L₂ rfl
  obtain ⟨z₁, z₂, second, F₁, F₂⟩ := field_pass2 hc P ih body (FS m₁ a).length 0 t₁ t₂ (by simp) N₁ N₂ pre
  exact ⟨z₁, z₂, (head.two.append first).append second,
    by rw [P.h₁.walkC_fields body]; exact F₁, by rw [P.h₂.walkC_fields (P.bodyEq body)]; exact F₂⟩

end Ssz.X86_64.ssz_encode_value
