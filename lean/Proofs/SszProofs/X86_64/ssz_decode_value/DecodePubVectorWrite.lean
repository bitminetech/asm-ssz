import SszProofs.X86_64.ssz_decode_value.DecodePubVector
import SszProofs.X86_64.ssz_decode_value.DecodePubCallPair
import SszProofs.X86_64.ssz_decode_value.PathA4

/-! The paired writing pass for a fixed-size vector. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

set_option maxRecDepth 100000

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)

set_option maxHeartbeats 3500000 in
theorem vectorWriteIter {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {k : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (callPair : SelfCallPairAt m₁ a)
    (F₁ : CFacts m₁ a) (F₂ : CFacts m₂ a) (sc : scope m₁ a = (nd m₁ a).sszSize)
    (L₁ : LoopC e₁ m₁ a u₁ k s₁) (L₂ : LoopC e₂ m₂ a u₂ k s₂) (hk : k < (nd m₁ a).length)
    (posEq : s₂.pos = s₁.pos) (nextEq : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (wr₁ : writes m₁ a = true) (wr₂ : writes m₂ a = true) :
    ∃ n t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ n ∧ DPiece e₂ m₂ a u₂ v₂ t₂ n ∧
      VectorStepEnd e₁ e₂ m₁ m₂ a k v₁ v₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have elem : el m₂ a = el m₁ a := A.element h₁.entry F₁
  have addrEq := A.elementAddr h₁.entry
  have sc₂ : scope m₂ a = (nd m₂ a).sszSize := by rwa [A.scope, node]
  have hk₂ : k < (nd m₂ a).length := by rwa [node]
  have tEq : tV m₂ a k = tV m₁ a k := by unfold tV; rw [A.slot, elem]
  have jEq : (nd m₂ a).element = (nd m₁ a).element := by rw [node]
  have sEq : (el m₂ a).sszSize = (el m₁ a).sszSize := by rw [elem]
  obtain ⟨t₁, w₁', p₁, C₁, frame₁, base₁, i₁, a₁⟩ := h₁.c_setup_observed h₁.regionOffStack F₁ sc L₁ hk
  obtain ⟨t₂, w₂', p₂, C₂, frame₂, base₂, i₂, a₂⟩ := h₂.c_setup_observed h₂.regionOffStack F₂ sc₂ L₂ hk₂
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  have startObs : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [i₁] at a₁
      rw [i₂] at a₂
      rw [a₁, a₂, sp, addrEq]
  obtain ⟨x₁, f₁, n₁, q₁, _, AC₁, O₁⟩ := h₁.self_call_observed h₁.regionOffStack ih₁
    (fun m' a' lh => stepBound_child lh) (J := 352) (Or.inl rfl) C₁ (childIn_vec h₁.entry F₁ sc hk L₁.pre)
  obtain ⟨x₂, f₂, n₂, q₂, _, AC₂, O₂⟩ := h₂.self_call_observed h₂.regionOffStack ih₂
    (fun m' a' lh => stepBound_child lh) (J := 352) (Or.inl rfl) C₂ (childIn_vec h₂.entry F₂ sc₂ hk₂ L₂.pre)
  have C₂' := C₂
  have O₂' := O₂
  rw [jEq, tEq, sEq] at C₂'
  rw [jEq] at O₂'
  obtain ⟨callObs, length, _, cursors⟩ :=
    callPair h₁ h₂ E A (J := 352) (Or.inl rfl) C₁ C₂' posEq (fun _ => nextEq) O₁ O₂'
  have steps : n₁ = n₂ := by rwa [q₁.len, q₂.len] at length
  have first₁ := p₁.append q₁
  have first₂ := p₂.append (steps.symm ▸ q₂)
  have first := SameObs.run_app p₁.run p₂.run startObs callObs
  obtain ⟨b₁, v₁, r₁, c₁, m₁', g₁, pc₁, i₁⟩ := vector_return_run h₁ AC₁.core AC₁.rip
  obtain ⟨b₂, v₂, r₂, c₂, m₂', g₂, pc₂, i₂⟩ := vector_return_run h₂ AC₂.core AC₂.rip
  have retObs : SameObs e₁ e₂ (observe f₁ (b₁.map Prod.snd)) (observe f₂ (b₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := f₁) (s₂ := f₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
  have pre₁ := first₁.append r₁
  have pre₂ := first₂.append r₂
  have preObs := SameObs.run_app first₁.run first₂.run first retObs
  have res₁ := AC₁.res
  have res₂ := AC₂.res
  have top₁ := top_vec F₁ sc hk L₁.pre
  have top₂ := top_vec F₂ sc₂ hk₂ L₂.pre
  obtain ⟨r, X₁⟩ := kid_ok_of_write h₁.entry wr₁ top₁
  obtain ⟨r', X₂⟩ := kid_ok_of_write h₂.entry wr₂ top₂
  rw [X₁] at res₁
  rw [X₂] at res₂
  rw [if_pos res₁.1] at pc₁
  rw [if_pos res₂.1] at pc₂
  obtain ⟨posRead, nextRead⟩ := cursors res₁.1
  have cu₁ := res₁.2
  have cu₂ := res₂.2
  rw [cu₁.pos, cu₂.pos] at posRead
  rw [cu₁.next, cu₂.next] at nextRead
  obtain ⟨y₁, z₁, k₁, Y₁, I₁, A₁⟩ := vector_next_observed h₁ F₁ L₁ hk AC₁ cu₁ X₁ frame₁ base₁ c₁ pc₁ m₁' g₁
  obtain ⟨y₂, z₂, k₂, Y₂, I₂, A₂⟩ := vector_next_observed h₂ F₂ L₂ hk₂ AC₂ cu₂ X₂ frame₂ base₂ c₂ pc₂ m₂' g₂
  have T : SameObs e₁ e₂ (observe v₁ (y₁.map Prod.snd)) (observe v₂ (y₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E I₁ I₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [I₁] at A₁
      rw [I₂] at A₂
      rw [A₁, A₂, sp, addrEq]
  exact ⟨_, _, _, _, _, pre₁.append k₁, pre₂.append k₂, VectorStepEnd.next Y₁ Y₂ posRead.symm nextRead.symm,
    SameObs.run_app pre₁.run pre₂.run preObs T⟩

private theorem vectorWriteLoop {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (callPair : SelfCallPairAt m₁ a)
    (F₁ : CFacts m₁ a) (F₂ : CFacts m₂ a) (sc : scope m₁ a = (nd m₁ a).sszSize)
    (wr₁ : writes m₁ a = true) (wr₂ : writes m₂ a = true) (d : Nat) :
    ∀ {u₁ u₂ : Cpu} {k : Nat} {s₁ s₂ : DState},
      k + d = (nd m₁ a).length → LoopC e₁ m₁ a u₁ k s₁ → LoopC e₂ m₂ a u₂ k s₂ →
      s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  induction d with
  | zero =>
    intro u₁ u₂ k s₁ s₂ bound L₁ L₂ _ _
    exact vector_exit_same h₁ h₂ E A L₁ L₂ (by omega)
  | succ d IH =>
    intro u₁ u₂ k s₁ s₂ bound L₁ L₂ pcEq nextEq
    obtain ⟨n, t₁, v₁, t₂, v₂, p₁, p₂, finish, S⟩ :=
      vectorWriteIter h₁ h₂ E A ih₁ ih₂ callPair F₁ F₂ sc L₁ L₂ (by omega) pcEq nextEq wr₁ wr₂
    cases finish with
    | stop last => exact ⟨_, _, _, _, _, p₁, p₂, last, S⟩
    | next V₁ V₂ pos next =>
      obtain ⟨n', x₁, z₁, x₂, z₂, q₁, q₂, last, T⟩ := IH (by omega) V₁ V₂ pos next
      exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, last, SameObs.run_app p₁.run p₂.run S T⟩

set_option maxHeartbeats 2500000 in
theorem fixedVectorWriteCase {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (callPair : SelfCallPairAt m₁ a)
    (L₁ : PlacedState e₁ m₁ a u₁) (L₂ : PlacedState e₂ m₂ a u₂)
    (place : (slotRef m₁ a).form = formPlace) (fixed : (nd m₁ a).sszSize ≠ 0) (kind : (nd m₁ a).kind = kindVector)
    (wr₁ : writes m₁ a = true) (wr₂ : writes m₂ a = true) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have n : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have F₁ := c_facts h₁.entry place fixed kind
  have place₂ : (slotRef m₂ a).form = formPlace := by rwa [A.slot]
  have fixed₂ : (nd m₂ a).sszSize ≠ 0 := by rwa [n]
  have kind₂ : (nd m₂ a).kind = kindVector := by rwa [n]
  have F₂ := c_facts h₂.entry place₂ fixed₂ kind₂
  by_cases sc : scope m₁ a = (nd m₁ a).sszSize
  · obtain ⟨t₁, v₁, t₂, v₂, p₁, p₂, C₁, C₂, S⟩ := vector_init_same h₁ h₂ E A L₁ L₂ F₁ F₂ sc
    obtain ⟨k, x₁, z₁, x₂, z₂, q₁, q₂, last, T⟩ :=
      vectorWriteLoop h₁ h₂ E A ih₁ ih₂ callPair F₁ F₂ sc wr₁ wr₂ (nd m₁ a).length
        (by omega) C₁ C₂ A.cursorPos (by
          change next m₂ a % 2 ^ 64 = next m₁ a % 2 ^ 64
          rw [A.cursorNext place])
    exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, last, SameObs.run_app p₁.run p₂.run S T⟩
  · have bad : walk m₁ a = .error Ssz.Status.SCOPE := by
      rw [walk_step, c_step _ _ _ _ _ _ _ _ F₁.hpl F₁.hs F₁.hk9 F₁.hk7, if_pos sc]
      rfl
    have badMode := pa_meas_of_err h₁.entry bad
    exact Bool.noConfusion (wr₁.symm.trans badMode)

end Ssz.X86_64.ssz_decode_value.DecodePub
