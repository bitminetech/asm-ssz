import SszProofs.X86_64.ssz_decode_value.DecodePubSequenceLoop
import SszProofs.X86_64.ssz_decode_value.DecodePubCallPair
import SszProofs.X86_64.ssz_decode_value.PathA4

/-! Public observations of the native writing loop over fixed-size sequence entries. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

set_option maxRecDepth 100000

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

set_option maxHeartbeats 3500000 in
theorem fixedSequenceWriteIter {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {r b k : Nat} {p₁ p₂ s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (callPair : SelfCallPairAt m₁ a)
    (wr₁ : writes m₁ a = true) (wr₂ : writes m₂ a = true)
    (F₁ : FixedSeqFacts m₁ a r b p₁) (F₂ : FixedSeqFacts m₂ a r b p₂)
    (L₁ : FixedSeqLoop e₁ m₁ a u₁ r b p₁ k s₁) (L₂ : FixedSeqLoop e₂ m₂ a u₂ r b p₂ k s₂)
    (start : p₂.next = p₁.next) (posEq : s₂.pos = s₁.pos) (nextEq : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (lt₁ : k < cnt m₁ a) :
    ∃ n t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ n ∧ DPiece e₂ m₂ a u₂ v₂ t₂ n ∧
      FixedSeqEnd e₁ e₂ m₁ m₂ a r b p₁ p₂ k v₁ v₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have elem : el m₂ a = el m₁ a := by
    unfold el
    rw [node]
    exact Ssz.Proofs.Reference.Frame.nodeRec_same
      (Ssz.Proofs.Reference.Frame.descSame_of_agree h₁.entry.1.1 A.descriptor) F₁.elem
  have count : cnt m₂ a = cnt m₁ a := by unfold cnt; rw [A.scope, elem]
  have lt₂ : k < cnt m₂ a := by rwa [count]
  have top₁ := F₁.top L₁ lt₁
  have top₂ := F₂.top L₂ lt₂
  obtain ⟨t₁, c₁, P₁, CA₁, l48₁, l50₁, l58₁, base₁, I₁, A₁⟩ :=
    h₁.fixed_setup_observed L₁ h₁.regionOffStack lt₁ F₁.elem top₁ (part_b_lt F₁.atPart)
  obtain ⟨t₂, c₂, P₂, CA₂, l48₂, l50₂, l58₂, base₂, I₂, A₂⟩ :=
    h₂.fixed_setup_observed L₂ h₂.regionOffStack lt₂ F₂.elem top₂ (part_b_lt F₂.atPart)
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  have addr := A.elementAddr h₁.entry
  have pre : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [I₁] at A₁
      rw [I₂] at A₂
      rw [A₁, A₂, sp, addr]
  have ci₁ := childIn52 h₁.entry F₁.atPart F₁.kind F₁.size F₁.nonempty F₁.divides F₁.limit F₁.step k lt₁ s₁ L₁.pre
  have ci₂ := childIn52 h₂.entry F₂.atPart F₂.kind F₂.size F₂.nonempty F₂.divides F₂.limit F₂.step k lt₂ s₂ L₂.pre
  have site : CallSite 1552 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨tr₁, f₁, n₁, Q₁, _, AC₁, O₁⟩ := h₁.self_call_observed h₁.regionOffStack ih₁
    (K := 2 ^ (72 * rank m₁ a)) (fun _ _ less => stepBound_child less) site CA₁ ci₁
  obtain ⟨tr₂, f₂, n₂, Q₂, _, AC₂, O₂⟩ := h₂.self_call_observed h₂.regionOffStack ih₂
    (K := 2 ^ (72 * rank m₂ a)) (fun _ _ less => stepBound_child less) site CA₂ ci₂
  have jEq : (nd m₂ a).element = (nd m₁ a).element := congrArg TypeNode.element node
  have tEq : tE m₂ a b p₂ k = tE m₁ a b p₁ k := by
    change (⟨p₂.next + k * (el m₂ a).memSize, b, formPlace⟩ : SlotRef) = ⟨p₁.next + k * (el m₁ a).memSize, b, formPlace⟩
    rw [start, elem]
  have sEq : (el m₂ a).sszSize = (el m₁ a).sszSize := congrArg TypeNode.sszSize elem
  have CA₂' := CA₂
  have O₂' := O₂
  rw [jEq, tEq, sEq] at CA₂'
  rw [jEq] at O₂'
  obtain ⟨call, length, _, cursors⟩ :=
    callPair h₁ h₂ E A site CA₁ CA₂' posEq (fun _ => nextEq) O₁ O₂'
  have steps : n₁ = n₂ := by rwa [Q₁.len, Q₂.len] at length
  have front₁ := P₁.append Q₁
  have front₂ := P₂.append (steps.symm ▸ Q₂)
  have S := SameObs.run_app P₁.run P₂.run pre call
  have child₁ := AC₁.res
  have child₂ := AC₂.res
  have success₁ : ∃ st, kid m₁ a (nd m₁ a).element (tE m₁ a b p₁ k) (el m₁ a).sszSize s₁ = .ok st := by
    cases X : kid m₁ a (nd m₁ a).element (tE m₁ a b p₁ k) (el m₁ a).sszSize s₁ with
    | error err =>
      have bad := pa_meas_of_err h₁.entry (walk_err_of_kid top₁ X)
      exact Bool.noConfusion (wr₁.symm.trans bad)
    | ok st => exact ⟨st, rfl⟩
  have success₂ : ∃ st, kid m₂ a (nd m₂ a).element (tE m₂ a b p₂ k) (el m₂ a).sszSize s₂ = .ok st := by
    cases X : kid m₂ a (nd m₂ a).element (tE m₂ a b p₂ k) (el m₂ a).sszSize s₂ with
    | error err =>
      have bad := pa_meas_of_err h₂.entry (walk_err_of_kid top₂ X)
      exact Bool.noConfusion (wr₂.symm.trans bad)
    | ok st => exact ⟨st, rfl⟩
  obtain ⟨s₁', X₁⟩ := success₁
  obtain ⟨s₂', X₂⟩ := success₂
  rw [X₁] at child₁
  rw [X₂] at child₂
  have rax₁ := child₁.1
  have rax₂ := child₂.1
  have cu₁ := child₁.2
  have cu₂ := child₂.2
  obtain ⟨eqPos, eqNext⟩ := cursors rax₁
  rw [cu₁.pos, cu₂.pos] at eqPos
  rw [cu₁.next, cu₂.next] at eqNext
  have pre₁ : decFixedEntries (kid m₁ a) (nd m₁ a).element (k + 1) p₁.next (el m₁ a).memSize b (el m₁ a).sszSize
      (stF m₁ a r b p₁) = .ok s₁' := by
    rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ (kid m₁ a) (nd m₁ a).element k p₁.next
      (el m₁ a).memSize b (el m₁ a).sszSize (stF m₁ a r b p₁), L₁.pre]
    change kid m₁ a (nd m₁ a).element (tE m₁ a b p₁ k) (el m₁ a).sszSize s₁ = .ok s₁'
    exact X₁
  have pre₂ : decFixedEntries (kid m₂ a) (nd m₂ a).element (k + 1) p₂.next (el m₂ a).memSize b (el m₂ a).sszSize
      (stF m₂ a r b p₂) = .ok s₂' := by
    rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ (kid m₂ a) (nd m₂ a).element k p₂.next
      (el m₂ a).memSize b (el m₂ a).sszSize (stF m₂ a r b p₂), L₂.pre]
    change kid m₂ a (nd m₂ a).element (tE m₂ a b p₂ k) (el m₂ a).sszSize s₂ = .ok s₂'
    exact X₂
  obtain ⟨x₁, w₁, R₁, W₁, J₁, B₁⟩ := h₁.fixed_next_observed (f := f₁) (r := r) (b := b) (stp := p₁) (k := k) (st'' := s₁')
    ⟨AC₁.core, cu₁, AC₁.rip⟩ rax₁ F₁.elem h₁.regionOffStack lt₁
    (by rw [AC₁.regs .r15 (by simp [calleeSaved]), base₁])
    (by rw [h₁.lw_after AC₁ 0x48 (by decide), l48₁]) (by rw [h₁.lw_after AC₁ 0x50 (by decide), l50₁])
    (by rw [h₁.lw_after AC₁ 0x58 (by decide), l58₁]) pre₁
  obtain ⟨x₂, w₂, R₂, W₂, J₂, B₂⟩ := h₂.fixed_next_observed (f := f₂) (r := r) (b := b) (stp := p₂) (k := k) (st'' := s₂')
    ⟨AC₂.core, cu₂, AC₂.rip⟩ rax₂ F₂.elem h₂.regionOffStack lt₂
    (by rw [AC₂.regs .r15 (by simp [calleeSaved]), base₂])
    (by rw [h₂.lw_after AC₂ 0x48 (by decide), l48₂]) (by rw [h₂.lw_after AC₂ 0x50 (by decide), l50₂])
    (by rw [h₂.lw_after AC₂ 0x58 (by decide), l58₂]) pre₂
  have T : SameObs e₁ e₂ (observe f₁ (x₁.map Prod.snd)) (observe f₂ (x₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := f₁) (s₂ := f₂) E J₁ J₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [J₁] at B₁
      rw [J₂] at B₂
      rw [B₁, B₂, sp, addr]
  exact ⟨_, _, _, _, _, front₁.append R₁, front₂.append R₂,
    FixedSeqEnd.next W₁ W₂ eqPos.symm eqNext.symm, SameObs.run_app front₁.run front₂.run S T⟩

private theorem fixedWriteLoop {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {r b : Nat} {p₁ p₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (callPair : SelfCallPairAt m₁ a)
    (wr₁ : writes m₁ a = true) (wr₂ : writes m₂ a = true)
    (F₁ : FixedSeqFacts m₁ a r b p₁) (F₂ : FixedSeqFacts m₂ a r b p₂)
    (start : p₂.next = p₁.next) (count : cnt m₂ a = cnt m₁ a) (d : Nat) :
    ∀ {u₁ u₂ : Cpu} {k : Nat} {s₁ s₂ : DState}, k + d = cnt m₁ a →
      FixedSeqLoop e₁ m₁ a u₁ r b p₁ k s₁ → FixedSeqLoop e₂ m₂ a u₂ r b p₂ k s₂ →
      s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  induction d with
  | zero =>
    intro u₁ u₂ k s₁ s₂ eq L₁ L₂ _ _
    exact fixed_exit_same h₁ h₂ E L₁ L₂ (by omega) (by rw [count]; omega)
  | succ d IH =>
    intro u₁ u₂ k s₁ s₂ eq L₁ L₂ pos next
    obtain ⟨n, t₁, v₁, t₂, v₂, P₁, P₂, goal, O⟩ :=
      fixedSequenceWriteIter h₁ h₂ E A ih₁ ih₂ callPair wr₁ wr₂ F₁ F₂ L₁ L₂ start pos next (by omega)
    cases goal with
    | refused C => exact ⟨_, _, _, _, _, P₁, P₂, C, O⟩
    | next C₁ C₂ pos' next' => exact paired_prefix P₁ P₂ O (IH (by omega) C₁ C₂ pos' next')

private theorem sequenceInitialStores {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {r b : Nat} {s : DState} (F : FixedSeqFacts m a r b s) (wr : writes m a = true) :
    ∃ fin, walk m a = .ok fin ∧ partRefWrite r s.next b (cnt m a) ∈ fin.writes ∧
      ∃ ws, fin.writes = (s.store (partRefWrite r s.next b (cnt m a))).writes ++ ws := by
  obtain ⟨fin, ok⟩ : ∃ fin, walk m a = .ok fin := by
    obtain ⟨fin, ok, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a h.entry wr
    exact ⟨fin, by rwa [walk_eq]⟩
  have fixed := ok
  rw [walk_step, F.step, pe_elems_fixed F.size F.nonempty F.divides F.limit] at fixed
  obtain ⟨stf, hstf, _, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.finish_inv _ _ _ fixed
  have step : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok stf) := by
    rw [F.step, pe_elems_fixed F.size F.nonempty F.divides F.limit]
    exact congrArg _ hstf
  obtain ⟨fin', ok', suffix, stores⟩ := h.fin_of_step step
  have grow : ∀ st k out, kid m a (nd m a).element ⟨s.next + k * (el m a).memSize, b, formPlace⟩
      (el m a).sszSize st = .ok out → ∃ ws, out.writes = st.writes ++ ws :=
    fun _ _ _ hs => kid_prefix hs
  have empty : (List.range 0).foldlM
      (fun st k => kid m a (nd m a).element ⟨s.next + k * (el m a).memSize, b, formPlace⟩ (el m a).sszSize st)
      (stF m a r b s) = .ok (stF m a r b s) := rfl
  obtain ⟨ws, growStores⟩ := fold_tail grow (cnt m a) 0 (stF m a r b s) empty (by rw [Nat.zero_add]; exact hstf)
  refine ⟨fin', ok', hW_fixed h.entry wr F.kind F.size F.nonempty F.divides F.limit F.step fin' ok', ws ++ suffix, ?_⟩
  rw [stores, growStores, List.append_assoc]
  rfl

set_option maxHeartbeats 2800000 in
theorem fixedSequenceWriteLoop (functional : specW.Equal .x86_64 stepBound machineW) (m₁ : Bytes) (a : Args)
    (callPair : SelfCallPairAt m₁ a) : FixedSequenceWriteLoopAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A wr₁ wr₂ pos next kind size nonempty divides limit at₁ at₂ walk₁ walk₂ L₁ L₂
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have kind₂ : (nd m₂ a).kind = kindVector ∨ (nd m₂ a).kind = kindList := by rwa [node]
  have hel₁ := pe_elem h₁.entry kind
  have hel₂ := pe_elem h₂.entry kind₂
  have elem : el m₂ a = el m₁ a := by
    unfold el
    rw [node]
    exact Ssz.Proofs.Reference.Frame.nodeRec_same
      (Ssz.Proofs.Reference.Frame.descSame_of_agree h₁.entry.1.1 A.descriptor) hel₁
  have count : cnt m₂ a = cnt m₁ a := by unfold cnt; rw [A.scope, elem]
  have start : s₂.next = s₁.next := by
    rwa [Nat.mod_eq_of_lt (part_next_lt h₁.entry at₁), Nat.mod_eq_of_lt (part_next_lt h₂.entry at₂)] at next
  have F₁ : FixedSeqFacts m₁ a r b s₁ := ⟨at₁, kind, hel₁, size, nonempty, divides, limit, walk₁⟩
  have size₂ : (el m₂ a).sszSize ≠ 0 := fun zero => size ((congrArg TypeNode.sszSize elem).symm.trans zero)
  have nonempty₂ : scope m₂ a ≠ 0 := fun zero => nonempty (A.scope.symm.trans zero)
  have divides₂ : scope m₂ a % (el m₂ a).sszSize = 0 := by rw [A.scope, elem]; exact divides
  have limit₂ : cnt m₂ a ≤ (nd m₂ a).length := by rw [count, node]; exact limit
  have F₂ : FixedSeqFacts m₂ a r b s₂ := ⟨at₂, kind₂, hel₂, size₂, nonempty₂, divides₂, limit₂, walk₂⟩
  have run (m : Bytes) : IH stepBound m a := by
    intro mc ca less entry e adm
    exact functional e mc ca entry adm
  obtain ⟨fin₁, ok₁, mem₁, suffix₁⟩ := sequenceInitialStores h₁ F₁ wr₁
  obtain ⟨fin₂, ok₂, mem₂, suffix₂⟩ := sequenceInitialStores h₂ F₂ wr₂
  obtain ⟨t₁, v₁, P₁, C₁, i₁, O₁⟩ := sequenceWriteInitRun h₁ L₁ hel₁ wr₁ at₁ ok₁ mem₁ suffix₁
  obtain ⟨t₂, v₂, P₂, C₂, i₂, O₂⟩ := sequenceWriteInitRun h₂ L₂ hel₂ wr₂ at₂ ok₂ mem₂ suffix₂
  have O : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [fixedSequenceWriteInitCode, partRefWriterCode, List.append_assoc, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [i₁] at O₁
      rw [i₂] at O₂
      have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
      rw [O₁, O₂]
      unfold fixedSequenceWriteInitAccess
      rw [sp, A.elementAddr h₁.entry]
  have pos' : (stF m₂ a r b s₂).pos = (stF m₁ a r b s₁).pos := pos
  have next' : (stF m₂ a r b s₂).next % 2 ^ 64 = (stF m₁ a r b s₁).next % 2 ^ 64 := by
    change (s₂.next + roundUp8 ((el m₂ a).memSize * cnt m₂ a)) % 2 ^ 64 = _
    rw [start, elem, count] <;> rfl
  exact paired_prefix P₁ P₂ O (fixedWriteLoop h₁ h₂ E A (run m₁) (run m₂) callPair wr₁ wr₂ F₁ F₂ start count
    (cnt m₁ a) (by omega) C₁ C₂ pos' next')

end Ssz.X86_64.ssz_decode_value.DecodePub
