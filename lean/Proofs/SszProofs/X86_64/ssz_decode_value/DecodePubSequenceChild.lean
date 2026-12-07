import SszProofs.X86_64.ssz_decode_value.DecodePubSequenceIter
import SszProofs.X86_64.ssz_decode_value.PathF9

/-! One paired fixed-sequence child call and its loop continuation. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

structure FixedSeqFacts (m : Bytes) (a : Args) (r b : Nat) (s : DState) : Prop where
  atPart : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b s
  kind : (nd m a).kind = kindVector ∨ (nd m a).kind = kindList
  elem : (nd m a).element < (D m a).nodesCount
  size : (el m a).sszSize ≠ 0
  nonempty : scope m a ≠ 0
  divides : scope m a % (el m a).sszSize = 0
  limit : cnt m a ≤ (nd m a).length
  step : peWalk m a r b s

theorem FixedSeqFacts.top {e : Env} {m : Bytes} {a : Args} {u : Cpu} {r b k : Nat} {stp s : DState}
    (F : FixedSeqFacts m a r b stp) (L : FixedSeqLoop e m a u r b stp k s) (lt : k < cnt m a) :
    TopCall m a (nd m a).element (tE m a b stp k) (el m a).sszSize s := by
  obtain ⟨k1, k2, k3⟩ := pe_kinds F.kind
  exact DecCall.elemFixed r b stp F.atPart k1 k2 k3 F.size F.nonempty F.divides F.limit k lt s L.pre

private theorem fixed_call_error_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (C : Core e m a u) (pc : u.rip = pcOf dv e.link 1557) (rax : u.regs.get .rax ≠ 0) :
    ∃ t v, DPiece e m a u v t 2 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 2131 ∧ v.mem = u.mem ∧ v.regs = u.regs ∧
      t.map Prod.snd = [i1557, i1560] := by
  obtain ⟨t, w, P, C', ip, R, M, flag⟩ := h.pf_testC C i1557_l pc
  have taken : Cc.ne.eval w.flags = true := by
    rw [flag, Bool.not_eq_true']
    exact decide_eq_false rax
  obtain ⟨q, v, Q, C'', M', R', ip'⟩ :=
    h.pa_jcc_taken C' i1560_l ip 2131 (by decide) (by rw [offset_eq]; rfl) taken
  have I := PF.mapped_piece P C pc i1557_l
  have J := PF.mapped_piece Q C' ip i1560_l
  exact ⟨_, _, P.append Q, C'', ip', M'.trans M, R'.trans R, by simp [List.map_append, I, J]⟩

inductive FixedSeqEnd (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (r b : Nat) (p₁ p₂ : DState) (k : Nat) (v₁ v₂ : Cpu) : Prop where
  | refused : BodyEnd e₁ e₂ m₁ m₂ a v₁ v₂ → FixedSeqEnd e₁ e₂ m₁ m₂ a r b p₁ p₂ k v₁ v₂
  | next {s₁ s₂ : DState} : FixedSeqLoop e₁ m₁ a v₁ r b p₁ (k + 1) s₁ → FixedSeqLoop e₂ m₂ a v₂ r b p₂ (k + 1) s₂ →
      s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → FixedSeqEnd e₁ e₂ m₁ m₂ a r b p₁ p₂ k v₁ v₂

set_option maxHeartbeats 8000000 in
theorem fixed_sequence_iter_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {r b k : Nat} {p₁ p₂ s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (traceIH : TraceIH m₁ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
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
  have noWrite₁ : writes m₁ a = false := by simp [writes, mode₁]
  have noWrite₂ : writes m₂ a = false := by simp [writes, mode₂]
  obtain ⟨call, length⟩ := self_call_same h₁ h₂ E A traceIH site mode₁ mode₂ CA₁ CA₂' posEq (fun _ => nextEq) O₁ O₂'
  obtain ⟨status, cursors⟩ := self_call_results_same h₁ h₂ E A ih₁ ih₂ noWrite₁ noWrite₂ CA₁ CA₂' posEq
    (fun _ => nextEq) O₁ O₂'
  have steps : n₁ = n₂ := by rwa [Q₁.len, Q₂.len] at length
  have front₁ := P₁.append Q₁
  have front₂ := P₂.append (steps.symm ▸ Q₂)
  have S := SameObs.run_app P₁.run P₂.run pre call
  have child₁ := AC₁.res
  have child₂ := AC₂.res
  cases X₁ : kid m₁ a (nd m₁ a).element (tE m₁ a b p₁ k) (el m₁ a).sszSize s₁ with
  | error err =>
    rw [X₁] at child₁
    obtain ⟨rax₁, fit₁, keep₁⟩ := child₁
    have nz := (Ssz.Proofs.Reference.DecodeRequests2.child_err m₁ a _ _ _ _ err h₁.entry top₁ X₁).1
    have ne₁ : f₁.regs.get .rax ≠ 0 := by rw [rax₁]; exact fun eq => nz ((nv_eq_lit fit₁ (by decide)).mp eq)
    have ne₂ : f₂.regs.get .rax ≠ 0 := status ▸ ne₁
    cases X₂ : kid m₂ a (nd m₂ a).element (tE m₂ a b p₂ k) (el m₂ a).sszSize s₂ with
    | error err₂ =>
      rw [X₂] at child₂
      obtain ⟨rax₂, fit₂, keep₂⟩ := child₂
      have eq : err₂ = err := (nv_eq_lit fit₂ fit₁).mp (rax₂.symm.trans (status.symm.trans rax₁))
      subst err₂
      obtain ⟨x₁, w₁, R₁, F₁', ip₁, M₁, G₁, J₁⟩ := fixed_call_error_run h₁ AC₁.core AC₁.rip ne₁
      obtain ⟨x₂, w₂, R₂, F₂', ip₂, M₂, G₂, J₂⟩ := fixed_call_error_run h₂ AC₂.core AC₂.rip ne₂
      have T : SameObs e₁ e₂ (observe f₁ (x₁.map Prod.snd)) (observe f₂ (x₂.map Prod.snd)) := by
        refine ssz_subtree_root.sameObs_block (s₁ := f₁) (s₂ := f₂) E J₁ J₂ ?_ ?_
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> rfl
        · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
      have K₁ : KeepM e₁ m₁ a w₁.mem := by rw [M₁]; exact keep₁ noWrite₁
      have K₂ : KeepM e₂ m₂ a w₂.mem := by rw [M₂]; exact keep₂ noWrite₂
      exact ⟨_, _, _, _, _, front₁.append R₁, front₂.append R₂,
        FixedSeqEnd.refused (BodyEnd.refusal F₁'.fr F₂'.fr ip₁ ip₂ K₁ K₂ fit₁ (by rw [G₁, rax₁]) (by rw [G₂, rax₂])
          (walk_err_of_kid top₁ X₁) (walk_err_of_kid top₂ X₂)),
        SameObs.run_app front₁.run front₂.run S T⟩
    | ok s => rw [X₂] at child₂; exact absurd child₂.1 ne₂
  | ok s₁' =>
    rw [X₁] at child₁
    obtain ⟨rax₁, cu₁⟩ := child₁
    have rax₂ : f₂.regs.get .rax = 0 := status.symm.trans rax₁
    cases X₂ : kid m₂ a (nd m₂ a).element (tE m₂ a b p₂ k) (el m₂ a).sszSize s₂ with
    | error err =>
      rw [X₂] at child₂
      obtain ⟨ax, fit, _⟩ := child₂
      have nz := (Ssz.Proofs.Reference.DecodeRequests2.child_err m₂ a _ _ _ _ err h₂.entry top₂ X₂).1
      exact absurd ((nv_eq_lit fit (by decide)).mp (ax.symm.trans rax₂)) nz
    | ok s₂' =>
      rw [X₂] at child₂
      obtain ⟨_, cu₂⟩ := child₂
      have ⟨eqPos, eqNext⟩ := cursors rax₁
      rw [cu₁.pos, cu₂.pos] at eqPos
      rw [cu₁.next, cu₂.next] at eqNext
      have pre₁ : decFixedEntries (kid m₁ a) (nd m₁ a).element (k + 1) p₁.next (el m₁ a).memSize b (el m₁ a).sszSize
          (stF m₁ a r b p₁) = .ok s₁' := by rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ, L₁.pre]; exact X₁
      have pre₂ : decFixedEntries (kid m₂ a) (nd m₂ a).element (k + 1) p₂.next (el m₂ a).memSize b (el m₂ a).sszSize
          (stF m₂ a r b p₂) = .ok s₂' := by rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ, L₂.pre]; exact X₂
      obtain ⟨x₁, w₁, R₁, W₁, J₁, B₁⟩ := h₁.fixed_next_observed
        ⟨AC₁.core, cu₁, AC₁.rip⟩ rax₁ F₁.elem h₁.regionOffStack lt₁
        (by rw [AC₁.regs .r15 (by simp [calleeSaved]), base₁])
        (by rw [h₁.lw_after AC₁ 0x48 (by decide), l48₁]) (by rw [h₁.lw_after AC₁ 0x50 (by decide), l50₁])
        (by rw [h₁.lw_after AC₁ 0x58 (by decide), l58₁]) pre₁
      obtain ⟨x₂, w₂, R₂, W₂, J₂, B₂⟩ := h₂.fixed_next_observed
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

end Ssz.X86_64.ssz_decode_value.DecodePub
