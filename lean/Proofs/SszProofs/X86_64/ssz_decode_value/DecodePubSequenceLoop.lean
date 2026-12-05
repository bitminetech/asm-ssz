import SszProofs.X86_64.ssz_decode_value.DecodePubSequenceChild

/-! The checked iteration and terminal condition form the paired fixed-sequence loop. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (e_sub)

private theorem fixed_exit_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b k : Nat} {stp s : DState} (L : FixedSeqLoop e m a u r b stp k s) (done : k = cnt m a) :
    ∃ t v, DPiece e m a u v t 2 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 1994 ∧ CurAt e m a v s ∧
      t.map Prod.snd = [i1491, i1497] ∧ accessList (observe u (t.map Prod.snd)) = [⟨false, SP e + 0x50#64, 8⟩] := by
  have G : TracePoint e m a u 1491 s := ⟨L.core, L.cursor, L.pc⟩
  obtain ⟨safe, word⟩ := h.rdS L.core 0x50 (by decide)
  obtain ⟨v, P, C, _, _, flag⟩ := h.piece_adv G i1491_l rfl rfl
    (by rw [accessOf_cmpMI .rsp 0x50#64 0#64 6 u]; exact safe)
    (ssz_get_generalized_index.cmpMI_step u L.core.fr.live .rsp 0x50#64 0#64 6) (keepR0 _) (df_sub _ _ _ _)
  have hold : Cc.e.eval v.flags = true := by rw [flag, e_sub, word, L.l50, done, Nat.sub_self]; rfl
  obtain ⟨Q, D⟩ := h.piece_jt C i1497_l 1994 (by decide) (by rw [offset_eq]; rfl) hold
  have A : accessList (observe u [i1491]) = [⟨false, SP e + 0x50#64, 8⟩] := by
    simp [observe, accessList, accessOf_cmpMI, L.core.fr.rsp]
  have B : accessList (observe v [i1497]) = [] := by simp [observe, accessList, accessOf_jcc]
  exact ⟨_, _, P.append Q, D.core, D.rip, D.cur, rfl,
    by simpa only [List.append_nil] using piece_access_append P Q A B⟩

theorem fixed_exit_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b k : Nat}
    {p₁ p₂ s₁ s₂ : DState} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (L₁ : FixedSeqLoop e₁ m₁ a u₁ r b p₁ k s₁) (L₂ : FixedSeqLoop e₂ m₂ a u₂ r b p₂ k s₂)
    (done₁ : k = cnt m₁ a) (done₂ : k = cnt m₂ a) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, P₁, C₁, ip₁, U₁, I₁, A₁⟩ := fixed_exit_run h₁ L₁ done₁
  obtain ⟨t₂, v₂, P₂, C₂, ip₂, U₂, I₂, A₂⟩ := fixed_exit_run h₂ L₂ done₂
  refine ⟨_, _, _, _, _, P₁, P₂, BodyEnd.success C₁ C₂ ip₁ ip₂ U₁ U₂,
    ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · rw [I₁] at A₁
    rw [I₂] at A₂
    have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
    rw [A₁, A₂, sp]

private theorem fixed_loop_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {r b : Nat} {p₁ p₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (traceIH : TraceIH m₁ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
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
      fixed_sequence_iter_same h₁ h₂ E A ih₁ ih₂ traceIH mode₁ mode₂ F₁ F₂ L₁ L₂ start pos next (by omega)
    cases goal with
    | refused C => exact ⟨_, _, _, _, _, P₁, P₂, C, O⟩
    | next C₁ C₂ pos' next' => exact paired_prefix P₁ P₂ O (IH (by omega) C₁ C₂ pos' next')

set_option maxHeartbeats 2500000 in
theorem fixed_sequence_loop (functional : specW.Equal .x86_64 stepBound machineW) (m₁ : Bytes) (a : Args)
    (traceIH : TraceIH m₁ a) : FixedSequenceLoopAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A mode₁ mode₂ pos next kind size nonempty divides limit at₁ at₂ walk₁ walk₂ L₁ L₂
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
  obtain ⟨t₁, v₁, t₂, v₂, P₁, P₂, C₁, C₂, O⟩ := sequence_init_same h₁ h₂ E A kind mode₁ mode₂ L₁ L₂
  have pos' : (stF m₂ a r b s₂).pos = (stF m₁ a r b s₁).pos := pos
  have next' : (stF m₂ a r b s₂).next % 2 ^ 64 = (stF m₁ a r b s₁).next % 2 ^ 64 := by
    change (s₂.next + roundUp8 ((el m₂ a).memSize * cnt m₂ a)) % 2 ^ 64 = _
    rw [start, elem, count] <;> rfl
  exact paired_prefix P₁ P₂ O (fixed_loop_same h₁ h₂ E A (run m₁) (run m₂) traceIH mode₁ mode₂ F₁ F₂ start count
    (cnt m₁ a) (by omega) C₁ C₂ pos' next')

end Ssz.X86_64.ssz_decode_value.DecodePub
