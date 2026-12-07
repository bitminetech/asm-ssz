import SszProofs.X86_64.ssz_decode_value.DecodePubVariableChild
import SszProofs.X86_64.ssz_decode_value.DecodePubVariableAgree

/-! Joint induction over the checked variable-size child entries. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable nestedStart)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem nest_exit_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b count k : Nat}
    {p₁ p₂ s₁ s₂ : DState} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (F₁ : NestF m₁ a r b p₁ count) (F₂ : NestF m₂ a r b p₂ count)
    (L₁ : NestTrace e₁ m₁ a u₁ r b p₁ count k s₁) (L₂ : NestTrace e₂ m₂ a u₂ r b p₂ count k s₂)
    (done : k = count) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, P₁, C₁, I₁, A₁⟩ := h₁.nest_exit_observed F₁ L₁ done
  obtain ⟨t₂, v₂, P₂, C₂, I₂, A₂⟩ := h₂.nest_exit_observed F₂ L₂ done
  refine ⟨_, _, _, _, _, P₁, P₂, BodyEnd.success C₁.core C₂.core C₁.rip C₂.rip C₁.cur C₂.cur,
    ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · rw [I₁] at A₁
    rw [I₂] at A₂
    have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
    rw [A₁, A₂, sp]

theorem nest_loop_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {r b count : Nat} {p₁ p₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (ih₁ : IH stepBound m₁ a) (ih₂ : IH stepBound m₂ a) (pair : SelfCallPairAt m₁ a)
    (F₁ : NestF m₁ a r b p₁ count) (F₂ : NestF m₂ a r b p₂ count) (d : Nat) :
    ∀ {u₁ u₂ : Cpu} {k : Nat} {s₁ s₂ : DState}, k + d = count →
      NestTrace e₁ m₁ a u₁ r b p₁ count k s₁ → NestTrace e₂ m₂ a u₂ r b p₂ count k s₂ →
      s₂.pos = s₁.pos → s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64 → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  induction d with
  | zero =>
    intro u₁ u₂ k s₁ s₂ eq L₁ L₂ _ _
    exact nest_exit_same h₁ h₂ E F₁ F₂ L₁ L₂ (by omega)
  | succ d IH =>
    intro u₁ u₂ k s₁ s₂ eq L₁ L₂ pos next
    obtain ⟨n, t₁, v₁, t₂, v₂, P₁, P₂, result, O⟩ :=
      nest_iter_same h₁ h₂ E A ih₁ ih₂ pair F₁ F₂ L₁ L₂ pos next (by omega)
    cases result with
    | refused C => exact ⟨_, _, _, _, _, P₁, P₂, C, O⟩
    | next C₁ C₂ pos' next' => exact paired_prefix P₁ P₂ O (IH (by omega) C₁ C₂ pos' next')

theorem table_scope {m : Bytes} {n : TypeNode} {s e p c : Nat}
    (table : varTable m n s e p = .ok c) : 4 * c ≤ s := by
  unfold varTable at table
  simp only at table
  split_ifs at table <;> (try cases table) <;> omega

/-- Every accepted offset table is followed by the same sequence of recursive child calls. -/
theorem variable_children (functional : specW.Equal .x86_64 stepBound machineW) (m₁ : Bytes) (a : Args)
    (traceIH : TraceIH m₁ a) (kind : (nd m₁ a).kind = kindVector ∨ (nd m₁ a).kind = kindList) :
    VariableChildrenAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ r b count k s₁ s₂ h₁ h₂ E A mode₁ mode₂ pos next size nonempty
    at₁ at₂ walk₁ walk₂ countFit tab₁ tab₂ check₁ check₂ L₁ L₂
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have kind₂ : (nd m₂ a).kind = kindVector ∨ (nd m₂ a).kind = kindList := by rwa [node]
  have elem : el m₂ a = el m₁ a := by
    unfold el
    rw [node]
    exact Ssz.Proofs.Reference.Frame.nodeRec_same
      (Ssz.Proofs.Reference.Frame.descSame_of_agree h₁.entry.1.1 A.descriptor) (pe_elem h₁.entry kind)
  have size₂ : (el m₂ a).sszSize = 0 := by rwa [elem]
  have nonempty₂ : ¬((nd m₂ a).kind ≠ kindVector ∧ scope m₂ a = 0) := by rwa [node, A.scope]
  have hpos₁ := pe_pos at₁
  have hpos₂ := pe_pos at₂
  have F₁ : NestF m₁ a r b s₁ count := ⟨at₁, walk₁, kind, size, nonempty,
    by simpa only [hpos₁] using tab₁, by simpa only [hpos₁] using check₁,
    by simpa only [hpos₁] using ev_tab_fit tab₁, table_scope tab₁⟩
  have F₂ : NestF m₂ a r b s₂ count := ⟨at₂, walk₂, kind₂, size₂, nonempty₂,
    by simpa only [hpos₂] using tab₂, by simpa only [hpos₂] using check₂,
    by simpa only [hpos₂] using ev_tab_fit tab₂, table_scope tab₂⟩
  have run (m : Bytes) : IH stepBound m a := by
    intro mc ca less entry e adm
    exact functional e mc ca entry adm
  obtain ⟨t₁, v₁, P₁, C₁, I₁, A₁⟩ := nest_init_observed h₁ L₁ F₁ mode₁
  obtain ⟨t₂, v₂, P₂, C₂, I₂, A₂⟩ := nest_init_observed h₂ L₂ F₂ mode₂
  have O : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [I₁] at A₁
      rw [I₂] at A₂
      have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
      rw [A₁, A₂, sp]
  have pos' : (nestedStart r b s₂ count).pos = (nestedStart r b s₁ count).pos := by
    change s₂.pos + 4 * count = s₁.pos + 4 * count
    rw [pos]
  exact paired_prefix P₁ P₂ O
    (nest_loop_same h₁ h₂ E A (run m₁) (run m₂) (self_call_pair_measure functional traceIH mode₁) F₁ F₂ count (by omega) C₁ C₂ pos' next)

end Ssz.X86_64.ssz_decode_value.DecodePub
