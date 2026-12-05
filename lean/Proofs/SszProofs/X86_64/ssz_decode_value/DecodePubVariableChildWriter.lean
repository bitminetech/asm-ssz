import SszProofs.X86_64.ssz_decode_value.DecodePubVariableChildren
import SszProofs.X86_64.ssz_decode_value.DecodePubVariableChildWriteInit
import SszProofs.X86_64.ssz_decode_value.DecodePubWriteCall

/-! The writing sequence enters the shared child loop after storing its PartRef. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable nestedStart)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- Every accepted offset table is followed by the same sequence of recursive child calls. -/
theorem variable_children_write (functional : specW.Equal .x86_64 stepBound machineW) (m₁ : Bytes) (a : Args)
    (traceIH : WriteTraceIH m₁ a) (wr : writes m₁ a = true) (kind : (nd m₁ a).kind = kindVector ∨ (nd m₁ a).kind = kindList) :
    VariableChildrenCoreAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ r b count k s₁ s₂ h₁ h₂ E A pos next size nonempty
    at₁ at₂ walk₁ walk₂ countFit tab₁ tab₂ check₁ check₂ L₁ L₂
  have wr₂ : writes m₂ a = true := (writes_iff _ _).mpr (A.write.trans ((writes_iff _ _).mp wr))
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
  obtain ⟨t₁, v₁, P₁, C₁, I₁, A₁⟩ := nest_init_write_observed h₁ L₁ F₁ countFit wr
  obtain ⟨t₂, v₂, P₂, C₂, I₂, A₂⟩ := nest_init_write_observed h₂ L₂ F₂ countFit wr₂
  have O : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [I₁] at A₁
      rw [I₂] at A₂
      have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
      rw [A₁, A₂, sp]
  have pos' : (nestedStart r b s₂ count).pos = (nestedStart r b s₁ count).pos := by
    change s₂.pos + 4 * count = s₁.pos + 4 * count
    rw [pos]
  exact paired_prefix P₁ P₂ O
    (nest_loop_same h₁ h₂ E A (run m₁) (run m₂) (self_call_pair_write functional traceIH wr) F₁ F₂ count (by omega) C₁ C₂ pos' next)

end Ssz.X86_64.ssz_decode_value.DecodePub
