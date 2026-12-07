import SszProofs.X86_64.ssz_decode_value.DecodePubVariableListEnd
import SszProofs.X86_64.ssz_decode_value.DecodePubVariableAgree

/-! The list validates its first offset before entering the common offset-table loop. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

set_option maxHeartbeats 8000000 in
theorem variable_list_table_general (m₁ : Bytes) (a : Args) (tail : ((nd m₁ a).kind = kindVector ∨ (nd m₁ a).kind = kindList) → VariableChildrenCoreAt m₁ a) : VariableListTableCoreAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A posEq next size kind min at₁ at₂ walk₁ walk₂ L₁ L₂
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have lo : pos m₁ a ≤ s₁.pos := (pe_pos at₁).ge
  have lo₂ : pos m₂ a ≤ s₂.pos := by rwa [A.cursorPos, posEq]
  have valid₁ : s₁.pos ≤ endAddr m₁ a := by rw [pe_pos at₁]; exact (enc_fit h₁.entry).1
  have valid₂ : s₂.pos ≤ endAddr m₂ a := by rwa [A.endAddr, posEq]
  have nvec : (nd m₁ a).kind ≠ kindVector := by rw [kind]; decide
  have nzScope : ¬((nd m₁ a).kind ≠ kindVector ∧ scope m₁ a = 0) := fun x => by omega
  obtain ⟨t₁, v₁, P₁, C₁, I₁, A₁⟩ := variable_list_span_run h₁ L₁ valid₁
  obtain ⟨t₂, v₂, P₂, C₂, I₂, A₂⟩ := variable_list_span_run h₂ L₂ valid₂
  have O : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> rfl
    · rw [I₁] at A₁
      rw [I₂] at A₂
      rw [A₁, A₂]
  apply paired_prefix P₁ P₂ O
  have alt : endAddr m₂ a < s₂.pos + 4 ↔ endAddr m₁ a < s₁.pos + 4 := by rw [A.endAddr, posEq]
  by_cases short : endAddr m₁ a < s₁.pos + 4
  · have table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .error Ssz.Status.TRUNCATED := by
      unfold varTable
      rw [if_neg nvec, if_neg (by omega), if_pos (by omega)]
    exact paired_refusal_any h₁ h₂ E A C₁.state.core C₂.state.core C₁.state.cursor C₂.state.cursor
      (by simpa only [if_pos short] using C₁.state.pc) (by simpa only [if_pos (alt.mpr short)] using C₂.state.pc)
      (ev_walk_tab walk₁ size nzScope table) (by decide) i2035_l i2040_l (by decide) (by rw [offset_eq]; rfl)
  have noShort₂ : ¬endAddr m₂ a < s₂.pos + 4 := fun q => short (alt.mp q)
  have S₁ : VariableListSpan e₁ m₁ a v₁ r b s₁ 1726 := by simpa only [if_neg short] using C₁
  have S₂ : VariableListSpan e₂ m₂ a v₂ r b s₂ 1726 := by simpa only [if_neg noShort₂] using C₂
  have offset : u32At m₂ s₂.pos = u32At m₁ s₁.pos := by rw [posEq]; exact A.offset32 ⟨lo, by omega⟩
  obtain ⟨l₁, v₁', P₁', B₁, I₁', A₁'⟩ := list_offset_load h₁ S₁ ⟨lo, by omega⟩
  obtain ⟨l₂, v₂', P₂', B₂, I₂', A₂'⟩ := list_offset_load h₂ S₂ ⟨lo₂, by omega⟩
  have O' : SameObs e₁ e₂ (observe v₁ (l₁.map Prod.snd)) (observe v₂ (l₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E I₁' I₂'
    · intro i hi
      have : i = i1726 := List.mem_singleton.mp hi
      subst i
      rfl
    · rw [I₁'] at A₁'
      rw [I₂'] at A₂'
      rw [A₁', A₂', posEq]
  apply paired_prefix P₁' P₂' O'
  obtain ⟨qmin₁, vmin₁, Qmin₁, Cmin₁, Imin₁⟩ := list_offset_min h₁ B₁
  obtain ⟨qmin₂, vmin₂, Qmin₂, Cmin₂, Imin₂⟩ := list_offset_min h₂ B₂
  have Omin : SameObs e₁ e₂ (observe v₁' (qmin₁.map Prod.snd)) (observe v₂' (qmin₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := v₁') (s₂ := v₂') E Imin₁ Imin₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · simp [observe, accessList, accessOf_binRegImm, accessOf_jcc]
  apply paired_prefix Qmin₁ Qmin₂ Omin
  have compmin : (u32At m₂ s₂.pos < 4) ↔ (u32At m₁ s₁.pos < 4) := by rw [offset]
  by_cases badmin : u32At m₁ s₁.pos < 4
  · have table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .error Ssz.Status.OFFSET_BELOW_TABLE := by
      unfold varTable
      rw [if_neg nvec, if_neg (by omega), if_neg (by omega), if_pos badmin]
    exact paired_refusal_any h₁ h₂ E A Cmin₁.span.state.core Cmin₂.span.state.core
      Cmin₁.span.state.cursor Cmin₂.span.state.cursor
      (by simpa only [if_pos badmin] using Cmin₁.span.state.pc)
      (by simpa only [if_pos (compmin.mpr badmin)] using Cmin₂.span.state.pc)
      (ev_walk_tab walk₁ size nzScope table) (by decide) i2105_l i2110_l (by decide) (by rw [offset_eq]; rfl)
  have goodmin₂ : ¬(u32At m₂ s₂.pos < 4) := fun q => badmin (compmin.mp q)
  have N₁ : VariableListOffset e₁ m₁ a vmin₁ r b s₁ 1738 := by simpa only [if_neg badmin] using Cmin₁
  have N₂ : VariableListOffset e₂ m₂ a vmin₂ r b s₂ 1738 := by simpa only [if_neg goodmin₂] using Cmin₂
  obtain ⟨qalign₁, valign₁, Qalign₁, Calign₁, Ialign₁⟩ := list_offset_align h₁ N₁
  obtain ⟨qalign₂, valign₂, Qalign₂, Calign₂, Ialign₂⟩ := list_offset_align h₂ N₂
  have Oalign : SameObs e₁ e₂ (observe vmin₁ (qalign₁.map Prod.snd)) (observe vmin₂ (qalign₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := vmin₁) (s₂ := vmin₂) E Ialign₁ Ialign₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · simp [observe, accessList, Acc2.testBI, accessOf_jcc]
  apply paired_prefix Qalign₁ Qalign₂ Oalign
  have compalign : (u32At m₂ s₂.pos % 4 ≠ 0) ↔ (u32At m₁ s₁.pos % 4 ≠ 0) := by rw [offset]
  by_cases badalign : u32At m₁ s₁.pos % 4 ≠ 0
  · have table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .error Ssz.Status.OFFSET_UNALIGNED := by
      unfold varTable
      rw [if_neg nvec, if_neg (by omega), if_neg (by omega), if_neg badmin, if_pos badalign]
    exact paired_refusal_any h₁ h₂ E A Calign₁.span.state.core Calign₂.span.state.core
      Calign₁.span.state.cursor Calign₂.span.state.cursor
      (by simpa only [if_neg badalign] using Calign₁.span.state.pc)
      (by simpa only [if_neg (compalign.mpr badalign)] using Calign₂.span.state.pc)
      (ev_walk_tab walk₁ size nzScope table) (by decide) i2112_l i2117_l (by decide) (by rw [offset_eq]; rfl)
  have goodalign₂ : ¬(u32At m₂ s₂.pos % 4 ≠ 0) := fun q => badalign (compalign.mp q)
  have N₁ : VariableListOffset e₁ m₁ a valign₁ r b s₁ 1746 := by simpa only [if_pos (Decidable.not_not.mp badalign)] using Calign₁
  have N₂ : VariableListOffset e₂ m₂ a valign₂ r b s₂ 1746 := by simpa only [if_pos (Decidable.not_not.mp goodalign₂)] using Calign₂
  obtain ⟨qscope₁, vscope₁, Qscope₁, Cscope₁, Iscope₁⟩ := list_offset_scope h₁ N₁
  obtain ⟨qscope₂, vscope₂, Qscope₂, Cscope₂, Iscope₂⟩ := list_offset_scope h₂ N₂
  have Oscope : SameObs e₁ e₂ (observe valign₁ (qscope₁.map Prod.snd)) (observe valign₂ (qscope₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := valign₁) (s₂ := valign₂) E Iscope₁ Iscope₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
  apply paired_prefix Qscope₁ Qscope₂ Oscope
  have compscope : (scope m₂ a < u32At m₂ s₂.pos) ↔ (scope m₁ a < u32At m₁ s₁.pos) := by rw [A.scope, offset]
  by_cases badscope : scope m₁ a < u32At m₁ s₁.pos
  · have table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .error Ssz.Status.OFFSET_PAST_SCOPE := by
      unfold varTable
      rw [if_neg nvec, if_neg (by omega), if_neg (by omega), if_neg badmin, if_neg badalign, if_pos badscope]
    exact paired_refusal_any h₁ h₂ E A Cscope₁.span.state.core Cscope₂.span.state.core
      Cscope₁.span.state.cursor Cscope₂.span.state.cursor
      (by simpa only [if_pos badscope] using Cscope₁.span.state.pc)
      (by simpa only [if_pos (compscope.mpr badscope)] using Cscope₂.span.state.pc)
      (ev_walk_tab walk₁ size nzScope table) (by decide) i2119_l i2124_l (by decide) (by rw [offset_eq]; rfl)
  have goodscope₂ : ¬(scope m₂ a < u32At m₂ s₂.pos) := fun q => badscope (compscope.mp q)
  have N₁ : VariableListOffset e₁ m₁ a vscope₁ r b s₁ 1755 := by simpa only [if_neg badscope] using Cscope₁
  have N₂ : VariableListOffset e₂ m₂ a vscope₂ r b s₂ 1755 := by simpa only [if_neg goodscope₂] using Cscope₂
  obtain ⟨qlimit₁, vlimit₁, Qlimit₁, Climit₁, Ilimit₁, Dlimit₁⟩ := list_count_run h₁ N₁
  obtain ⟨qlimit₂, vlimit₂, Qlimit₂, Climit₂, Ilimit₂, Dlimit₂⟩ := list_count_run h₂ N₂
  have Olimit : SameObs e₁ e₂ (observe vscope₁ (qlimit₁.map Prod.snd)) (observe vscope₂ (qlimit₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := vscope₁) (s₂ := vscope₂) E Ilimit₁ Ilimit₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> rfl
    · rw [Ilimit₁] at Dlimit₁
      rw [Ilimit₂] at Dlimit₂
      rw [Dlimit₁, Dlimit₂]
  apply paired_prefix Qlimit₁ Qlimit₂ Olimit
  have complimit : ((nd m₂ a).length < u32At m₂ s₂.pos / 4) ↔ ((nd m₁ a).length < u32At m₁ s₁.pos / 4) := by rw [node, offset]
  by_cases badlimit : (nd m₁ a).length < u32At m₁ s₁.pos / 4
  · have table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .error Ssz.Status.LIMIT := by
      unfold varTable
      rw [if_neg nvec, if_neg (by omega), if_neg (by omega), if_neg badmin, if_neg badalign, if_neg badscope, if_pos badlimit]
    exact paired_refusal_any h₁ h₂ E A Climit₁.start.span.state.core Climit₂.start.span.state.core
      Climit₁.start.span.state.cursor Climit₂.start.span.state.cursor
      (by simpa only [if_pos badlimit] using Climit₁.start.span.state.pc)
      (by simpa only [if_pos (complimit.mpr badlimit)] using Climit₂.start.span.state.pc)
      (ev_walk_tab walk₁ size nzScope table) (by decide) i2056_l i2061_l (by decide) (by rw [offset_eq]; rfl)
  have goodlimit₂ : ¬((nd m₂ a).length < u32At m₂ s₂.pos / 4) := fun q => badlimit (complimit.mp q)
  have N₁ : VariableListCount e₁ m₁ a vlimit₁ r b s₁ 1773 := by simpa only [if_neg badlimit] using Climit₁
  have N₂ : VariableListCount e₂ m₂ a vlimit₂ r b s₂ 1773 := by simpa only [if_neg goodlimit₂] using Climit₂
  obtain ⟨qspan₁, vspan₁, Qspan₁, Cspan₁, Ispan₁, Dspan₁⟩ := list_table_span_run h₁ N₁ valid₁
  obtain ⟨qspan₂, vspan₂, Qspan₂, Cspan₂, Ispan₂, Dspan₂⟩ := list_table_span_run h₂ N₂ valid₂
  have Ospan : SameObs e₁ e₂ (observe vlimit₁ (qspan₁.map Prod.snd)) (observe vlimit₂ (qspan₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := vlimit₁) (s₂ := vlimit₂) E Ispan₁ Ispan₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> rfl
    · rw [Ispan₁] at Dspan₁
      rw [Ispan₂] at Dspan₂
      have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
      rw [Dspan₁, Dspan₂, sp]
  apply paired_prefix Qspan₁ Qspan₂ Ospan
  have compspan : (endAddr m₂ a < s₂.pos + u32At m₂ s₂.pos) ↔ (endAddr m₁ a < s₁.pos + u32At m₁ s₁.pos) := by rw [A.endAddr, offset, posEq]
  by_cases badspan : endAddr m₁ a < s₁.pos + u32At m₁ s₁.pos
  · have table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .error Ssz.Status.TRUNCATED := by
      unfold varTable
      rw [if_neg nvec, if_neg (by omega), if_neg (by omega), if_neg badmin, if_neg badalign, if_neg badscope, if_neg badlimit, if_pos badspan]
    exact paired_refusal_any h₁ h₂ E A Cspan₁.state.core Cspan₂.state.core
      Cspan₁.state.cursor Cspan₂.state.cursor
      (by simpa only [if_pos badspan] using Cspan₁.state.pc)
      (by simpa only [if_pos (compspan.mpr badspan)] using Cspan₂.state.pc)
      (ev_walk_tab walk₁ size nzScope table) (by decide) i2035_l i2040_l (by decide) (by rw [offset_eq]; rfl)
  have goodspan₂ : ¬(endAddr m₂ a < s₂.pos + u32At m₂ s₂.pos) := fun q => badspan (compspan.mp q)
  have N₁ : VariableTableReady e₁ m₁ a vspan₁ r b s₁ (u32At m₁ s₁.pos / 4) 1791 := by simpa only [if_neg badspan] using Cspan₁
  have N₂ : VariableTableReady e₂ m₂ a vspan₂ r b s₂ (u32At m₂ s₂.pos / 4) 1791 := by simpa only [if_neg goodspan₂] using Cspan₂
  have table : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) s₁.pos = .ok (u32At m₁ s₁.pos / 4) := by
    unfold varTable
    rw [if_neg nvec, if_neg (by omega), if_neg (by omega), if_neg badmin, if_neg badalign, if_neg badscope, if_neg badlimit, if_neg badspan]
  have fit : u32At m₁ s₁.pos / 4 < 2 ^ 62 := by have := ev_u32_lt m₁ s₁.pos; omega
  exact variable_table_via_children_general h₁ h₂ E A posEq next at₁ at₂ walk₁ walk₂ size nzScope fit table
    N₁ (congrArg (fun n => n / 4) offset ▸ N₂) (tail (Or.inr kind))

theorem variable_list_table (m₁ : Bytes) (a : Args) (tail : ((nd m₁ a).kind = kindVector ∨ (nd m₁ a).kind = kindList) → VariableChildrenAt m₁ a) : VariableListTableAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A w₁ w₂ posEq next size kind min at₁ at₂ walk₁ walk₂ L₁ L₂
  have core : ((nd m₁ a).kind = kindVector ∨ (nd m₁ a).kind = kindList) → VariableChildrenCoreAt m₁ a := by
    intro kind' x₁ x₂ m' v₁ v₂ r' b' n k q₁ q₂ H₁ H₂ E' A' p nx hs hn t₁ t₂ wk₁ wk₂ f tb₁ tb₂ chk₁ chk₂ B₁ B₂
    exact tail kind' H₁ H₂ E' A' w₁ (A'.write.trans w₁) p nx hs hn t₁ t₂ wk₁ wk₂ f tb₁ tb₂ chk₁ chk₂ B₁ B₂
  exact variable_list_table_general m₁ a core h₁ h₂ E A posEq next size kind min at₁ at₂ walk₁ walk₂ L₁ L₂

end Ssz.X86_64.ssz_decode_value.DecodePub
