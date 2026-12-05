import SszProofs.X86_64.ssz_decode_value.DecodePubByteListStore
import SszProofs.X86_64.ssz_decode_value.PathB5

/-! The paired byte-list measure path, including the data span refusal and both cursor updates. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

set_option maxHeartbeats 2500000 in
theorem round_cursor {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu} {s : DState}
    (C : Core e m a u) (cur : CurAt e m a u s) (pc : u.rip = pcOf dv e.link 579) :
    ∃ t v s', DPiece e m a u v t 5 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 1994 ∧ CurAt e m a v s' ∧
      t.map Prod.snd = [i579, i583, i587, i590, i594] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨true, nv a.cursor + 8#64, 8⟩] := by
  have step₁ := lea_step u C.fr.live .rax .rbp 7#64 4
  obtain ⟨t₁, v₁, p₁, c₁, m₁, pc₁, _, _⟩ := h.pa_regstep C i579_l pc rfl rfl
    (accessOf_lea u 4 .rax _) (len := 4) (dst := .rax) (by decide)
    (by rw [step₁]) (by rw [step₁]; show u.rip + _ = _; rw [pc, pcOf_next])
    (by rw [step₁]) (by rw [step₁]; exact C.fr.live)
  have i₁ := mapped_one p₁ C pc i579_l
  have step₂ := andRI_step' v₁ c₁.fr.live .rax 0xfffffffffffffff8#64 4
  obtain ⟨t₂, v₂, p₂, c₂, m₂, pc₂, _, _⟩ := h.pa_regstep c₁ i583_l pc₁ rfl rfl
    (accessOf_binRegImm v₁ 4 .and .q .rax 0xfffffffffffffff8#64) (len := 4) (dst := .rax) (by decide)
    (by rw [step₂]) (by rw [step₂]; show v₁.rip + _ = _; rw [pc₁, pcOf_next])
    (by rw [step₂]) (by rw [step₂]; exact c₁.fr.live)
  have i₂ := mapped_one p₂ c₁ pc₁ i583_l
  have step₃ := ssz_get_generalized_index.addRR_step v₂ c₂.fr.live .rax .r8 3
  obtain ⟨t₃, v₃, p₃, c₃, m₃, pc₃, _, _⟩ := h.pa_regstep c₂ i587_l pc₂ rfl rfl
    (accessOf_binRegReg v₂ 3 .add .q .rax .r8) (len := 3) (dst := .rax) (by decide)
    (by rw [step₃]) (by rw [step₃]; show v₂.rip + _ = _; rw [pc₂, pcOf_next])
    (by rw [step₃]) (by rw [step₃]; exact c₂.fr.live)
  have i₃ := mapped_one p₃ c₂ pc₂ i587_l
  obtain ⟨t₄, v₄, p₄, c₄, pc₄, _, m₄⟩ := h.pa_store_cur (d := 8) c₃ (Or.inr rfl) i590_l pc₃
  have i₄ := mapped_one p₄ c₃ pc₃ i590_l
  have cu₄ := cursor_next_after h (CurAt.same cur (m₃.trans (m₂.trans m₁))) m₄
  have p₅ := jmp_piece (m := m) (a := a) 594 0x573#64 5 i594_l 1994 (by decide)
    (by rw [offset_eq]; rfl) v₄ pc₄ c₄.fr.live c₄.fr.text
    (by rw [c₄.fr.rsp]; exact h.dsp) h.adm.valid
  have c₅ : Core e m a {v₄ with rip := pcOf dv e.link 1994} :=
    Core.same c₄ rfl c₄.fr.live c₄.fr.df rfl rfl rfl rfl
  have o₁ : accessList (observe u (t₁.map Prod.snd)) = [] := by simp [i₁, observe, accessList, accessOf_lea]
  have o₂ : accessList (observe v₁ (t₂.map Prod.snd)) = [] := by simp [i₂, observe, accessList, accessOf_binRegImm]
  have o₃ : accessList (observe v₂ (t₃.map Prod.snd)) = [] := by simp [i₃, observe, accessList, accessOf_binRegReg]
  have o₄ : accessList (observe v₃ (t₄.map Prod.snd)) = [⟨true, nv a.cursor + 8#64, 8⟩] := by
    simp [i₄, observe, accessList, accessOf_store, c₃.fr.r13]
  have o₅ : accessList (observe v₄ [i594]) = [] := by simp [observe, accessList, accessOf_jmp]
  have p₁₂ := p₁.append p₂
  have o₁₂ := piece_access_append p₁ p₂ o₁ o₂
  have p₁₂₃ := p₁₂.append p₃
  have o₁₂₃ := piece_access_append p₁₂ p₃ o₁₂ o₃
  have p₁₂₃₄ := p₁₂₃.append p₄
  have o₁₂₃₄ := piece_access_append p₁₂₃ p₄ o₁₂₃ o₄
  refine ⟨_, _, _, p₁₂₃₄.append p₅, c₅, rfl, CurAt.same cu₄ rfl, ?_, ?_⟩
  · change ((((t₁ ++ t₂) ++ t₃) ++ t₄) ++ [(v₄.rip, i594)]).map Prod.snd = _
    rw [List.map_append, List.map_append, List.map_append, List.map_append, i₁, i₂, i₃, i₄] <;> rfl
  · simpa only [List.append_nil, List.nil_append] using piece_access_append p₁₂₃₄ p₅ o₁₂₃₄ o₅

private theorem byte_list_success {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (L₁ : PartLabel e₁ m₁ a u₁ r b s₁ 529) (L₂ : PartLabel e₂ m₂ a u₂ r b s₂ 529)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, _, p₁, c₁, pc₁, cu₁, i₁, a₁⟩ := byte_list_store_run h₁ L₁ mode₁
  obtain ⟨t₂, v₂, _, p₂, c₂, pc₂, cu₂, i₂, a₂⟩ := byte_list_store_run h₂ L₂ mode₂
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [i₁] at a₁
      rw [i₂] at a₂
      rw [a₁, a₂]
  obtain ⟨x₁, z₁, _, q₁, h₁', pc₁', cur₁, j₁, d₁⟩ := round_cursor h₁ c₁ cu₁ pc₁
  obtain ⟨x₂, z₂, _, q₂, h₂', pc₂', cur₂, j₂, d₂⟩ := round_cursor h₂ c₂ cu₂ pc₂
  have T : SameObs e₁ e₂ (observe v₁ (x₁.map Prod.snd)) (observe v₂ (x₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E j₁ j₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [j₁] at d₁
      rw [j₂] at d₂
      rw [d₁, d₂]
  exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, BodyEnd.success h₁' h₂' pc₁' pc₂' cur₁ cur₂,
    SameObs.run_app p₁.run p₂.run S T⟩

theorem byte_list_tail (m₁ : Bytes) (a : Args) : ByteListTailAt m₁ a := by
  intro e₁ e₂ m₂ u₁ u₂ r b s₁ s₂ h₁ h₂ E A mode₁ mode₂ pos _ kind len at₁ at₂ L₁ L₂
  obtain ⟨t₁, v₁, t₂, v₂, P₁, P₂, C₁, C₂, M₁, M₂, _, _, S⟩ := byte_span_same h₁ h₂ E A pos at₁ at₂ L₁ L₂
  by_cases trunc : endAddr m₁ a < s₁.pos + scope m₁ a
  · have pc₁ : v₁.rip = pcOf dv e₁.link 2035 := by simpa [trunc] using C₁.pc
    have pc₂ : v₂.rip = pcOf dv e₂.link 2035 := by simpa [trunc] using C₂.pc
    obtain ⟨x₁, z₁, x₂, z₂, q₁, q₂, Fr₁, Fr₂, r₁, r₂, mem₁, mem₂, ax₁, ax₂, T⟩ :=
      refusal_code_same h₁ h₂ E C₁.core.fr C₂.core.fr (c := Ssz.Status.TRUNCATED) i2035_l i2040_l (by decide)
        (by rw [offset_eq]; rfl) pc₁ pc₂
    have K₁ : KeepM e₁ m₁ a z₁.mem := by rw [mem₁, M₁]; exact L₁.cursor.keepM (by simp [writes, mode₁])
    have K₂ : KeepM e₂ m₂ a z₂.mem := by rw [mem₂, M₂]; exact L₂.cursor.keepM (by simp [writes, mode₂])
    have bad₁ : walk m₁ a = .error Ssz.Status.TRUNCATED := by
      rw [walk_step, step_bl at₁ kind, if_neg len, if_pos trunc]
      rfl
    have bad₂ : walk m₂ a = .error Ssz.Status.TRUNCATED := by
      rw [walk_eq] at bad₁ ⊢
      exact ((walk_same A h₁.entry).1 _).mpr bad₁
    exact ⟨_, _, _, _, _, P₁.append q₁, P₂.append q₂, BodyEnd.refusal Fr₁ Fr₂ r₁ r₂ K₁ K₂ (by decide)
      ax₁ ax₂ bad₁ bad₂, SameObs.run_app P₁.run P₂.run S T⟩
  · have D₁ : PartLabel e₁ m₁ a v₁ r b s₁ 529 := by simpa [trunc] using C₁
    have D₂ : PartLabel e₂ m₂ a v₂ r b s₂ 529 := by simpa [trunc] using C₂
    obtain ⟨n, x₁, w₁, x₂, w₂, q₁, q₂, C, T⟩ := byte_list_success h₁ h₂ E D₁ D₂ mode₁ mode₂
    exact ⟨_, _, _, _, _, P₁.append q₁, P₂.append q₂, C, SameObs.run_app P₁.run P₂.run S T⟩

theorem byte_list_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0) (pos : s₂.pos = s₁.pos)
    (next : s₂.next % 2 ^ 64 = s₁.next % 2 ^ 64)
    (kind : (nd m₁ a).kind = kindByteList)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (L₁ : PartLabel e₁ m₁ a u₁ r b s₁ 498) (L₂ : PartLabel e₂ m₂ a u₂ r b s₂ 498) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ :=
  byte_list_of_tail h₁ h₂ E A mode₁ mode₂ pos next kind at₁ at₂ L₁ L₂ (byte_list_tail m₁ a)

end Ssz.X86_64.ssz_decode_value.DecodePub
