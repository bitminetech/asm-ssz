import SszProofs.X86_64.ssz_decode_value.DecodePubSequenceHead

/-! The empty sequence uses the same cursor read and skips its part-reference store. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (zeroD_step)

private theorem empty_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {s : DState} (C : Core e m a u) (cur : CurAt e m a u s)
    (pc : u.rip = pcOf dv e.link 1587) (mode : ctxWrite m a.ctx = 0) :
    ∃ t v, DPiece e m a u v t 5 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 1994 ∧ CurAt e m a v s ∧
      t.map Prod.snd = [i1587, i1591, i1594, i1599, i1614] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, nv a.cursor + 8#64, 8⟩, ⟨false, nv a.ctx + 0x10#64, 8⟩] := by
  have word : u.mem.readSize .q (nv (a.cursor + 8)) = nv s.next := by
    rw [show nv (a.cursor + 8) = nv a.cursor + 8#64 by rw [← BitVec.ofNat_add]]
    simpa only [C.fr.r13] using h.cur8_word C cur
  obtain ⟨t₁, v₁, P₁, C₁, M₁, pc₁, _⟩ := h.pa_load (X := a.cursor) (k := 8) (V := s.next)
    C i1587_l pc (by decide) C.fr.r13 (fun k hk => allowed_rd (Or.inl (h.cursor_readable _ (h.cur_within 8 k (Or.inr rfl) hk)))) word
  have I₁ := mapped_one P₁ C pc i1587_l
  have A₁ : accessList (observe u (t₁.map Prod.snd)) = [⟨false, nv a.cursor + 8#64, 8⟩] := by
    simp [I₁, observe, accessList, accessOf_load, C.fr.r13]
  have step₂ := zeroD_step v₁ C₁.fr.live .r9 3
  have access₂ : accessOf i1591 v₁ = [] := by
    simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  obtain ⟨t₂, v₂, P₂, C₂, M₂, pc₂, _, _⟩ := h.pa_regstep C₁ i1591_l pc₁ rfl rfl
    access₂ (len := 3) (dst := .r9) (by decide)
    (by rw [step₂]) (by rw [step₂]; show v₁.rip + _ = _; rw [pc₁, pcOf_next])
    (by rw [step₂]) (by rw [step₂]; exact C₁.fr.live)
  have I₂ := mapped_one P₂ C₁ pc₁ i1591_l
  have A₂ : accessList (observe v₁ (t₂.map Prod.snd)) = [] := by simp [I₂, observe, accessList, access₂]
  obtain ⟨t₃, v₃, P₃, C₃, pc₃, M₃, _, I₃, A₃⟩ := mode_jump h C₂ (CurAt.same cur (M₂.trans M₁)) pc₂ mode
    (d := 13) i1594_l i1599_l (T := 1614) (by decide) (by rw [offset_eq]; rfl)
  have P₄ := jmp_piece (m := m) (a := a) 1614 0x177#64 5 i1614_l 1994 (by decide)
    (by rw [offset_eq]; rfl) v₃ pc₃ C₃.fr.live C₃.fr.text (by rw [C₃.fr.rsp]; exact h.dsp) h.adm.valid
  have last : Core e m a {v₃ with rip := pcOf dv e.link 1994} :=
    Core.same C₃ rfl C₃.fr.live C₃.fr.df rfl rfl rfl rfl
  have A₄ : accessList (observe v₃ [i1614]) = [] := by simp [observe, accessList, accessOf_jmp]
  have first := P₁.append P₂
  have front := first.append P₃
  have observed := piece_access_append first P₃ (piece_access_append P₁ P₂ A₁ A₂) A₃
  refine ⟨_, _, front.append P₄, last, rfl, CurAt.same cur (M₃.trans (M₂.trans M₁)), ?_, ?_⟩
  · change (((t₁ ++ t₂) ++ t₃) ++ [(v₃.rip, i1614)]).map Prod.snd = _
    simp only [List.map_append, I₁, I₂, I₃, List.cons_append, List.nil_append, List.map_cons, List.map_nil, Prod.snd]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using piece_access_append front P₄ observed A₄

theorem sequence_empty_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (C₁ : Core e₁ m₁ a u₁) (C₂ : Core e₂ m₂ a u₂) (cur₁ : CurAt e₁ m₁ a u₁ s₁) (cur₂ : CurAt e₂ m₂ a u₂ s₂)
    (pc₁ : u₁.rip = pcOf dv e₁.link 1587) (pc₂ : u₂.rip = pcOf dv e₂.link 1587)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, P₁, K₁, ip₁, U₁, I₁, A₁⟩ := empty_run h₁ C₁ cur₁ pc₁ mode₁
  obtain ⟨t₂, v₂, P₂, K₂, ip₂, U₂, I₂, A₂⟩ := empty_run h₂ C₂ cur₂ pc₂ mode₂
  refine ⟨_, _, _, _, _, P₁, P₂, BodyEnd.success K₁ K₂ ip₁ ip₂ U₁ U₂,
    ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [I₁] at A₁
    rw [I₂] at A₂
    rw [A₁, A₂]

end Ssz.X86_64.ssz_decode_value.DecodePub
