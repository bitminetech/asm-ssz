import SszProofs.X86_64.ssz_decode_value.PathE7
import SszProofs.X86_64.ssz_decode_value.DecodePubPartRefWrite
import SszProofs.X86_64.ssz_decode_value.DecodePubSequenceHead

/-! The empty sequence in write mode stores its part reference before returning. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

set_option maxRecDepth 100000

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (zeroD_step)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

private theorem emptyWriteRun {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {s : DState} {r b : Nat} (C : Core e m a u) (cur : CurAt e m a u s)
    (pc : u.rip = pcOf dv e.link 1587) (wr : writes m a = true)
    (r14 : u.regs.get .r14 = nv r) (r15 : u.regs.get .r15 = nv b)
    (P : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b s)
    (walkAt : peWalk m a r b s)
    (elems : decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) s =
      .ok (s.store (partRefWrite r s.next b 0))) :
    ∃ t v, DPiece e m a u v t 9 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 1994 ∧
      CurAt e m a v (s.store (partRefWrite r s.next b 0)) ∧
      t.map Prod.snd = [i1587, i1591] ++ partRefWriterCode .r8 .r9 ++ [i1614] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, nv a.cursor + 8#64, 8⟩] ++ partRefWriterAccess a r := by
  have word : u.mem.readSize .q (nv (a.cursor + 8)) = nv s.next := by
    rw [show nv (a.cursor + 8) = nv a.cursor + 8#64 by rw [← BitVec.ofNat_add]]
    simpa only [C.fr.r13] using h.cur8_word C cur
  obtain ⟨t₁, v₁, P₁, C₁, M₁, pc₁, G₁⟩ := h.pa_load (X := a.cursor) (k := 8) (V := s.next)
    C i1587_l pc (by decide) C.fr.r13 (fun k hk => allowed_rd (Or.inl (h.cursor_readable _ (h.cur_within 8 k (Or.inr rfl) hk)))) word
  have I₁ := mapped_one P₁ C pc i1587_l
  have A₁ : accessList (observe u (t₁.map Prod.snd)) = [⟨false, nv a.cursor + 8#64, 8⟩] := by
    simp [I₁, observe, accessList, accessOf_load, C.fr.r13]
  have step₂ := zeroD_step v₁ C₁.fr.live .r9 3
  have access₂ : accessOf i1591 v₁ = [] := by
    simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  obtain ⟨t₂, v₂, P₂, C₂, M₂, pc₂, G₂, _⟩ := h.pa_regstep C₁ i1591_l pc₁ rfl rfl
    access₂ (len := 3) (dst := .r9) (by decide)
    (by rw [step₂]) (by rw [step₂]; show v₁.rip + _ = _; rw [pc₁, pcOf_next])
    (by rw [step₂]) (by rw [step₂]; exact C₁.fr.live)
  have I₂ := mapped_one P₂ C₁ pc₁ i1591_l
  have A₂ : accessList (observe v₁ (t₂.map Prod.snd)) = [] := by simp [I₂, observe, accessList, access₂]
  have step : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (s.store (partRefWrite r s.next b 0))) := by rw [walkAt, elems]
  obtain ⟨fin, hfin, rest⟩ := h.fin_of_step step
  have stored := walk_mem step hfin _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have R8 : v₂.regs.get .r8 = nv s.next := by rw [G₂, Regs.get_set_ne _ _ _ _ (by decide), G₁, Regs.get_set_same]
  have R9 : v₂.regs.get .r9 = nv 0 := by rw [G₂, Regs.get_set_same]; rfl
  have keep (g : GPR) (a₈ : g ≠ .r8) (a₉ : g ≠ .r9) : v₂.regs.get g = u.regs.get g := by
    rw [G₂, Regs.get_set_ne _ _ _ _ a₉.symm, G₁, Regs.get_set_ne _ _ _ _ a₈.symm]
  obtain ⟨t₃, v₃, P₃, C₃, pc₃, U₃, _, _, I₃, A₃⟩ :=
    partRefWriterObserved h C₂ (CurAt.same cur (M₂.trans M₁)) pc₂ wr (by decide)
      ((keep _ (by decide) (by decide)).trans r14) ((keep _ (by decide) (by decide)).trans r15)
      R8 R9 (part_b_le h.entry P) (part_next_lt h.entry P) (by decide) hfin stored rest
      i1594_l i1599_l i1601_l i1604_l i1607_l i1610_l
  have P₄ := jmp_piece (m := m) (a := a) 1614 0x177#64 5 i1614_l 1994 (by decide)
    (by rw [offset_eq]; rfl) v₃ pc₃ C₃.fr.live C₃.fr.text (by rw [C₃.fr.rsp]; exact h.dsp) h.adm.valid
  have last : Core e m a {v₃ with rip := pcOf dv e.link 1994} := Core.same C₃ rfl C₃.fr.live C₃.fr.df rfl rfl rfl rfl
  have A₄ : accessList (observe v₃ [i1614]) = [] := by simp [observe, accessList, accessOf_jmp]
  have first := P₁.append P₂
  have front := first.append P₃
  have observed := piece_access_append first P₃ (piece_access_append P₁ P₂ A₁ A₂) A₃
  refine ⟨_, _, front.append P₄, last, rfl, CurAt.same U₃ rfl, ?_, ?_⟩
  · change (((t₁ ++ t₂) ++ t₃) ++ [(v₃.rip, i1614)]).map Prod.snd = _
    simp only [List.map_append, I₁, I₂, I₃, List.cons_append, List.nil_append, List.map_cons, List.map_nil, Prod.snd,
      List.append_assoc]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using piece_access_append front P₄ observed A₄

theorem sequenceEmptyWriteSame {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {s₁ s₂ : DState} {r b : Nat}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (C₁ : Core e₁ m₁ a u₁) (C₂ : Core e₂ m₂ a u₂) (cur₁ : CurAt e₁ m₁ a u₁ s₁) (cur₂ : CurAt e₂ m₂ a u₂ s₂)
    (pc₁ : u₁.rip = pcOf dv e₁.link 1587) (pc₂ : u₂.rip = pcOf dv e₂.link 1587)
    (wr₁ : writes m₁ a = true) (wr₂ : writes m₂ a = true)
    (dst₁ : u₁.regs.get .r14 = nv r) (dst₂ : u₂.regs.get .r14 = nv r)
    (base₁ : u₁.regs.get .r15 = nv b) (base₂ : u₂.regs.get .r15 = nv b)
    (P₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (P₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (W₁ : peWalk m₁ a r b s₁) (W₂ : peWalk m₂ a r b s₂)
    (E₁ : decElems (D m₁ a) m₁ (kid m₁ a) (nd m₁ a) r b (scope m₁ a) (endAddr m₁ a) s₁ =
      .ok (s₁.store (partRefWrite r s₁.next b 0)))
    (E₂ : decElems (D m₂ a) m₂ (kid m₂ a) (nd m₂ a) r b (scope m₂ a) (endAddr m₂ a) s₂ =
      .ok (s₂.store (partRefWrite r s₂.next b 0))) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  obtain ⟨t₁, v₁, p₁, K₁, ip₁, U₁, I₁, A₁⟩ := emptyWriteRun h₁ C₁ cur₁ pc₁ wr₁ dst₁ base₁ P₁ W₁ E₁
  obtain ⟨t₂, v₂, p₂, K₂, ip₂, U₂, I₂, A₂⟩ := emptyWriteRun h₂ C₂ cur₂ pc₂ wr₂ dst₂ base₂ P₂ W₂ E₂
  refine ⟨_, _, _, _, _, p₁, p₂, BodyEnd.success K₁ K₂ ip₁ ip₂ U₁ U₂,
    ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_⟩
  · intro i hi
    simp only [partRefWriterCode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [I₁] at A₁
    rw [I₂] at A₂
    rw [A₁, A₂]

end Ssz.X86_64.ssz_decode_value.DecodePub
