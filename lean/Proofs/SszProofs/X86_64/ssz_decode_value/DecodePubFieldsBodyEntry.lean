import SszProofs.X86_64.ssz_decode_value.PathF15
import SszProofs.X86_64.ssz_decode_value.DecodePubBase
import SszProofs.X86_64.ssz_subtree_root.PubTwo



/-! The first variable body starts at the saved field record. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

set_option maxHeartbeats 3500000 in
theorem fields_body_init {e : Env} {m : Bytes} {a : Args} {u : Cpu} {V : Nat → Val} {v i0 : Nat}
    {stf st1 : DState} {f0 : TypeField} {rest : List TypeField} (h : Setup e m a)
    (P : P49 e m a u V v stf st1 f0 rest i0) :
    ∃ t z W, DPiece e m a u z t 2 ∧ P491 e m a z W v stf st1 f0 rest i0 0 st1 ∧ t.map Prod.snd = [i1190, i1195] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, SP e + 0x60#64, 8⟩, ⟨true, SP e + 0x48#64, 8⟩] := by
  obtain ⟨tr1, s1, p1, F1, rp1, x1, o1, fl1, mm1⟩ := h.pf_ldL P.fs (j := 1190) (len := 5) (d := 0x60) (by decide)
    (dst := .rax) (by decide) i1190_l P.rip
  rw [P.l60] at x1
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_stR h.regionOffStack F1 (j := 1195) (len := 5) (d := 0x48) (by decide)
    i1195_l rp1
  have rr : ∀ g, g ≠ .rax → s2.regs.get g = u.regs.get g := fun g hg => by rw [rg2, o1 g hg]
  have I1 := PF.mapped_piece p1 P.fs.core P.rip i1190_l
  have I2 := PF.mapped_piece p2 F1.core rp1 i1195_l
  have A1 : accessList (observe u (tr1.map Prod.snd)) = [⟨false, SP e + 0x60#64, 8⟩] := by
    simp [I1, observe, accessList, accessOf_load, P.fs.core.fr.rsp]
  have A2 : accessList (observe s1 (tr2.map Prod.snd)) = [⟨true, SP e + 0x48#64, 8⟩] := by
    simp [I2, observe, accessList, accessOf_store, F1.core.fr.rsp]
  refine ⟨_, s2, _, p1.append p2, ⟨F2, rp2, P.hF, P.pass, P.hfl, P.hfirst, P.hchk, ?_, ?_, P.hoff,
    ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact P.hP0
  · simp [decBodies, pure, Except.pure]
  · rw [rr .r14 (by decide)]; exact P.r14
  · rw [rr .rbp (by decide)]; exact P.rbp
  · simpa only [upd_same] using x1
  · simp [upd, P.l58]
  · simp [upd, P.l68]
  · simp only [List.map_append, I1, I2, List.cons_append, List.nil_append]
  · simpa only [List.cons_append, List.nil_append] using piece_access_append p1 p2 A1 A2

theorem fields_body_init_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    {V₁ V₂ : Nat → Val} {v i : Nat} {p₁ p₂ s₁ s₂ : DState} {f0 : TypeField} {rest : List TypeField}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (L₁ : P49 e₁ m₁ a u₁ V₁ v p₁ s₁ f0 rest i) (L₂ : P49 e₂ m₂ a u₂ V₂ v p₂ s₂ f0 rest i) :
    ∃ t₁ z₁ W₁ t₂ z₂ W₂, DPiece e₁ m₁ a u₁ z₁ t₁ 2 ∧ DPiece e₂ m₂ a u₂ z₂ t₂ 2 ∧
      P491 e₁ m₁ a z₁ W₁ v p₁ s₁ f0 rest i 0 s₁ ∧ P491 e₂ m₂ a z₂ W₂ v p₂ s₂ f0 rest i 0 s₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, z₁, W₁, P₁, C₁, I₁, A₁⟩ := fields_body_init h₁ L₁
  obtain ⟨t₂, z₂, W₂, P₂, C₂, I₂, A₂⟩ := fields_body_init h₂ L₂
  refine ⟨_, _, _, _, _, _, P₁, P₂, C₁, C₂, ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · rw [I₁] at A₁
    rw [I₂] at A₂
    have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
    rw [A₁, A₂, sp]

end Ssz.X86_64.ssz_decode_value.DecodePub
