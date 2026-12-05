import SszProofs.X86_64.ssz_decode_value.PathF9
import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsHead

/-! The post-call branch either propagates the refusal or advances to the next fixed field. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF (FSt upd)

theorem fixed_field_error_suffix {e : Env} {m : Bytes} {a : Args} {u : Cpu}
    (h : Setup e m a) (C : Core e m a u) (pc : u.rip = pcOf dv e.link 1019) (nz : u.regs.get .rax ≠ 0) :
    ∃ tr v, DPiece e m a u v tr 2 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 2131 ∧
      v.regs = u.regs ∧ v.mem = u.mem ∧ tr.map Prod.snd = [i1019, i1022] := by
  obtain ⟨t, w, P, C', ip, R, M, flag⟩ := h.pf_testC C i1019_l pc
  have taken : Cc.ne.eval w.flags = true := by
    rw [flag, Bool.not_eq_true']
    exact decide_eq_false nz
  obtain ⟨q, v, Q, C'', M', R', ip'⟩ :=
    h.pa_jcc_taken C' i1022_l ip 2131 (by decide) (by rw [offset_eq]; rfl) taken
  have I := PF.mapped_piece P C pc i1019_l
  have J := PF.mapped_piece Q C' ip i1022_l
  exact ⟨_, _, P.append Q, C'', ip', R'.trans R, M'.trans M, by simp [List.map_append, I, J]⟩

set_option maxHeartbeats 2500000 in
theorem fixed_field_next_suffix {e : Env} {m : Bytes} {a : Args} {u : Cpu}
    {V : Nat → Val} {s : DState}
    (h : Setup e m a) (F : FSt e m a u V s) (pc : u.rip = pcOf dv e.link 1019) (zero : u.regs.get .rax = 0) :
    ∃ t v, DPiece e m a u v t 4 ∧ FSt e m a v (upd V 0x48 (V 0x48 + 0x20#64)) s ∧
      v.rip = pcOf dv e.link 895 ∧ v.regs = u.regs ∧ t.map Prod.snd = [i1019, i1022, i1028, i1034] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, SP e + 0x48#64, 8⟩, ⟨true, SP e + 0x48#64, 8⟩] := by
  obtain ⟨t₁, w₁, P₁, F₁, ip₁, R₁, f₁, _⟩ := h.pf_op F (j := 1019) i1019_l pc rfl rfl
    (PF.safe_nil (accessOf_binRegReg u 3 .test .q .rax .rax))
    (ssz_get_generalized_index.testRR_step u F.core.fr.live .rax 3) (fun _ _ => rfl)
  have z : Cc.ne.eval w₁.flags = false := by rw [f₁, ssz_get_generalized_index.ne_logic, zero]; rfl
  obtain ⟨t₂, w₂, P₂, F₂, ip₂, R₂, _, _⟩ := h.pf_jf F₁ (j := 1022) i1022_l ip₁ z
  obtain ⟨t₃, w₃, P₃, F₃, ip₃, R₃, _, _⟩ := h.pf_addL h.regionOffStack F₂ (j := 1028)
    (len := 6) (d := 0x48) (by decide) (w := 0x20#64) i1028_l ip₂
  obtain ⟨t₄, w₄, P₄, F₄, ip₄, R₄, _, _⟩ := h.pf_jm F₃ (j := 1034) (T := 895) i1034_l
    (by decide) (by rw [offset_eq]; rfl) ip₃
  have I₁ := PF.mapped_piece P₁ F.core pc i1019_l
  have I₂ := PF.mapped_piece P₂ F₁.core ip₁ i1022_l
  have I₃ := PF.mapped_piece P₃ F₂.core ip₂ i1028_l
  have I₄ := PF.mapped_piece P₄ F₃.core ip₃ i1034_l
  have A₁ : accessList (observe u (t₁.map Prod.snd)) = [] := by simp [I₁, observe, accessList, accessOf_binRegReg]
  have A₂ : accessList (observe w₁ (t₂.map Prod.snd)) = [] := by simp [I₂, observe, accessList, accessOf_jcc]
  have A₃ : accessList (observe w₂ (t₃.map Prod.snd)) =
      [⟨false, SP e + 0x48#64, 8⟩, ⟨true, SP e + 0x48#64, 8⟩] := by
    simp [I₃, observe, accessList, PF.accessOf_addMI, F₂.core.fr.rsp]
  have A₄ : accessList (observe w₃ (t₄.map Prod.snd)) = [] := by simp [I₄, observe, accessList, accessOf_jmp]
  have Q := P₁.append P₂
  have Q' := Q.append P₃
  refine ⟨_, _, Q'.append P₄, F₄, ip₄, by rw [R₄, R₃, R₂, R₁], ?_, ?_⟩
  · simp only [List.map_append, I₁, I₂, I₃, I₄, List.cons_append, List.nil_append]
  · exact piece_access_append Q' P₄ (piece_access_append Q P₃ (piece_access_append P₁ P₂ A₁ A₂) A₃) A₄

end Ssz.X86_64.ssz_decode_value.DecodePub
