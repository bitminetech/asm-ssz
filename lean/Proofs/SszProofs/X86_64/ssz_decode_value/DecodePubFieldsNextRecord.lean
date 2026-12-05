import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsGate

/-! The NEXT_END scan tests the public variable flag of each candidate record. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

def neRecordCode : List Instr :=
  [⟨.bin .test .q (.mem {base := some .r8, disp := 0x18#64}) (.imm 0x1#64), 8⟩,
    ⟨.jcc .e 0xffffffffffffffeb#64, 2⟩]

set_option maxHeartbeats 3500000 in
theorem next_record_run {e : Env} {m : Bytes} {a : Args} {u : Cpu} {V : Nat → Val} {s : DState}
    {N j : Nat} (h : Setup e m a) (ne : NE N) (kind : (nd m a).kind = kindContainer)
    (F : FSt e m a u V s) (pc : u.rip = pcOf dv e.link (N + 16))
    (r8 : u.regs.get .r8 = nv (fa m a j)) (lt : j < (fsl m a).length) :
    ∃ t v, DPiece e m a u v t 2 ∧ FSt e m a v V s ∧
      v.rip = pcOf dv e.link (if fieldVariable (fsl m a)[j] then N + 26 else N + 5) ∧
      v.regs = u.regs ∧ t.map Prod.snd = neRecordCode ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, nv (fa m a j) + 0x18#64, 8⟩] := by
  have jl : j < (nd m a).length := by rwa [← PF.fsl_len]
  have word := h.pf_recWord F.cur kind jl 24 (by omega)
  obtain ⟨t, w, P, G, ip, R, flags, M⟩ := h.pf_op F (j := N + 16) ne.i16 pc rfl rfl
    (h.pf_safe_of (accessOf_testMI u 8 .r8 0x18#64 1#64)
      (fun k hk => Or.inr (by rw [r8, PF.nv_addl]; exact word.2 k hk)))
    (testMI_step u F.core.fr.live .r8 0x18#64 1#64 8) (fun _ _ => rfl)
  have fe := PF.fsl_get lt
  let f := (fsl m a).get ⟨j, lt⟩
  have field : f = fieldAt m (fa m a j) := fe
  have fieldFlags : f.flags = u64At m (fa m a j + 24) := by rw [field]; rfl
  have test : Cc.e.eval w.flags = decide (f.flags % 2 = 0) := by
    rw [flags, ssz_value_level.e_logic, r8, PF.nv_addl, word.1, fieldFlags]
    exact decide_eq_decide.mpr (PF.and1 _)
  have I := PF.mapped_piece P F.core pc ne.i16
  have A : accessList (observe u (t.map Prod.snd)) = [⟨false, nv (fa m a j) + 0x18#64, 8⟩] := by
    simp [I, observe, accessList, accessOf_testMI, r8]
  by_cases var : fieldVariable f = true
  · have bit := (PF.fvar_iff _).mp var
    have hold : Cc.e.eval w.flags = false := by rw [test, decide_eq_false_iff_not]; omega
    obtain ⟨q, v, Q, C, ip', regs, _, _⟩ := h.pf_jf G (j := N + 24) ne.i24 ip hold
    have J := PF.mapped_piece Q G.core ip ne.i24
    have B : accessList (observe w (q.map Prod.snd)) = [] := by simp [J, observe, accessList, accessOf_jcc]
    have variableField := var
    simp only [f, List.get_eq_getElem] at variableField
    refine ⟨_, _, P.append Q, C, by rw [if_pos variableField]; exact ip', regs.trans R, ?_, ?_⟩
    · simp only [neRecordCode, List.map_append, I, J, List.cons_append, List.nil_append]
    · simpa only [List.append_nil] using piece_access_append P Q A B
  · have bit : f.flags % 2 = 0 := by
      have : f.flags % 2 ≠ 1 := fun z => var ((PF.fvar_iff _).mpr z)
      omega
    have hold : Cc.e.eval w.flags = true := by rw [test, bit]; rfl
    obtain ⟨q, v, Q, C, ip', regs, _, _⟩ := h.pf_jt G (j := N + 24) (T := N + 5)
      ne.i24 (by have := ne.lt; omega) ne.t24 ip hold
    have J := PF.mapped_piece Q G.core ip ne.i24
    have B : accessList (observe w (q.map Prod.snd)) = [] := by simp [J, observe, accessList, accessOf_jcc]
    have variableField := Bool.eq_false_iff.mpr var
    simp only [f, List.get_eq_getElem] at variableField
    refine ⟨_, _, P.append Q, C, by rw [if_neg (Bool.eq_false_iff.mp variableField)]; exact ip', regs.trans R, ?_, ?_⟩
    · simp only [neRecordCode, List.map_append, I, J, List.cons_append, List.nil_append]
    · simpa only [List.append_nil] using piece_access_append P Q A B

end Ssz.X86_64.ssz_decode_value.DecodePub
