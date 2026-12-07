import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsNextFacts
import SszProofs.X86_64.ssz_decode_value.PathF13

/-! After NEXT_END, the span check reads the current record's offset. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

structure FieldSpanRead (e : Env) (m : Bytes) (a : Args) (w z : Cpu) (V : Nat → Val)
    (base : Nat) (p s : DState) (i : Nat) (f : TypeField) : Prop where
  fs : FSt e m a z V s
  pc : z.rip = pcOf dv e.link 1159
  start : z.regs.get .rdx = nv (u32At m (p.pos + f.sszOffset))
  r14 : z.regs.get .r14 = nv base
  rbp : z.regs.get .rbp = nv (scope m a)
  r8 : z.regs.get .r8 = w.regs.get .r8
  r9 : z.regs.get .r9 = w.regs.get .r9

set_option maxHeartbeats 4500000 in
theorem field_span_read_run {e : Env} {m : Bytes} {a : Args} {u w : Cpu} {V : Nat → Val}
    {v i0 i q : Nat} {stf st1 : DState} {f0 f : TypeField} {rest : List TypeField}
    (h : Setup e m a) (hk : (nd m a).kind = kindContainer)
    (P : P47 e m a u V v stf st1 f0 rest i0 i q) (exit : NextEndResult e m a u w V stf st1 i 1097)
    (hf : (fsl m a)[i]'P.hP.1 = f) :
    ∃ t z, DPiece e m a w z t 4 ∧ FieldSpanRead e m a w z V v stf st1 i f ∧
      t.map Prod.snd = [i1143, i1148, i1152, i1157] ∧ accessList (observe w (t.map Prod.snd)) =
        [⟨false, SP e + 0x48#64, 8⟩, ⟨false, nv (fa m a i) + 0x10#64, 8⟩,
          ⟨false, SP e + 0x58#64, 8⟩, ⟨false, nv (stf.pos + f.sszOffset) + 0#64, 4⟩] := by
  have he := h.entry
  have hP := P.hP
  obtain ⟨hi, hvi, hfi⟩ := hP
  have hi2 : i < (nd m a).length := by rw [← PF.fsl_len]; exact hi
  have hq : q < (f0 :: rest).length := posF_lt P.hP
  have hsog := PF.fsl_get (m := m) (a := a) hi
  have hoffi := P.hoff i hi hvi
  rw [hf] at hsog hoffi
  have hso : f.sszOffset = u64At m (fa m a i + 16) := by rw [hsog]; rfl
  obtain ⟨tr2, s2, p2, F2, rp2, x2, o2, fl2, mm2⟩ := h.pf_ldL exit.fs (j := 1143) (len := 5) (d := 0x48) (by decide)
    (dst := .rcx) (by decide) i1143_l exit.pc
  rw [P.l48] at x2
  have w3 := h.pf_recWord F2.cur hk hi2 16 (by omega)
  obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_op F2 (j := 1148) i1148_l rp2 rfl rfl
    (h.pf_safe_of (accessOf_load s2 4 .rdx .rcx 0x10#64)
      (fun k hk => Or.inr (by rw [x2, PF.nv_addl]; exact w3.2 k hk)))
    (movLoad_step s2 F2.core.fr.live .rdx .rcx 0x10#64 4) (rk (R := s2.regs) (by decide))
  have x3 : s3.regs.get .rdx = nv f.sszOffset := by
    rw [rg3, Regs.get_set_same, x2, PF.nv_addl, w3.1, hso]
  have ha4 := h.pf_addr F3.core 0x58
  obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_op F3 (j := 1152) i1152_l rp3 rfl rfl
    (h.pf_safe_of (accessOf_addRMd s3 5 .rdx .rsp 0x58#64)
      (fun k hk => by rw [ha4]; exact h.pf_safeLoc F3.core 0x58 (by omega) false k hk))
    (addRMd_step s3 F3.core.fr.live .rdx .rsp 0x58#64 5) (rk (R := s3.regs) (by decide))
  have x4 : s4.regs.get .rdx = nv (stf.pos + f.sszOffset) := by
    rw [rg4, Regs.get_set_same, x3, ha4, F3.loc 0x58 (by decide), P.l58, ← BitVec.ofNat_add, Nat.add_comm]
  have w5 := h.pf_enc32 F4.cur hoffi
  obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_op F4 (j := 1157) i1157_l rp4 rfl rfl
    (h.pf_safe_of (accessOf_loadD s4 2 .rdx .rdx 0x0#64)
      (fun k hk => Or.inr (by rw [x4, BitVec.add_zero]; exact w5.2 k hk)))
    (movLoadD_step s4 F4.core.fr.live .rdx .rdx 0x0#64 2) (rk (R := s4.regs) (by decide))
  have x5 : s5.regs.get .rdx = nv (u32At m (stf.pos + f.sszOffset)) := by
    rw [rg5, Regs.get_set_same, x4, BitVec.add_zero, w5.1]
    exact PF.and_mask32 _ (PF.u32_lt _ _)
  have o5 : ∀ g, g ≠ .rcx → g ≠ .rdx → s5.regs.get g = w.regs.get g := fun g h1 h2 => by
    rw [rg5, rk_other h2, rg4, rk_other h2, rg3, rk_other h2, o2 g h1]
  have hr14 : s5.regs.get .r14 = nv v := by rw [o5 .r14 (by decide) (by decide), exit.regs .r14 (by decide) (by decide), P.r14]
  have hrbp : s5.regs.get .rbp = nv (scope m a) := by
    rw [o5 .rbp (by decide) (by decide), exit.regs .rbp (by decide) (by decide), P.rbp]
  have I2 := PF.mapped_piece p2 exit.fs.core exit.pc i1143_l
  have I3 := PF.mapped_piece p3 F2.core rp2 i1148_l
  have I4 := PF.mapped_piece p4 F3.core rp3 i1152_l
  have I5 := PF.mapped_piece p5 F4.core rp4 i1157_l
  have A2 : accessList (observe w (tr2.map Prod.snd)) = [⟨false, SP e + 0x48#64, 8⟩] := by
    simp [I2, observe, accessList, accessOf_load, exit.fs.core.fr.rsp]
  have A3 : accessList (observe s2 (tr3.map Prod.snd)) = [⟨false, nv (fa m a i) + 0x10#64, 8⟩] := by
    simp [I3, observe, accessList, accessOf_load, x2]
  have A4 : accessList (observe s3 (tr4.map Prod.snd)) = [⟨false, SP e + 0x58#64, 8⟩] := by
    simp [I4, observe, accessList, accessOf_addRMd, F3.core.fr.rsp]
  have A5 : accessList (observe s4 (tr5.map Prod.snd)) = [⟨false, nv (stf.pos + f.sszOffset) + 0#64, 4⟩] := by
    simp [I5, observe, accessList, accessOf_loadD, x4]
  have q23 := p2.append p3
  have q234 := q23.append p4
  refine ⟨_, s5, q234.append p5, ⟨F5, rp5, x5, hr14, hrbp, o5 _ (by decide) (by decide), o5 _ (by decide) (by decide)⟩, ?_, ?_⟩
  · simp only [q234, q23, List.map_append, I2, I3, I4, I5, List.cons_append, List.nil_append]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using
      piece_access_append q234 p5 (piece_access_append q23 p4 (piece_access_append p2 p3 A2 A3) A4) A5

end Ssz.X86_64.ssz_decode_value.DecodePub
