import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsPass1
import SszProofs.X86_64.ssz_decode_value.PathF10

/-! The first pass ends with the consumed span and the first variable record. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.X86_64.ssz_get_generalized_index (ae_sub)

structure FieldsFirstExit (e : Env) (m : Bytes) (a : Args) (u : Cpu) (V : Nat → Val)
    (v : Nat) (p s : DState) : Prop where
  fs : FSt e m a u V s
  pc : u.rip = pcOf dv e.link 1056
  spanReg : u.regs.get .rax = nv (s.pos - p.pos)
  destReg : u.regs.get .r14 = nv v
  scopeReg : u.regs.get .rbp = nv (scope m a)
  firstReg : u.regs.get .rcx = nv (fv m a (nd m a).length)
  flag : Cc.ne.eval u.flags = !decide (nv (fv m a (nd m a).length) = 0)

set_option maxHeartbeats 3500000 in
theorem fields_first_exit_run {e : Env} {m : Bytes} {a : Args} {u : Cpu}
    {V : Nat → Val} {v : Nat} {stf st1 : DState} (h : Setup e m a) (hk : (nd m a).kind = kindContainer)
    (P : P41 e m a u V v stf (nd m a).length st1) :
    ∃ t s, DPiece e m a u s t 7 ∧ FieldsFirstExit e m a s V v stf st1 ∧
      t.map Prod.snd = [i895, i900, i905, i1039, i1043, i1048, i1053] ∧
      accessList (observe u (t.map Prod.snd)) =
        [⟨false, SP e + 0x48#64, 8⟩, ⟨false, SP e + 0x68#64, 8⟩, ⟨false, nv a.cursor + 0#64, 8⟩,
          ⟨false, SP e + 0x58#64, 8⟩, ⟨false, SP e + 0x60#64, 8⟩] := by
  have he := h.entry
  obtain ⟨fe1, fe2, fe3, fe4⟩ := PF.fend he hk
  have hend := PF.end_le he
  have hpe := P.pe
  have hstf : stf.pos ≤ st1.pos := by rw [P.pos]; omega
  -- 895, 900, 905
  obtain ⟨tr1, s1, p1, F1, rp1, x1, o1, fl1, mm1⟩ := h.pf_ldL P.fs (j := 895) (len := 5) (d := 0x48) (by decide)
    (dst := .rcx) (by decide) i895_l P.rip
  rw [P.l48] at x1
  have ha2 := h.pf_addr F1.core 0x68
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_op F1 (j := 900) i900_l rp1 rfl rfl
    (h.pf_safe_of (accessOf_binRM s1 5 .cmp .rcx .rsp 0x68#64)
      (fun k hk => by rw [ha2]; exact h.pf_safeLoc F1.core 0x68 (by omega) false k hk))
    (MerkleSteps.cmpRM_step s1 F1.core.fr.live .rcx .rsp 0x68#64 5) (fun _ _ => rfl)
  have hold3 : Cc.ae.eval s2.flags = true := by
    rw [fl2, ae_sub, ha2, F1.loc 0x68 (by decide), P.l68, x1, toNat_ofNat_lt fe1]
    simp
  obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_jt F2 (j := 905) (T := 1039) i905_l (by decide)
    (by rw [offset_eq]; rfl) rp2 hold3
  have o3 : ∀ g, g ≠ .rcx → s3.regs.get g = u.regs.get g := fun g hg => by rw [rg3, rg2, o1 g hg]
  -- 1039: rax := [r13]
  have w4 := h.pf_r13Word F3.core F3.cur
  obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_op F3 (j := 1039) i1039_l rp3 rfl rfl
    (h.pf_safe_of (accessOf_load s3 4 .rax .r13 0x0#64) (fun k hk => Or.inr (w4.2.1 k hk)))
    (movLoad_step s3 F3.core.fr.live .rax .r13 0x0#64 4) (rk (R := s3.regs) (by decide))
  have x4 : s4.regs.get .rax = nv st1.pos := by rw [rg4, Regs.get_set_same, w4.1]
  -- 1043: rax -= [SP + 0x58]
  have ha5 := h.pf_addr F4.core 0x58
  obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_op F4 (j := 1043) i1043_l rp4 rfl rfl
    (h.pf_safe_of (accessOf_binRM s4 5 .sub .rax .rsp 0x58#64)
      (fun k hk => by rw [ha5]; exact h.pf_safeLoc F4.core 0x58 (by omega) false k hk))
    (subRM_step s4 F4.core.fr.live .rax .rsp 0x58#64 5) (rk (R := s4.regs) (by decide))
  have x5 : s5.regs.get .rax = nv (st1.pos - stf.pos) := by
    rw [rg5, Regs.get_set_same, x4, ha5, F4.loc 0x58 (by decide), P.l58]
    exact PF.nv_sub hstf (by omega)
  -- 1048: rcx := [SP + 0x60]
  obtain ⟨tr6, s6, p6, F6, rp6, x6, o6, fl6, mm6⟩ := h.pf_ldL F5 (j := 1048) (len := 5) (d := 0x60) (by decide)
    (dst := .rcx) (by decide) i1048_l rp5
  rw [P.l60] at x6
  have y6 : s6.regs.get .rax = nv (st1.pos - stf.pos) := by rw [o6 .rax (by decide), x5]
  -- 1053: test rcx, rcx
  obtain ⟨tr7, s7, p7, F7, rp7, rg7, fl7, mm7⟩ := h.pf_op F6 (j := 1053) i1053_l rp6 rfl rfl
    (PF.safe_nil (accessOf_binRegReg s6 3 .test .q .rcx .rcx)) (testRR_step s6 F6.core.fr.live .rcx 3)
    (fun _ _ => rfl)
  have hne : Cc.ne.eval s7.flags = !decide (nv (fv m a (nd m a).length) = 0) := by
    rw [fl7, ssz_get_generalized_index.ne_logic, x6]
  have r14' : s7.regs.get .r14 = nv v := by
    rw [rg7, o6 .r14 (by decide), rg5, rk_other (by decide), rg4, rk_other (by decide), o3 .r14 (by decide),
      P.r14]
  have rbp' : s7.regs.get .rbp = nv (scope m a) := by
    rw [rg7, o6 .rbp (by decide), rg5, rk_other (by decide), rg4, rk_other (by decide), o3 .rbp (by decide),
      P.rbp]
  have I1 := PF.mapped_piece p1 P.fs.core P.rip i895_l
  have I2 := PF.mapped_piece p2 F1.core rp1 i900_l
  have I3 := PF.mapped_piece p3 F2.core rp2 i905_l
  have I4 := PF.mapped_piece p4 F3.core rp3 i1039_l
  have I5 := PF.mapped_piece p5 F4.core rp4 i1043_l
  have I6 := PF.mapped_piece p6 F5.core rp5 i1048_l
  have I7 := PF.mapped_piece p7 F6.core rp6 i1053_l
  have A1 : accessList (observe u (tr1.map Prod.snd)) = [⟨false, SP e + 0x48#64, 8⟩] := by
    simp [I1, observe, accessList, accessOf_load, P.fs.core.fr.rsp]
  have A2 : accessList (observe s1 (tr2.map Prod.snd)) = [⟨false, SP e + 0x68#64, 8⟩] := by
    simp [I2, observe, accessList, accessOf_binRM, F1.core.fr.rsp]
  have A3 : accessList (observe s2 (tr3.map Prod.snd)) = [] := by
    simp [I3, observe, accessList, accessOf_jcc]
  have A4 : accessList (observe s3 (tr4.map Prod.snd)) = [⟨false, nv a.cursor + 0#64, 8⟩] := by
    simp [I4, observe, accessList, accessOf_load, F3.core.fr.r13]
  have A5 : accessList (observe s4 (tr5.map Prod.snd)) = [⟨false, SP e + 0x58#64, 8⟩] := by
    simp [I5, observe, accessList, accessOf_binRM, F4.core.fr.rsp]
  have A6 : accessList (observe s5 (tr6.map Prod.snd)) = [⟨false, SP e + 0x60#64, 8⟩] := by
    simp [I6, observe, accessList, accessOf_load, F5.core.fr.rsp]
  have A7 : accessList (observe s6 (tr7.map Prod.snd)) = [] := by
    simp [I7, observe, accessList, accessOf_binRegReg]
  have Q2 := p1.append p2
  have O2 := piece_access_append p1 p2 A1 A2
  have Q3 := Q2.append p3
  have O3 := piece_access_append Q2 p3 O2 A3
  have Q4 := Q3.append p4
  have O4 := piece_access_append Q3 p4 O3 A4
  have Q5 := Q4.append p5
  have O5 := piece_access_append Q4 p5 O4 A5
  have Q6 := Q5.append p6
  have O6 := piece_access_append Q5 p6 O5 A6
  have Q7 := Q6.append p7
  have O7 := piece_access_append Q6 p7 O6 A7
  refine ⟨_, s7, Q7, ⟨F7, rp7, by rw [rg7, y6], r14', rbp', by rw [rg7, x6], hne⟩, ?_, ?_⟩
  · simp only [Q7, Q6, Q5, Q4, Q3, Q2, List.map_append, I1, I2, I3, I4, I5, I6, I7, List.cons_append, List.nil_append]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using O7

end Ssz.X86_64.ssz_decode_value.DecodePub
