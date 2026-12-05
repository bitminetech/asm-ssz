import SszProofs.X86_64.ssz_decode_value.PathF10

/-! Group (f) on x86-64: the `NEXT_END` macro (at 1097 in label 47, at 1200 in label 49), 46 bytes
from `N`: from the variable record `i` (the local 0x48), find the next variable record `j` (R8,
0 when none) and its offset in the encoding (R9; the scope when none). 5 steps per fixed record
skipped.

- `NE N`: the listed instructions at `N` (`ne1097`, `ne1200`).
- `NEOut`: the result registers.
- `Setup.pf_ne_loop`: the loop over the records after `c`; `Setup.pf_ne`: the whole macro. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000

/-- The listed instructions of `NEXT_END` at `N`. -/
structure NE (N : Nat) : Prop where
  i0 : listed dv N [⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 0x48#64}), 5⟩] = true
  i5 : listed dv (N + 5) [⟨.bin .add .q (.reg .r8) (.imm 0x20#64), 4⟩] = true
  i9 : listed dv (N + 9) [⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rsp, disp := 0x68#64}), 5⟩] = true
  i14 : listed dv (N + 14) [⟨.jcc .ae 0x18#64, 2⟩] = true
  i16 : listed dv (N + 16) [⟨.bin .test .q (.mem {base := some .r8, disp := 0x18#64}) (.imm 0x1#64), 8⟩] = true
  i24 : listed dv (N + 24) [⟨.jcc .e 0xffffffffffffffeb#64, 2⟩] = true
  i26 : listed dv (N + 26) [⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 0x10#64}), 4⟩] = true
  i30 : listed dv (N + 30) [⟨.bin .add .q (.reg .r9) (.mem {base := some .rsp, disp := 0x58#64}), 5⟩] = true
  i35 : listed dv (N + 35) [⟨.mov .d (.reg .r9) (.mem {base := some .r9, disp := 0x0#64}), 3⟩] = true
  i38 : listed dv (N + 38) [⟨.jmp (.rel 0x6#64), 2⟩] = true
  i40 : listed dv (N + 40) [⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩] = true
  i43 : listed dv (N + 43) [⟨.mov .q (.reg .r9) (.reg .rbp), 3⟩] = true
  t14 : BitVec.ofNat 64 (dv.offset + (N + 14)) + BitVec.ofNat 64 2 + 0x18#64 = BitVec.ofNat 64 (dv.offset + (N + 40))
  t24 : BitVec.ofNat 64 (dv.offset + (N + 24)) + BitVec.ofNat 64 2 + 0xffffffffffffffeb#64 =
    BitVec.ofNat 64 (dv.offset + (N + 5))
  t38 : BitVec.ofNat 64 (dv.offset + (N + 38)) + BitVec.ofNat 64 2 + 0x6#64 = BitVec.ofNat 64 (dv.offset + (N + 46))
  lt : N + 46 < 2164

def neReadCode : List Instr :=
  [⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 0x10#64}), 4⟩,
    ⟨.bin .add .q (.reg .r9) (.mem {base := some .rsp, disp := 0x58#64}), 5⟩,
    ⟨.mov .d (.reg .r9) (.mem {base := some .r9, disp := 0x0#64}), 3⟩,
    ⟨.jmp (.rel 0x6#64), 2⟩]

def neNoneCode : List Instr :=
  [⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩,
    ⟨.mov .q (.reg .r9) (.reg .rbp), 3⟩]

def neAdvCode : List Instr :=
  [⟨.bin .add .q (.reg .r8) (.imm 0x20#64), 4⟩,
    ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rsp, disp := 0x68#64}), 5⟩]

theorem ne1097 : NE 1097 :=
  ⟨i1097_l, i1102_l, i1106_l, i1111_l, i1113_l, i1121_l, i1123_l, i1127_l, i1132_l, i1135_l, i1137_l, i1140_l,
    by rw [offset_eq]; rfl, by rw [offset_eq]; rfl, by rw [offset_eq]; rfl, by decide⟩

theorem ne1200 : NE 1200 :=
  ⟨i1200_l, i1205_l, i1209_l, i1214_l, i1216_l, i1224_l, i1226_l, i1230_l, i1235_l, i1238_l, i1240_l, i1243_l,
    by rw [offset_eq]; rfl, by rw [offset_eq]; rfl, by rw [offset_eq]; rfl, by decide⟩

/-- The result of `NEXT_END` from record `i`: the next variable record `j` and its offset, or none. -/
def NEOut (m : Bytes) (a : Args) (stf : DState) (i : Nat) (u : Cpu) : Prop :=
  (∃ j, ∃ hj : j < (fsl m a).length, i < j ∧ fieldVariable (fsl m a)[j] = true ∧
    (∀ l, ∀ hl : l < (fsl m a).length, i < l → l < j → fieldVariable (fsl m a)[l] = false) ∧
    u.regs.get .r8 = nv (fa m a j) ∧ u.regs.get .r9 = nv (u32At m (stf.pos + (fsl m a)[j].sszOffset))) ∨
  ((∀ l, ∀ hl : l < (fsl m a).length, i < l → fieldVariable (fsl m a)[l] = false) ∧
    u.regs.get .r8 = 0 ∧ u.regs.get .r9 = nv (scope m a))


theorem PF.u32_lt (m : Bytes) (x : Nat) : u32At m x < 2 ^ 32 :=
  Ssz.Proofs.Reference.MerklePacked.readLE_lt m 4 x

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
/-- N + 26 to N + 46: the offset of the variable record `j` in the encoding. -/
theorem pf_ne_read_observed {N : Nat} (ne : NE N) (hk : (nd m a).kind = kindContainer) {u : Cpu} {V : Nat → Val}
    {st stf : DState} (hs : FSt e m a u V st) (pc : u.rip = pcOf dv e.link (N + 26)) {j : Nat}
    (hj : j < (fsl m a).length) (r8 : u.regs.get .r8 = nv (fa m a j)) (l58 : V 0x58 = nv stf.pos)
    (hoff : pos m a ≤ stf.pos + (fsl m a)[j].sszOffset ∧ stf.pos + (fsl m a)[j].sszOffset + 4 ≤ endAddr m a) :
    ∃ tr s, DPiece e m a u s tr 4 ∧ FSt e m a s V st ∧ s.rip = pcOf dv e.link (N + 46) ∧
      s.regs.get .r8 = nv (fa m a j) ∧ s.regs.get .r9 = nv (u32At m (stf.pos + (fsl m a)[j].sszOffset)) ∧
      (∀ g, g ≠ .r9 → s.regs.get g = u.regs.get g) ∧
      tr.map Prod.snd = neReadCode ∧ accessList (observe u (tr.map Prod.snd)) = [⟨false, nv (fa m a j) + 0x10#64, 8⟩, ⟨false, SP e + 0x58#64, 8⟩, ⟨false, nv (stf.pos + (fsl m a)[j].sszOffset) + 0#64, 4⟩] := by
  have hj2 : j < (nd m a).length := by rw [← PF.fsl_len]; exact hj
  have hsog : (fsl m a)[j] = fieldAt m (fa m a j) := PF.fsl_get hj
  generalize hfj : (fsl m a)[j] = f at hoff hsog ⊢
  have hso : f.sszOffset = u64At m (fa m a j + 16) := by rw [hsog]; rfl
  have w1 := h.pf_recWord hs.cur hk hj2 16 (by omega)
  obtain ⟨tr1, s1, p1, F1, rp1, rg1, fl1, mm1⟩ := h.pf_op hs (j := N + 26) ne.i26 pc rfl rfl
    (h.pf_safe_of (accessOf_load u 4 .r9 .r8 0x10#64)
      (fun k hk => Or.inr (by rw [r8, PF.nv_addl]; exact w1.2 k hk)))
    (movLoad_step u hs.core.fr.live .r9 .r8 0x10#64 4) (rk (R := u.regs) (by decide))
  have x1 : s1.regs.get .r9 = nv f.sszOffset := by
    rw [rg1, Regs.get_set_same, r8, PF.nv_addl, w1.1, hso]
  have ha2 := h.pf_addr F1.core 0x58
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_op F1 (j := N + 30) ne.i30 rp1 rfl rfl
    (h.pf_safe_of (accessOf_addRMd s1 5 .r9 .rsp 0x58#64)
      (fun k hk => by rw [ha2]; exact h.pf_safeLoc F1.core 0x58 (by omega) false k hk))
    (addRMd_step s1 F1.core.fr.live .r9 .rsp 0x58#64 5) (rk (R := s1.regs) (by decide))
  have x2 : s2.regs.get .r9 = nv (stf.pos + f.sszOffset) := by
    rw [rg2, Regs.get_set_same, x1, ha2, F1.loc 0x58 (by decide), l58, ← BitVec.ofNat_add, Nat.add_comm]
  have w3 := h.pf_enc32 F2.cur hoff
  obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_op F2 (j := N + 35) ne.i35 rp2 rfl rfl
    (h.pf_safe_of (accessOf_loadD s2 3 .r9 .r9 0x0#64)
      (fun k hk => Or.inr (by rw [x2, BitVec.add_zero]; exact w3.2 k hk)))
    (movLoadD_step s2 F2.core.fr.live .r9 .r9 0x0#64 3) (rk (R := s2.regs) (by decide))
  have x3 : s3.regs.get .r9 = nv (u32At m (stf.pos + f.sszOffset)) := by
    rw [rg3, Regs.get_set_same, x2, BitVec.add_zero, w3.1]
    exact PF.and_mask32 _ (PF.u32_lt _ _)
  obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_jm F3 (j := N + 38) (T := N + 46) ne.i38 ne.lt ne.t38 rp3
  have I1 := PF.mapped_piece p1 hs.core pc ne.i26
  have A1 : accessList (observe u (tr1.map Prod.snd)) = [⟨false, nv (fa m a j) + 0x10#64, 8⟩] := by
    simp [I1, observe, accessList, accessOf_load, r8]
  have I2 := PF.mapped_piece p2 F1.core rp1 ne.i30
  have A2 : accessList (observe s1 (tr2.map Prod.snd)) = [⟨false, SP e + 0x58#64, 8⟩] := by
    simp [I2, observe, accessList, accessOf_addRMd, F1.core.fr.rsp]
  have I3 := PF.mapped_piece p3 F2.core rp2 ne.i35
  have A3 : accessList (observe s2 (tr3.map Prod.snd)) = [⟨false, nv (stf.pos + f.sszOffset) + 0#64, 4⟩] := by
    simp [I3, observe, accessList, accessOf_loadD, x2]
  have I4 := PF.mapped_piece p4 F3.core rp3 ne.i38
  have A4 : accessList (observe s3 (tr4.map Prod.snd)) = [] := by
    simp [I4, observe, accessList, accessOf_jmp]
  refine ⟨_, s4, ((p1.append p2).append p3).append p4, F4, rp4, ?_, ?_, (fun g hg => ?_), ?_, ?_⟩
  · rw [rg4, rg3, rk_other (by decide), rg2, rk_other (by decide), rg1, rk_other (by decide), r8]
  · rw [rg4, x3]
  · rw [rg4, rg3, rk_other hg, rg2, rk_other hg, rg1, rk_other hg]
  · simp only [neReadCode, List.map_append, I1, I2, I3, I4, List.cons_append, List.nil_append]
  · have Q2 := p1.append p2
    have Q3 := Q2.append p3
    simpa only [List.append_nil, List.nil_append, List.cons_append] using
      piece_access_append Q3 p4 (piece_access_append Q2 p3 (piece_access_append p1 p2 A1 A2) A3) A4


theorem pf_ne_read {N : Nat} (ne : NE N) (hk : (nd m a).kind = kindContainer) {u : Cpu} {V : Nat → Val}
    {st stf : DState} (hs : FSt e m a u V st) (pc : u.rip = pcOf dv e.link (N + 26)) {j : Nat}
    (hj : j < (fsl m a).length) (r8 : u.regs.get .r8 = nv (fa m a j)) (l58 : V 0x58 = nv stf.pos)
    (hoff : pos m a ≤ stf.pos + (fsl m a)[j].sszOffset ∧ stf.pos + (fsl m a)[j].sszOffset + 4 ≤ endAddr m a) :
    ∃ tr s, DPiece e m a u s tr 4 ∧ FSt e m a s V st ∧ s.rip = pcOf dv e.link (N + 46) ∧
      s.regs.get .r8 = nv (fa m a j) ∧ s.regs.get .r9 = nv (u32At m (stf.pos + (fsl m a)[j].sszOffset)) ∧
      (∀ g, g ≠ .r9 → s.regs.get g = u.regs.get g) := by
  obtain ⟨tr, v, P, F, rip, a, b, regs, _, _⟩ :=
    h.pf_ne_read_observed ne hk hs pc hj r8 l58 hoff
  exact ⟨tr, v, P, F, rip, a, b, regs⟩

set_option maxHeartbeats 8000000 in
/-- N + 40 to N + 46: no next variable record. -/
theorem pf_ne_none_observed {N : Nat} (ne : NE N) {u : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st)
    (pc : u.rip = pcOf dv e.link (N + 40)) (rbp : u.regs.get .rbp = nv (scope m a)) :
    ∃ tr s, DPiece e m a u s tr 2 ∧ FSt e m a s V st ∧ s.rip = pcOf dv e.link (N + 46) ∧
      s.regs.get .r8 = 0 ∧ s.regs.get .r9 = nv (scope m a) ∧ (∀ g, g ≠ .r8 → g ≠ .r9 → s.regs.get g = u.regs.get g) ∧
      tr.map Prod.snd = neNoneCode ∧ accessList (observe u (tr.map Prod.snd)) = [] := by
  obtain ⟨tr1, s1, p1, F1, rp1, rg1, fl1, mm1⟩ := h.pf_op hs (j := N + 40) ne.i40 pc rfl rfl
    (PF.safe_nil (accessOf_binRegReg u 3 .xor .d .r8 .r8)) (zeroD_step u hs.core.fr.live .r8 3)
    (rk (R := u.regs) (by decide))
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_op F1 (j := N + 43) ne.i43 rp1 rfl rfl
    (PF.safe_nil (accessOf_movReg s1 3 .r9 .rbp)) (movReg_step s1 F1.core.fr.live .r9 .rbp 3)
    (rk (R := s1.regs) (by decide))
  have I1 := PF.mapped_piece p1 hs.core pc ne.i40
  have A1 : accessList (observe u (tr1.map Prod.snd)) = [] := by
    simp [I1, observe, accessList, accessOf_binRegReg]
  have I2 := PF.mapped_piece p2 F1.core rp1 ne.i43
  have A2 : accessList (observe s1 (tr2.map Prod.snd)) = [] := by
    simp [I2, observe, accessList, accessOf_movReg]
  refine ⟨_, s2, p1.append p2, F2, rp2, ?_, ?_, (fun g h8 h9 => ?_), ?_, ?_⟩
  · rw [rg2, rk_other (by decide), rg1, Regs.get_set_same]
  · rw [rg2, Regs.get_set_same, rg1, rk_other (by decide), rbp]
  · rw [rg2, rk_other h9, rg1, rk_other h8]
  · simp only [neNoneCode, List.map_append, I1, I2, List.cons_append, List.nil_append]
  · simpa only [List.append_nil, List.nil_append] using piece_access_append p1 p2 A1 A2


theorem pf_ne_none {N : Nat} (ne : NE N) {u : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st)
    (pc : u.rip = pcOf dv e.link (N + 40)) (rbp : u.regs.get .rbp = nv (scope m a)) :
    ∃ tr s, DPiece e m a u s tr 2 ∧ FSt e m a s V st ∧ s.rip = pcOf dv e.link (N + 46) ∧
      s.regs.get .r8 = 0 ∧ s.regs.get .r9 = nv (scope m a) ∧ (∀ g, g ≠ .r8 → g ≠ .r9 → s.regs.get g = u.regs.get g) := by
  obtain ⟨tr, v, P, F, rip, a, b, regs, _, _⟩ :=
    h.pf_ne_none_observed ne hs pc rbp
  exact ⟨tr, v, P, F, rip, a, b, regs⟩

set_option maxHeartbeats 16000000 in
/-- `N + 5` to `N + 14`: the next record `c + 1` and the compare with the end of the records. -/
theorem pf_ne_adv_observed {N : Nat} (ne : NE N) (hk : (nd m a).kind = kindContainer) {u : Cpu} {V : Nat → Val} {st : DState}
    {c : Nat} (F : FSt e m a u V st) (pc : u.rip = pcOf dv e.link (N + 5)) (r8 : u.regs.get .r8 = nv (fa m a c))
    (hc : c < (nd m a).length) (l68 : V 0x68 = nv (fa m a (nd m a).length)) :
    ∃ tr s2, DPiece e m a u s2 tr 2 ∧ FSt e m a s2 V st ∧ s2.rip = pcOf dv e.link (N + 14) ∧
      s2.regs.get .r8 = nv (fa m a (c + 1)) ∧ (∀ g, g ≠ .r8 → s2.regs.get g = u.regs.get g) ∧
      Cc.ae.eval s2.flags = decide (fa m a (nd m a).length ≤ fa m a (c + 1)) ∧
      tr.map Prod.snd = neAdvCode ∧ accessList (observe u (tr.map Prod.snd)) = [⟨false, SP e + 0x68#64, 8⟩] := by
  obtain ⟨fe1, fe2, fe3, fe4⟩ := PF.fend h.entry hk
  have hfa1 := PF.fa_succ (m := m) (a := a) c
  have hlt := PF.fa_lt_end h.entry hk hc
  obtain ⟨tr1, s1, p1, F1, rp1, rg1, fl1, mm1⟩ := h.pf_op F (j := N + 5) ne.i5 pc rfl rfl
    (PF.safe_nil (accessOf_binRegImm u 4 .add .q .r8 0x20#64))
    (addRI_step u F.core.fr.live .r8 0x20#64 4) (rk (R := u.regs) (by decide))
  have x1 : s1.regs.get .r8 = nv (fa m a (c + 1)) := by rw [rg1, Regs.get_set_same, r8, PF.nv_addl, hfa1]
  have o1 : ∀ g, g ≠ .r8 → s1.regs.get g = u.regs.get g := fun g hg => by rw [rg1]; exact rk_other hg
  have ha2 := h.pf_addr F1.core 0x68
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_op F1 (j := N + 9) ne.i9 rp1 rfl rfl
    (h.pf_safe_of (accessOf_binRM s1 5 .cmp .r8 .rsp 0x68#64)
      (fun k hk => by rw [ha2]; exact h.pf_safeLoc F1.core 0x68 (by omega) false k hk))
    (MerkleSteps.cmpRM_step s1 F1.core.fr.live .r8 .rsp 0x68#64 5) (fun _ _ => rfl)
  have I1 := PF.mapped_piece p1 F.core pc ne.i5
  have A1 : accessList (observe u (tr1.map Prod.snd)) = [] := by
    simp [I1, observe, accessList, accessOf_binRegImm]
  have I2 := PF.mapped_piece p2 F1.core rp1 ne.i9
  have A2 : accessList (observe s1 (tr2.map Prod.snd)) = [⟨false, SP e + 0x68#64, 8⟩] := by
    simp [I2, observe, accessList, accessOf_binRM, F1.core.fr.rsp]
  refine ⟨_, s2, p1.append p2, F2, rp2, by rw [rg2, x1], (fun g hg => by rw [rg2, o1 g hg]), ?_, ?_, ?_⟩
  · rw [fl2, ae_sub, ha2, F1.loc 0x68 (by decide), l68, x1, toNat_ofNat_lt fe1,
      toNat_ofNat_lt (by have := PF.fa_succ (m := m) (a := a) c; omega)]
  · simp only [neAdvCode, List.map_append, I1, I2, List.cons_append, List.nil_append]
  · simpa only [List.append_nil, List.nil_append] using piece_access_append p1 p2 A1 A2


theorem pf_ne_adv {N : Nat} (ne : NE N) (hk : (nd m a).kind = kindContainer) {u : Cpu} {V : Nat → Val} {st : DState}
    {c : Nat} (F : FSt e m a u V st) (pc : u.rip = pcOf dv e.link (N + 5)) (r8 : u.regs.get .r8 = nv (fa m a c))
    (hc : c < (nd m a).length) (l68 : V 0x68 = nv (fa m a (nd m a).length)) :
    ∃ tr s2, DPiece e m a u s2 tr 2 ∧ FSt e m a s2 V st ∧ s2.rip = pcOf dv e.link (N + 14) ∧
      s2.regs.get .r8 = nv (fa m a (c + 1)) ∧ (∀ g, g ≠ .r8 → s2.regs.get g = u.regs.get g) ∧
      Cc.ae.eval s2.flags = decide (fa m a (nd m a).length ≤ fa m a (c + 1)) := by
  obtain ⟨tr, v, P, F, rip, a, regs, flag, _, _⟩ :=
    h.pf_ne_adv_observed ne hk F pc r8 hc l68
  exact ⟨tr, v, P, F, rip, a, regs, flag⟩

set_option maxHeartbeats 16000000 in
/-- The loop of `NEXT_END` at `N + 5`: R8 = record `c`, the records `i < l ≤ c` fixed; `d` records are left. -/
theorem pf_ne_loop {N : Nat} (ne : NE N) (hk : (nd m a).kind = kindContainer) {stf st : DState} {V : Nat → Val}
    {i : Nat}
    (hoff : ∀ j, ∀ hj : j < (fsl m a).length, fieldVariable (fsl m a)[j] = true →
      pos m a ≤ stf.pos + (fsl m a)[j].sszOffset ∧ stf.pos + (fsl m a)[j].sszOffset + 4 ≤ endAddr m a)
    (l58 : V 0x58 = nv stf.pos) (l68 : V 0x68 = nv (fa m a (nd m a).length)) (d : Nat) :
    ∀ (u : Cpu) (c : Nat), (nd m a).length - (c + 1) = d → c < (nd m a).length → FSt e m a u V st →
      u.rip = pcOf dv e.link (N + 5) → u.regs.get .r8 = nv (fa m a c) →
      (∀ l, ∀ hl : l < (fsl m a).length, i < l → l ≤ c → fieldVariable (fsl m a)[l] = false) →
      u.regs.get .rbp = nv (scope m a) → i ≤ c →
      ∃ cnt tr s, cnt ≤ 5 * d + 9 ∧ DPiece e m a u s tr cnt ∧ FSt e m a s V st ∧ s.rip = pcOf dv e.link (N + 46) ∧
        NEOut m a stf i s ∧ (∀ g, g ≠ .r8 → g ≠ .r9 → s.regs.get g = u.regs.get g) := by
  induction d with
  | zero =>
    intro u c hd hc F pc r8 hfix rbp hic
    obtain ⟨tr12, s2, p12, F2, rp2, x2, o2, hae⟩ := h.pf_ne_adv ne hk F pc r8 hc l68
    have hc1 : c + 1 = (nd m a).length := by omega
    have hlen : (fsl m a).length = (nd m a).length := PF.fsl_len
    have hold : Cc.ae.eval s2.flags = true := by rw [hae, decide_eq_true_iff, hc1]
    obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_jt F2 (j := N + 14) (T := N + 40) ne.i14
      (by have := ne.lt; omega) ne.t14 rp2 hold
    obtain ⟨tr4, s4, p4, F4, rp4, x4, y4, o4⟩ := h.pf_ne_none ne F3 rp3 (by rw [rg3, o2 .rbp (by decide)]; exact rbp)
    refine ⟨_, _, s4, by omega, ((p12.append p3).append p4), F4, rp4, Or.inr ⟨?_, x4, y4⟩, ?_⟩
    · intro l hl hil
      by_cases hlc : l ≤ c
      · exact hfix l hl hil hlc
      · exfalso; omega
    · intro g h8 h9; rw [o4 g h8 h9, rg3, o2 g h8]
  | succ d' ihd =>
    intro u c hd hc F pc r8 hfix rbp hic
    obtain ⟨tr12, s2, p12, F2, rp2, x2, o2, hae⟩ := h.pf_ne_adv ne hk F pc r8 hc l68
    have hc1 : c + 1 < (nd m a).length := by omega
    have hold : Cc.ae.eval s2.flags = false := by
      rw [hae, decide_eq_false_iff_not]
      have := PF.fa_lt_end h.entry hk hc1; omega
    obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_jf F2 (j := N + 14) ne.i14 rp2 hold
    have hcl : c + 1 < (fsl m a).length := by rw [PF.fsl_len]; exact hc1
    have w4 := h.pf_recWord F3.cur hk hc1 24 (by omega)
    have x3 : s3.regs.get .r8 = nv (fa m a (c + 1)) := by rw [rg3, x2]
    obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_op F3 (j := N + 16) ne.i16 rp3 rfl rfl
      (h.pf_safe_of (accessOf_testMI s3 8 .r8 0x18#64 1#64)
        (fun k hk => Or.inr (by rw [x3, PF.nv_addl]; exact w4.2 k hk)))
      (testMI_step s3 F3.core.fr.live .r8 0x18#64 1#64 8) (fun _ _ => rfl)
    obtain ⟨f, hf⟩ : ∃ f, (fsl m a)[c + 1] = f := ⟨_, rfl⟩
    have hfl : f.flags = u64At m (fa m a (c + 1) + 24) := by rw [← hf, PF.fsl_get hcl]; rfl
    have he4 : Cc.e.eval s4.flags = decide (f.flags % 2 = 0) := by
      rw [fl4, ssz_value_level.e_logic, x3, PF.nv_addl, w4.1, hfl]
      exact decide_eq_decide.mpr (PF.and1 _)
    have x4 : s4.regs.get .r8 = nv (fa m a (c + 1)) := by rw [rg4, x3]
    have o4 : ∀ g, g ≠ .r8 → s4.regs.get g = u.regs.get g := fun g hg => by rw [rg4, rg3, o2 g hg]
    by_cases hv : fieldVariable f = true
    · have hflag := (PF.fvar_iff _).mp hv
      have hv' : fieldVariable (fsl m a)[c + 1] = true := by rw [hf]; exact hv
      have hold4 : Cc.e.eval s4.flags = false := by rw [he4, decide_eq_false_iff_not]; omega
      obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_jf F4 (j := N + 24) ne.i24 rp4 hold4
      obtain ⟨tr6, s6, p6, F6, rp6, x6, y6, o6⟩ := h.pf_ne_read ne hk F5 rp5 hcl (by rw [rg5, x4]) l58 (hoff _ hcl hv')
      refine ⟨_, _, s6, by omega, (((p12.append p3).append p4).append p5).append p6, F6, rp6,
        Or.inl ⟨c + 1, hcl, by omega, hv', ?_, x6, y6⟩, ?_⟩
      · intro l hl hil hlj; exact hfix l hl hil (by omega)
      · intro g h8 h9; rw [o6 g h9, rg5, o4 g h8]
    · have hnv : fieldVariable (fsl m a)[c + 1] = false := by
        rw [hf]; exact Bool.eq_false_iff.mpr hv
      have hflag : f.flags % 2 = 0 := by
        have : ¬ (f.flags % 2 = 1) := fun h' => hv ((PF.fvar_iff _).mpr h')
        omega
      have hold4 : Cc.e.eval s4.flags = true := by rw [he4, decide_eq_true_iff]; exact hflag
      obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_jt F4 (j := N + 24) (T := N + 5) ne.i24
        (by have := ne.lt; omega) ne.t24 rp4 hold4
      obtain ⟨cnt, tr6, s6, hcnt, p6, F6, rp6, nout, o6⟩ := ihd s5 (c + 1)
        (by omega) hc1 F5 rp5 (by rw [rg5, x4])
        (fun l hl hil hlc => by
          by_cases hlc' : l ≤ c
          · exact hfix l hl hil hlc'
          · have : l = c + 1 := by omega
            subst this; exact hnv)
        (by rw [rg5, rg4, rg3, o2 .rbp (by decide)]; exact rbp) (by omega)
      refine ⟨_, _, s6, by omega, ((((p12.append p3).append p4).append p5).append p6), F6, rp6, nout, ?_⟩
      intro g h8 h9; rw [o6 g h8 h9, rg5, o4 g h8]

set_option maxHeartbeats 16000000 in
/-- The whole macro from `N`: R8 and R9 for the record after `i`. -/
theorem pf_ne {N : Nat} (ne : NE N) (hk : (nd m a).kind = kindContainer) {u : Cpu} {V : Nat → Val} {st stf : DState}
    {i : Nat} (hs : FSt e m a u V st) (pc : u.rip = pcOf dv e.link N) (hi : i < (nd m a).length)
    (l48 : V 0x48 = nv (fa m a i)) (l58 : V 0x58 = nv stf.pos) (l68 : V 0x68 = nv (fa m a (nd m a).length))
    (rbp : u.regs.get .rbp = nv (scope m a))
    (hoff : ∀ j, ∀ hj : j < (fsl m a).length, fieldVariable (fsl m a)[j] = true →
      pos m a ≤ stf.pos + (fsl m a)[j].sszOffset ∧ stf.pos + (fsl m a)[j].sszOffset + 4 ≤ endAddr m a) :
    ∃ cnt tr s, cnt ≤ 5 * ((nd m a).length - i) + 10 ∧ DPiece e m a u s tr cnt ∧ FSt e m a s V st ∧
      s.rip = pcOf dv e.link (N + 46) ∧ NEOut m a stf i s ∧ (∀ g, g ≠ .r8 → g ≠ .r9 → s.regs.get g = u.regs.get g) := by
  obtain ⟨tr1, s1, p1, F1, rp1, x1, o1, fl1, mm1⟩ := h.pf_ldL hs (j := N) (len := 5) (d := 0x48) (by decide)
    (dst := .r8) (by decide) ne.i0 pc
  rw [l48] at x1
  obtain ⟨cnt, tr2, s2, hcnt, p2, F2, rp2, nout, o2⟩ := h.pf_ne_loop ne hk hoff l58 l68 ((nd m a).length - (i + 1))
    s1 i rfl hi F1 rp1 x1 (fun l hl hil hlc => by omega) (by rw [o1 .rbp (by decide)]; exact rbp) (le_refl _)
  exact ⟨_, _, s2, by omega, p1.append p2, F2, rp2, nout, fun g h8 h9 => by rw [o2 g h8 h9, o1 g h8]⟩

end Setup

end Ssz.X86_64.ssz_decode_value
