import SszProofs.X86_64.ssz_get_generalized_index.Position

/-! A container step (offsets 235 to 243): the field bound, the field's node, then
label 50. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

theorem shr8 (x : Nat) (hx : x < 2 ^ 64) : nv x >>> ((8 : BitVec 8).toNat % 64) = nv (x / 2 ^ 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, nv_toNat hx, show (8 : BitVec 8).toNat % 64 = 8 from rfl,
    Nat.shiftRight_eq_div_pow, nv_toNat (by have := Nat.div_le_self x (2 ^ 8); omega)]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem fieldOff_in (k : Nat) (hk : k < (dOf m a).fieldsCount) (off : Nat) (ho : off + 8 ≤ 32) :
    a.type ≤ fieldsBase m a + 32 * k + off ∧ fieldsBase m a + 32 * k + off + 8 ≤ a.type + (dOf m a).size := by
  obtain ⟨h1, h2, h3⟩ := h.layout
  unfold fieldsBase
  unfold nodeStride fieldStride at *
  constructor
  · omega
  · have : 32 * k + 32 ≤ 32 * (dOf m a).fieldsCount := by omega
    omega

theorem fieldOff_u64 {M : Mem} (hk : Keep e M) (k : Nat) (hkc : k < (dOf m a).fieldsCount) (off : Nat) (ho : off + 8 ≤ 32) :
    M.readSize .q (nv (fieldsBase m a + 32 * k + off)) = nv (u64At m (fieldsBase m a + 32 * k + off)) :=
  h.desc_u64 hk _ (h.fieldOff_in k hkc off ho).1 (h.fieldOff_in k hkc off ho).2

end Setup

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Offset 235: a position at or past the field count goes to label 84. -/
theorem seg_contA {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 235) (stp len : Nat)
    (hs : stp < 2 ^ 64) (hl : len < 2 ^ 64) (r10 : u.regs.get .r10 = nv stp) (rax : u.regs.get .rax = nv len) :
    ∃ tr t, Piece e u t tr [] 2 ∧ t.regs = u.regs ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.rip = (if len ≤ stp then pcAt e.link 661 else pcAt e.link 244) := by
  have room := h.room.1
  obtain ⟨tr, t, p, g, mm, l, r⟩ := flag_jump' e room h.adm.valid 235 (cmpR .r10 .rax) .ae 0x1a1 6 contA_l 661
    (by decide) (by decide +kernel) u pc c.live (c.text h) c.rsp rfl rfl _ _ (cmpRegReg_step u c.live .r10 .rax 3)
  have acc : accessOf (cmpR .r10 .rax) u = [] := by
    simp [accessOf, cmpR, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  rw [acc] at p
  refine ⟨tr, t, p, g, mm, l, ?_⟩
  rw [r, ae_sub, r10, rax, nv_toNat hs, nv_toNat hl]
  by_cases hc : len ≤ stp <;> simp [hc, cmpR]

/-- Offset 244: the field's node and the leaf (the layout position of a field of a progressive
container), then label 50. -/
theorem seg_contB {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 244) (i : Nat)
    (hi : i < (dOf m a).nodesCount) (r14 : u.regs.get .r14 = nv ((dOf m a).nodeAddr i)) (stp : Nat)
    (r10 : u.regs.get .r10 = nv stp) (hf : (nodeRec (dOf m a) i).element + stp < (dOf m a).fieldsCount) :
    ∃ tr t, Piece e u t tr ([rd ((dOf m a).nodeAddr i + 16),
        rd ((dOf m a).fieldAddr ((nodeRec (dOf m a) i).element + stp)), rd ((dOf m a).nodeAddr i + 56)] ++
        (if (nodeRec (dOf m a) i).chunks = chunksSpine then
          [rd ((dOf m a).fieldAddr ((nodeRec (dOf m a) i).element + stp) + 24)] else []))
        (if (nodeRec (dOf m a) i).chunks = chunksSpine then 13 else 10) ∧ Com e m a k t ∧
      t.regs.get .rdi = nv ((dOf m a).nodeAddr (fieldRec (dOf m a) ((nodeRec (dOf m a) i).element + stp)).node) ∧
      t.regs.get .rsi = nv (if (nodeRec (dOf m a) i).chunks = chunksSpine then
        (fieldRec (dOf m a) ((nodeRec (dOf m a) i).element + stp)).flags / 2 ^ 8 else stp) ∧
      (∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → t.regs.get g = u.regs.get g) ∧ t.mem = u.mem ∧
      t.rip = pcAt e.link 401 := by
  have room := h.room.1
  have v := h.adm.valid
  set el := (nodeRec (dOf m a) i).element with hel
  set fn := (fieldRec (dOf m a) (el + stp)).node with hfn
  -- 1: element
  have rd1 : u.mem.readSize .q (u.regs.get .r14 + 0x10) = nv el := by
    rw [r14, ofNat_add_lit]
    have := h.node_u64 c.keep i hi 16 (by omega)
    rw [← nodeAddr_eq] at this; exact this
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e room 244 ldEl cB1 u pc c.live (c.text h) c.rsp rfl rfl
    (u.regs.set .rax (nv el)) u.mem (by rw [ldEl, ld, movLoad_step u c.live, rd1])
    (by rw [ldEl, ld, movLoad_step u c.live]) (by rw [ldEl, ld, movLoad_step u c.live])
    (by rw [ldEl, ld, movLoad_step u c.live]; exact c.live)
  rw [ldEl, ld, accessOf_load, r14, ofNat_add_lit] at p1
  have c1 := c.set l1 .rax _ (by simp [comRegs]) g1 m1
  -- 2: add the position
  obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e room 248 (addR .rax .r10) cB2 u1 rp1 l1 (c1.text h) c1.rsp rfl rfl
    (u1.regs.set .rax (nv el + nv stp)) u1.mem
    (by rw [addR, addRR_step u1 l1, g1, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide), r10])
    (by rw [addR, addRR_step u1 l1]) (by rw [addR, addRR_step u1 l1]) (by rw [addR, addRR_step u1 l1]; exact l1)
  rw [addR, accessOf_binRegReg] at p2
  have c2 := c1.set l2 .rax _ (by simp [comRegs]) g2 m2
  -- 3: shift by 5
  have nz5 : (5 : BitVec 8).toNat % 64 ≠ 0 := by decide
  obtain ⟨tr3, u3, p3, g3, m3, rp3, l3⟩ := one_step e room 251 shl5 cB3 u2 rp2 l2 (c2.text h) c2.rsp rfl rfl
    (u2.regs.set .rax ((nv el + nv stp) <<< ((5 : BitVec 8).toNat % 64))) u2.mem
    (by rw [shl5, shlI_step u2 l2 _ _ _ nz5, g2, Regs.get_set_same])
    (by rw [shl5, shlI_step u2 l2 _ _ _ nz5]) (by rw [shl5, shlI_step u2 l2 _ _ _ nz5])
    (by rw [shl5, shlI_step u2 l2 _ _ _ nz5]; exact l2)
  rw [shl5, acc_shift] at p3
  have c3 := c2.set l3 .rax _ (by simp [comRegs]) g3 m3
  -- 4: add the field base
  obtain ⟨tr4, u4, p4, g4, m4, rp4, l4⟩ := one_step e room 255 (addR .rax .r13) cB4 u3 rp3 l3 (c3.text h) c3.rsp rfl rfl
    (u3.regs.set .rax (nv ((dOf m a).fieldAddr (el + stp)))) u3.mem
    (by rw [addR, addRR_step u3 l3, c3.r13, g3, Regs.get_set_same, fieldAddr_shl, fieldAddr_eq])
    (by rw [addR, addRR_step u3 l3]) (by rw [addR, addRR_step u3 l3]) (by rw [addR, addRR_step u3 l3]; exact l3)
  rw [addR, accessOf_binRegReg] at p4
  have c4 := c3.set l4 .rax _ (by simp [comRegs]) g4 m4
  -- 5: the field's node number
  have rd5 : u4.mem.readSize .q (u4.regs.get .rax + 0) = nv fn := by
    rw [g4, Regs.get_set_same, add0, m4, m3, m2, m1, fieldAddr_eq]
    exact h.field_u64 c.keep _ hf
  obtain ⟨tr5, u5, p5, g5, m5, rp5, l5⟩ := one_step e room 258 ldF cB5 u4 rp4 l4 (c4.text h) c4.rsp rfl rfl
    (u4.regs.set .rdi (nv fn)) u4.mem (by rw [ldF, ld, movLoad_step u4 l4, rd5])
    (by rw [ldF, ld, movLoad_step u4 l4]) (by rw [ldF, ld, movLoad_step u4 l4])
    (by rw [ldF, ld, movLoad_step u4 l4]; exact l4)
  rw [ldF, ld, accessOf_load, g4, Regs.get_set_same, add0] at p5
  have c5 := c4.set l5 .rdi _ (by simp [comRegs]) g5 m5
  -- 6: times 72
  obtain ⟨tr6, u6, p6, g6, m6, rp6, l6⟩ := one_step e room 261 (imul72 .rdi) cB6 u5 rp5 l5 (c5.text h) c5.rsp rfl rfl
    (u5.regs.set .rdi (nv fn * 0x48)) u5.mem
    (by rw [imul72, imulRI_step u5 l5, imul_eq, g5, Regs.get_set_same])
    (by rw [imul72, imulRI_step u5 l5]) (by rw [imul72, imulRI_step u5 l5]) (by rw [imul72, imulRI_step u5 l5]; exact l5)
  rw [imul72, acc_imulRI] at p6
  have c6 := c5.set l6 .rdi _ (by simp [comRegs]) g6 m6
  -- 7: plus the node base
  obtain ⟨tr7, u7, p7, g7, m7, rp7, l7⟩ := one_step e room 265 (addR .rdi .r12) cB7 u6 rp6 l6 (c6.text h) c6.rsp rfl rfl
    (u6.regs.set .rdi (nv ((dOf m a).nodeAddr fn))) u6.mem
    (by rw [addR, addRR_step u6 l6, c6.r12, g6, Regs.get_set_same, nodeAddr_mul, nodeAddr_eq])
    (by rw [addR, addRR_step u6 l6]) (by rw [addR, addRR_step u6 l6]) (by rw [addR, addRR_step u6 l6]; exact l6)
  rw [addR, accessOf_binRegReg] at p7
  have c7 := c6.set l7 .rdi _ (by simp [comRegs]) g7 m7
  -- 8: the leaf
  have r10' : u7.regs.get .r10 = nv stp := by
    rw [g7, Regs.get_set_ne _ _ _ _ (by decide), g6, Regs.get_set_ne _ _ _ _ (by decide), g5,
      Regs.get_set_ne _ _ _ _ (by decide), g4, Regs.get_set_ne _ _ _ _ (by decide), g3,
      Regs.get_set_ne _ _ _ _ (by decide), g2, Regs.get_set_ne _ _ _ _ (by decide), g1,
      Regs.get_set_ne _ _ _ _ (by decide), r10]
  obtain ⟨tr8, u8, p8, g8, m8, rp8, l8⟩ := one_step e room 268 (movR .rsi .r10) cB8 u7 rp7 l7 (c7.text h) c7.rsp rfl rfl
    (u7.regs.set .rsi (nv stp)) u7.mem (by rw [movR, movReg_step u7 l7, r10'])
    (by rw [movR, movReg_step u7 l7]) (by rw [movR, movReg_step u7 l7]) (by rw [movR, movReg_step u7 l7]; exact l7)
  rw [movR, accessOf_movReg] at p8
  have c8 := c7.set l8 .rsi _ (by simp [comRegs]) g8 m8
  -- 9: the progressive test
  set ch := (nodeRec (dOf m a) i).chunks with hch
  have hcl : ch < 2 ^ 64 := u64_lt _ _
  have r14_8 : u8.regs.get .r14 = nv ((dOf m a).nodeAddr i) := by
    rw [g8, Regs.get_set_ne _ _ _ _ (by decide), g7, Regs.get_set_ne _ _ _ _ (by decide), g6,
      Regs.get_set_ne _ _ _ _ (by decide), g5, Regs.get_set_ne _ _ _ _ (by decide), g4,
      Regs.get_set_ne _ _ _ _ (by decide), g3, Regs.get_set_ne _ _ _ _ (by decide), g2,
      Regs.get_set_ne _ _ _ _ (by decide), g1, Regs.get_set_ne _ _ _ _ (by decide), r14]
  have rdc : u8.mem.readSize .q (u8.regs.get .r14 + 0x38) = nv ch := by
    rw [r14_8, ofNat_add_lit, m8, m7, m6, m5, m4, m3, m2, m1]
    have := h.node_u64 c.keep i hi 56 (by omega)
    rw [← nodeAddr_eq] at this
    exact this
  obtain ⟨tr9, t9, p9, g9, m9, l9, r9⟩ := flag_jump' e room v 271 cmpCh .ne 0x7b 2 cB9 401 (by decide)
    (by decide +kernel) u8 rp8 l8 (c8.text h) c8.rsp rfl rfl _ _ (cmpMI_step u8 l8 .r14 0x38 0xffffffffffffffff 5)
  rw [cmpCh, acc_cmpMI, r14_8, ofNat_add_lit] at p9
  rw [ne_sub, rdc, nv_eq_spine ch hcl] at r9
  have c9 := c8.frame (t := t9) l9 (fun g _ => by rw [g9]) m9
  have rdi9 : t9.regs.get .rdi = nv ((dOf m a).nodeAddr (fieldRec (dOf m a) (el + stp)).node) := by
    rw [g9, g8, Regs.get_set_ne _ _ _ _ (by decide), g7, Regs.get_set_same]
  have oth9 : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → t9.regs.get g = u.regs.get g := by
    intro g ha hd hs
    rw [g9, g8, Regs.get_set_ne _ _ _ _ (Ne.symm hs), g7, Regs.get_set_ne _ _ _ _ (Ne.symm hd), g6,
      Regs.get_set_ne _ _ _ _ (Ne.symm hd), g5, Regs.get_set_ne _ _ _ _ (Ne.symm hd), g4,
      Regs.get_set_ne _ _ _ _ (Ne.symm ha), g3, Regs.get_set_ne _ _ _ _ (Ne.symm ha), g2,
      Regs.get_set_ne _ _ _ _ (Ne.symm ha), g1, Regs.get_set_ne _ _ _ _ (Ne.symm ha)]
  have mem9 : t9.mem = u.mem := by rw [m9, m8, m7, m6, m5, m4, m3, m2, m1]
  by_cases hsp : ch = chunksSpine
  swap
  · have hsp' : ¬ ch = chunksSpine := hsp
    simp only [hsp', decide_false, Bool.not_false, if_true] at r9
    refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6 ++ tr7 ++ tr8 ++ tr9, t9, ?_, c9, rdi9, ?_, oth9, mem9, r9⟩
    · have := ((((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8).append p9)
      simpa [rd, fieldAddr_eq, hsp'] using this
    · rw [g9, g8, Regs.get_set_same, if_neg hsp']
  simp only [hsp, decide_true, Bool.not_true, Bool.false_eq_true, if_false] at r9
  -- 10: the layout position of the field
  have rax8 : u8.regs.get .rax = nv ((dOf m a).fieldAddr (el + stp)) := by
    rw [g8, Regs.get_set_ne _ _ _ _ (by decide), g7, Regs.get_set_ne _ _ _ _ (by decide), g6,
      Regs.get_set_ne _ _ _ _ (by decide), g5, Regs.get_set_ne _ _ _ _ (by decide), g4, Regs.get_set_same]
  have rdfl : t9.mem.readSize .q (t9.regs.get .rax + 0x18) = nv (fieldRec (dOf m a) (el + stp)).flags := by
    rw [g9, rax8, ofNat_add_lit, m9, m8, m7, m6, m5, m4, m3, m2, m1]
    have := h.fieldOff_u64 c.keep (el + stp) hf 24 (by omega)
    rw [← fieldAddr_eq] at this
    exact this
  have hfl : (fieldRec (dOf m a) (el + stp)).flags < 2 ^ 64 := u64_lt _ _
  obtain ⟨tr10, u10, p10, g10, m10, rp10, l10⟩ := one_step e room 278 ldFl cB10 t9 r9 l9 (c9.text h) c9.rsp rfl rfl
    (t9.regs.set .rsi (nv (fieldRec (dOf m a) (el + stp)).flags)) t9.mem
    (by rw [ldFl, ld, movLoad_step t9 l9, rdfl])
    (by rw [ldFl, ld, movLoad_step t9 l9]) (by rw [ldFl, ld, movLoad_step t9 l9])
    (by rw [ldFl, ld, movLoad_step t9 l9]; exact l9)
  rw [ldFl, ld, accessOf_load, g9, rax8, ofNat_add_lit] at p10
  have c10 := c9.set l10 .rsi _ (by simp [comRegs]) g10 m10
  have nz8 : (8 : BitVec 8).toNat % 64 ≠ 0 := by decide
  obtain ⟨tr11, u11, p11, g11, m11, rp11, l11⟩ := one_step e room 282 (shrI .rsi 8) cB11 u10 rp10 l10 (c10.text h) c10.rsp
    rfl rfl (u10.regs.set .rsi (nv ((fieldRec (dOf m a) (el + stp)).flags / 2 ^ 8))) u10.mem
    (by rw [shrI, shrI_step u10 l10 _ _ _ nz8, g10, Regs.get_set_same, shr8 _ hfl])
    (by rw [shrI, shrI_step u10 l10 _ _ _ nz8]) (by rw [shrI, shrI_step u10 l10 _ _ _ nz8])
    (by rw [shrI, shrI_step u10 l10 _ _ _ nz8]; exact l10)
  rw [shrI, acc_shift] at p11
  have c11 := c10.set l11 .rsi _ (by simp [comRegs]) g11 m11
  obtain ⟨tr12, t12, p12, g12, m12, l12, r12⟩ := jmp' e room v 286 0x71 2 cB12 401 (by decide) (by decide +kernel)
    u11 rp11 l11 (c11.text h) c11.rsp
  refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6 ++ tr7 ++ tr8 ++ tr9 ++ tr10 ++ tr11 ++ tr12, t12, ?_,
    c11.frame l12 (fun g _ => by rw [g12]) m12, ?_, ?_, ?_, ?_, r12⟩
  · have := (((((((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8).append p9).append
      p10).append p11).append p12
    simpa [rd, fieldAddr_eq, hsp] using this
  · rw [g12, g11, Regs.get_set_ne _ _ _ _ (by decide), g10, Regs.get_set_ne _ _ _ _ (by decide), rdi9]
  · rw [g12, g11, Regs.get_set_same, if_pos hsp]
  · intro g ha hd hs
    rw [g12, g11, Regs.get_set_ne _ _ _ _ (Ne.symm hs), g10, Regs.get_set_ne _ _ _ _ (Ne.symm hs), oth9 g ha hd hs]
  · rw [m12, m11, m10, mem9]

end

end Ssz.X86_64.ssz_get_generalized_index
