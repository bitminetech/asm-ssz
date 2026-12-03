import SszProofs.X86_64.ssz_get_generalized_index.Position

/-! A container step (offsets 206 to 243): the field bound, the field's node, then
label 50. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Offset 206: a position at or past the field count goes to label 84. -/
theorem seg_contA {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 206) (stp len : Nat)
    (hs : stp < 2 ^ 64) (hl : len < 2 ^ 64) (r10 : u.regs.get .r10 = nv stp) (rax : u.regs.get .rax = nv len) :
    ∃ tr t, Piece e u t tr [] 2 ∧ t.regs = u.regs ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.rip = (if len ≤ stp then pcAt e.link 481 else pcAt e.link 215) := by
  have room := h.room.1
  obtain ⟨tr, t, p, g, mm, l, r⟩ := flag_jump' e room h.adm.valid 206 (cmpR .r10 .rax) .ae 0x10a 6 contA_l 481
    (by decide) (by decide +kernel) u pc c.live (c.text h) c.rsp rfl rfl _ _ (cmpRegReg_step u c.live .r10 .rax 3)
  have acc : accessOf (cmpR .r10 .rax) u = [] := by
    simp [accessOf, cmpR, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  rw [acc] at p
  refine ⟨tr, t, p, g, mm, l, ?_⟩
  rw [r, ae_sub, r10, rax, nv_toNat hs, nv_toNat hl]
  by_cases hc : len ≤ stp <;> simp [hc, cmpR]

/-- Offset 215: the field's node and the leaf, then label 50. -/
theorem seg_contB {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 215) (i : Nat)
    (hi : i < (dOf m a).nodesCount) (r14 : u.regs.get .r14 = nv ((dOf m a).nodeAddr i)) (stp : Nat)
    (r10 : u.regs.get .r10 = nv stp) (hf : (nodeRec (dOf m a) i).element + stp < (dOf m a).fieldsCount) :
    ∃ tr t, Piece e u t tr [rd ((dOf m a).nodeAddr i + 16),
        rd ((dOf m a).fieldAddr ((nodeRec (dOf m a) i).element + stp))] 9 ∧ Com e m a k t ∧
      t.regs.get .rdi = nv ((dOf m a).nodeAddr (fieldRec (dOf m a) ((nodeRec (dOf m a) i).element + stp)).node) ∧
      t.regs.get .rsi = nv stp ∧
      (∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → t.regs.get g = u.regs.get g) ∧ t.mem = u.mem ∧
      t.rip = pcAt e.link 350 := by
  have room := h.room.1
  have v := h.adm.valid
  set el := (nodeRec (dOf m a) i).element with hel
  set fn := (fieldRec (dOf m a) (el + stp)).node with hfn
  -- 1: element
  have rd1 : u.mem.readSize .q (u.regs.get .r14 + 0x10) = nv el := by
    rw [r14, ofNat_add_lit]
    have := h.node_u64 c.keep i hi 16 (by omega)
    rw [← nodeAddr_eq] at this; exact this
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e room 215 ldEl cB1 u pc c.live (c.text h) c.rsp rfl rfl
    (u.regs.set .rax (nv el)) u.mem (by rw [ldEl, ld, movLoad_step u c.live, rd1])
    (by rw [ldEl, ld, movLoad_step u c.live]) (by rw [ldEl, ld, movLoad_step u c.live])
    (by rw [ldEl, ld, movLoad_step u c.live]; exact c.live)
  rw [ldEl, ld, accessOf_load, r14, ofNat_add_lit] at p1
  have c1 := c.set l1 .rax _ (by simp [comRegs]) g1 m1
  -- 2: add the position
  obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e room 219 (addR .rax .r10) cB2 u1 rp1 l1 (c1.text h) c1.rsp rfl rfl
    (u1.regs.set .rax (nv el + nv stp)) u1.mem
    (by rw [addR, addRR_step u1 l1, g1, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide), r10])
    (by rw [addR, addRR_step u1 l1]) (by rw [addR, addRR_step u1 l1]) (by rw [addR, addRR_step u1 l1]; exact l1)
  rw [addR, accessOf_binRegReg] at p2
  have c2 := c1.set l2 .rax _ (by simp [comRegs]) g2 m2
  -- 3: shift by 5
  have nz5 : (5 : BitVec 8).toNat % 64 ≠ 0 := by decide
  obtain ⟨tr3, u3, p3, g3, m3, rp3, l3⟩ := one_step e room 222 shl5 cB3 u2 rp2 l2 (c2.text h) c2.rsp rfl rfl
    (u2.regs.set .rax ((nv el + nv stp) <<< ((5 : BitVec 8).toNat % 64))) u2.mem
    (by rw [shl5, shlI_step u2 l2 _ _ _ nz5, g2, Regs.get_set_same])
    (by rw [shl5, shlI_step u2 l2 _ _ _ nz5]) (by rw [shl5, shlI_step u2 l2 _ _ _ nz5])
    (by rw [shl5, shlI_step u2 l2 _ _ _ nz5]; exact l2)
  rw [shl5, acc_shift] at p3
  have c3 := c2.set l3 .rax _ (by simp [comRegs]) g3 m3
  -- 4: add the field base
  obtain ⟨tr4, u4, p4, g4, m4, rp4, l4⟩ := one_step e room 226 (addR .rax .r13) cB4 u3 rp3 l3 (c3.text h) c3.rsp rfl rfl
    (u3.regs.set .rax (nv ((dOf m a).fieldAddr (el + stp)))) u3.mem
    (by rw [addR, addRR_step u3 l3, c3.r13, g3, Regs.get_set_same, fieldAddr_shl, fieldAddr_eq])
    (by rw [addR, addRR_step u3 l3]) (by rw [addR, addRR_step u3 l3]) (by rw [addR, addRR_step u3 l3]; exact l3)
  rw [addR, accessOf_binRegReg] at p4
  have c4 := c3.set l4 .rax _ (by simp [comRegs]) g4 m4
  -- 5: the field's node number
  have rd5 : u4.mem.readSize .q (u4.regs.get .rax + 0) = nv fn := by
    rw [g4, Regs.get_set_same, add0, m4, m3, m2, m1, fieldAddr_eq]
    exact h.field_u64 c.keep _ hf
  obtain ⟨tr5, u5, p5, g5, m5, rp5, l5⟩ := one_step e room 229 ldF cB5 u4 rp4 l4 (c4.text h) c4.rsp rfl rfl
    (u4.regs.set .rdi (nv fn)) u4.mem (by rw [ldF, ld, movLoad_step u4 l4, rd5])
    (by rw [ldF, ld, movLoad_step u4 l4]) (by rw [ldF, ld, movLoad_step u4 l4])
    (by rw [ldF, ld, movLoad_step u4 l4]; exact l4)
  rw [ldF, ld, accessOf_load, g4, Regs.get_set_same, add0] at p5
  have c5 := c4.set l5 .rdi _ (by simp [comRegs]) g5 m5
  -- 6: times 72
  obtain ⟨tr6, u6, p6, g6, m6, rp6, l6⟩ := one_step e room 232 (imul72 .rdi) cB6 u5 rp5 l5 (c5.text h) c5.rsp rfl rfl
    (u5.regs.set .rdi (nv fn * 0x48)) u5.mem
    (by rw [imul72, imulRI_step u5 l5, imul_eq, g5, Regs.get_set_same])
    (by rw [imul72, imulRI_step u5 l5]) (by rw [imul72, imulRI_step u5 l5]) (by rw [imul72, imulRI_step u5 l5]; exact l5)
  rw [imul72, acc_imulRI] at p6
  have c6 := c5.set l6 .rdi _ (by simp [comRegs]) g6 m6
  -- 7: plus the node base
  obtain ⟨tr7, u7, p7, g7, m7, rp7, l7⟩ := one_step e room 236 (addR .rdi .r12) cB7 u6 rp6 l6 (c6.text h) c6.rsp rfl rfl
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
  obtain ⟨tr8, u8, p8, g8, m8, rp8, l8⟩ := one_step e room 239 (movR .rsi .r10) cB8 u7 rp7 l7 (c7.text h) c7.rsp rfl rfl
    (u7.regs.set .rsi (nv stp)) u7.mem (by rw [movR, movReg_step u7 l7, r10'])
    (by rw [movR, movReg_step u7 l7]) (by rw [movR, movReg_step u7 l7]) (by rw [movR, movReg_step u7 l7]; exact l7)
  rw [movR, accessOf_movReg] at p8
  have c8 := c7.set l8 .rsi _ (by simp [comRegs]) g8 m8
  obtain ⟨tr9, t9, p9, g9, m9, l9, r9⟩ := jmp' e room v 242 0x6a 2 cB9 350 (by decide) (by decide +kernel)
    u8 rp8 l8 (c8.text h) c8.rsp
  refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6 ++ tr7 ++ tr8 ++ tr9, t9, ?_, c8.frame l9 (fun g _ => by rw [g9]) m9,
    ?_, ?_, ?_, ?_, r9⟩
  · have := (((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8).append p9
    simpa [rd, fieldAddr_eq] using this
  · rw [g9, g8, Regs.get_set_ne _ _ _ _ (by decide), g7, Regs.get_set_same]
  · rw [g9, g8, Regs.get_set_same]
  · intro g ha hd hs
    rw [g9, g8, Regs.get_set_ne _ _ _ _ (Ne.symm hs), g7, Regs.get_set_ne _ _ _ _ (Ne.symm hd), g6,
      Regs.get_set_ne _ _ _ _ (Ne.symm hd), g5, Regs.get_set_ne _ _ _ _ (Ne.symm hd), g4,
      Regs.get_set_ne _ _ _ _ (Ne.symm ha), g3, Regs.get_set_ne _ _ _ _ (Ne.symm ha), g2,
      Regs.get_set_ne _ _ _ _ (Ne.symm ha), g1, Regs.get_set_ne _ _ _ _ (Ne.symm ha)]
  · rw [m9, m8, m7, m6, m5, m4, m3, m2, m1]

end

end Ssz.X86_64.ssz_get_generalized_index
