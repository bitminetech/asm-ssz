import SszProofs.X86_64.ssz_child_level.Ref

/-! The fixed mode path of `ssz_child_level`: offsets 0x22 to 0x49 and the jump to label 9. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem sp0 : SP e + 0 = nv ((e.cpu.regs.get .rsp).toNat - 88) := by simp [SP]
theorem sp8 : SP e + 8 = nv ((e.cpu.regs.get .rsp).toNat - 88 + 8) := h.sp_add 8 (by decide)
theorem sp16 : SP e + 0x10 = nv ((e.cpu.regs.get .rsp).toNat - 88 + 16) := h.sp_add 0x10 (by decide)

/-- The three slot stores at `SP` keep `Keep0` and `Saved`. -/
theorem slot_stores (M : Mem) (k0 : Keep0 e M) (sv : Saved e M) (v0 v8 v16 : Val) :
    let M' := ((M.writeSize .q (SP e + 0) v0).writeSize .q (SP e + 8) v8).writeSize .q (SP e + 0x10) v16
    Keep0 e M' ∧ Saved e M' ∧
      u64At M'.read ((e.cpu.regs.get .rsp).toNat - 88) = v0.toNat ∧
      u64At M'.read ((e.cpu.regs.get .rsp).toNat - 88 + 8) = v8.toNat ∧
      u64At M'.read ((e.cpu.regs.get .rsp).toNat - 88 + 16) = v16.toNat ∧
      ∀ B, B + 8 ≤ 2 ^ 64 → (B + 8 ≤ (e.cpu.regs.get .rsp).toNat - 88 ∨ (e.cpu.regs.get .rsp).toNat - 64 ≤ B) →
        u64At M'.read B = u64At M.read B := by
  have r := h.room
  intro M'
  simp only [M', h.sp0, h.sp8, h.sp16]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.keep0_store (h.keep0_store (h.keep0_store k0 _ (by omega) (by omega) _) _ (by omega) (by omega) _) _
      (by omega) (by omega) _
  · exact h.saved_store (h.saved_store (h.saved_store sv _ (by omega) (by omega) _) _ (by omega) (by omega) _) _
      (by omega) (by omega) _
  · rw [u64_store_other _ _ _ (by omega) (by omega) (by omega), u64_store_other _ _ _ (by omega) (by omega) (by omega),
      u64_store_same _ _ (by omega)]
  · rw [u64_store_other _ _ _ (by omega) (by omega) (by omega), u64_store_same _ _ (by omega)]
  · rw [u64_store_same _ _ (by omega)]
  · intro B hB ap
    rw [u64_store_other _ _ _ (by omega) hB (by omega), u64_store_other _ _ _ (by omega) hB (by omega),
      u64_store_other _ _ _ (by omega) hB (by omega)]

/-- A u64 of `level` lies off the stack. -/
theorem level_out (d : Nat) (hd : d + 8 ≤ 96) :
    a.level + d + 8 ≤ (e.cpu.regs.get .rsp).toNat - 88 ∨ (e.cpu.regs.get .rsp).toNat - 64 ≤ a.level + d := by
  have lf := h.levelFits
  have r := h.room
  by_contra hc
  have q := h.level_not_stack (nv (max (a.level + d) ((e.cpu.regs.get .rsp).toNat - 88)))
    ⟨by rw [toNat_ofNat_lt (by omega)]; omega, by rw [toNat_ofNat_lt (by omega)]; omega⟩
  apply q
  rw [h.stack_iff, toNat_ofNat_lt (by omega)]; omega

/-- The safety of a load of a field of `level` at offset `d`. -/
theorem level_safe (d : Val) (hd : d.toNat + 8 ≤ 96) (j : Nat) (hj : j < 8) :
    Allowed m a false (nv a.level + d + BitVec.ofNat 64 j) := by
  have lf := h.levelFits
  simp only [Allowed, Bool.false_eq_true, if_false]
  left
  rw [nv_add, ← BitVec.ofNat_add]
  exact Or.inr (Or.inl (by rw [Nat.add_assoc]; exact h.within_level _ (by omega)))

theorem fixed (hm : (L m a).mode = modeFixed) {u0 : Cpu} (hd : Head e m a u0) (mem0 : u0.mem = M1 e)
    (pc0 : u0.rip = pcAt e.link 0x22) (ne0 : Cc.ne.eval u0.flags = !decide (nv (L m a).mode = 1)) :
    ∃ tr u, Piece e m a u0 u tr 9 ∧ Ready e m a u := by
  have r := h.room
  have lf := h.levelFits
  have valid := h.adm.valid
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  have k0 : Keep0 e u0.mem := by rw [mem0]; exact h.keep0_M1
  have t0 : TextLoaded e.link u0.mem := h.keep_text (keep_of0 k0)
  have hne : Cc.ne.eval u0.flags = false := by rw [ne0, hm]; rfl
  have p1 := jcc_piece_fall e m a 0x22 .ne 0x2a 2 l34 u0 pc0 hd.live t0 hne (by rw [hd.rsp]; exact dsp)
  set u1 : Cpu := {u0 with rip := pcAt e.link (0x22 + 2)} with hu1
  have pc1 : u1.rip = pcAt e.link 0x24 := rfl
  have l1 : u1.ms = none := hd.live
  obtain ⟨l2, rip2, regs2, mem2, df2⟩ := fix_facts u1 l1
  have safe : SafeAcc e m a (accessList (observe u1 fixB)) := by
    rw [fix_access u1 l1]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    have r12 : u1.regs.get .r12 = nv a.level := hd.r12
    have rsp : u1.regs.get .rsp = SP e := hd.rsp
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢ <;> (try rw [r12]) <;> (try rw [rsp])
    all_goals first
      | exact Or.inr (Or.inr (h.level_safe _ (by decide) j hj))
      | exact Or.inl (h.stack_sp _ (by decide) j hj)
  obtain ⟨tr2, p2⟩ := block_piece e m a 0x24 fixB l_fix u1 pc1
    (fix_straight u1 l1 e.link t0 (fun d hdm => by
      rw [show u1.regs.get .rsp = SP e from hd.rsp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
      rcases hdm with rfl | rfl | rfl <;> exact h.text_sp _ (by decide)))
    (plain_of fixB (by decide)) safe (fun x hx => by
      rw [fix_rsp u1 l1 x hx, show u1.regs.get .rsp = SP e from hd.rsp]; exact dsp)
  set u2 := runBlock fixB u1 with hu2
  -- the slot address
  have rA : u1.mem.readSize .q (u1.regs.get .r12 + 0x20) = nv (L m a).c := by
    rw [show u1.regs.get .r12 = nv a.level from hd.r12, h.level_u64 k0 0x20 (by decide)]; rfl
  have rB : u1.mem.readSize .q (u1.regs.get .r12 + 0x18) = nv (L m a).b := by
    rw [show u1.regs.get .r12 = nv a.level from hd.r12, h.level_u64 k0 0x18 (by decide)]; rfl
  have nw := (MerkleWalkBounds.ChildLevel.child_nowrap m a h.entry).1 hm
  have P : fixP u1 = nv ((L m a).b + idx m a * (L m a).c) := by
    unfold fixP
    rw [rA, rB, show u1.regs.get .r13 = nv (idx m a) from hd.r13]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt nw]
    have := (MerkleWalkBounds.levelAt_lt m a.level)
    have hb : (L m a).b < 2 ^ 64 := u64_lt m (a.level + 24)
    have hc : (L m a).c < 2 ^ 64 := u64_lt m (a.level + 32)
    rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (show idx m a < 2 ^ 64 from u64_lt m a.index), Nat.mod_eq_of_lt hb, Nat.mod_add_mod,
      Nat.mul_comm (L m a).c, Nat.add_comm _ (L m a).b]
    exact Nat.mod_eq_of_lt nw
  have cs_eq : cs m a = ((D m a).nodeIndex (L m a).a,
      ⟨(L m a).b + idx m a * (L m a).c, (L m a).b + idx m a * (L m a).c, formPlace⟩) :=
    ChildSlot.childSlot_fixed _ _ _ _ hm
  have cw_eq : cw m a = ((L m a).walkI, (L m a).walkV) := by
    show (childLevel (D m a) m (L m a) (idx m a)).2 = _
    unfold childLevel; rw [if_pos hm]
  have mem2' : u2.mem = ((u1.mem.writeSize .q (SP e + 0) (fixP u1)).writeSize .q (SP e + 8) (fixP u1)).writeSize .q
      (SP e + 0x10) 0 := by rw [mem2, fixM, show u1.regs.get .rsp = SP e from hd.rsp]
  have sv1 : Saved e u1.mem := by
    rw [show u1.mem = M1 e from mem0]; exact h.saved_M1
  obtain ⟨k2, s2, sP, sB, sF, other⟩ := h.slot_stores u1.mem k0 sv1 (fixP u1) (fixP u1) 0
  rw [← mem2'] at k2 s2 sP sB sF other
  have isn := ChildShape.child_isNodeAddr_any m a.desc a.node a.slot (L m a) (idx m a) h.hv h.hL h.hmode h.hk (h.gap_of_ne (by rw [hm]; decide))
  have p3 := jmp_piece e m a 0x49 0xc5 5 l73 0x113 (by decide) (by decide +kernel) {u2 with rip := pcAt e.link 0x49}
    rfl l2 (h.keep_text (keep_of0 k2)) (by
      show (e.cpu.regs.get .rsp + 8 - u2.regs.get .rsp).toNat ≤ 104
      rw [regs2]; simp only [Regs.get_set_ne _ _ _ _ (show GPR.rsi ≠ .rsp by decide),
        Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .rsp by decide)]
      rw [show u1.regs.get .rsp = SP e from hd.rsp]; exact dsp) valid
  have e2 : u2 = {u2 with rip := pcAt e.link 0x49} := by
    rw [show pcAt e.link 0x49 = u2.rip by rw [rip2, pc1, pc_next]]
  rw [← e2] at p3
  have G (g : GPR) (n1 : g ≠ .rsi) (n2 : g ≠ .rax) : u2.regs.get g = u0.regs.get g := by
    rw [regs2, Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]
  refine ⟨_ ++ _ ++ _, _, (p1.append p2).append p3, ⟨l2, ?_, rfl, h.gap_of_ne (by rw [hm]; decide), ?_, ?_, ?_, ?_, ?_, ?_, keep_of0 k2, s2,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · show u2.flags.df = false; rw [df2]; exact hd.df
  · show u2.regs.get .rsp = _; rw [G _ (by decide) (by decide)]; exact hd.rsp
  · show u2.regs.get .rbx = _; rw [G _ (by decide) (by decide)]; exact hd.rbx
  · show u2.regs.get .r14 = _; rw [G _ (by decide) (by decide)]; exact hd.r14
  · show u2.regs.get .rbp = _; rw [G _ (by decide) (by decide)]; exact hd.rbp
  · show u2.regs.get .r15 = _; rw [G _ (by decide) (by decide)]; exact hd.r15
  · simp only
    rw [regs2, Regs.get_set_same, ← mem2, show u1.regs.get .r12 = nv a.level from hd.r12,
      h.level_u64 (k2) 0x10 (by decide)]
    exact congrArg nv (isn.2.2 (Or.inl hm))
  · simp only; rw [sP, P, cs_eq, toNat_ofNat_lt (by omega)]
  · simp only; rw [sB, P, cs_eq, toNat_ofNat_lt (by omega)]
  · simp only; rw [sF, cs_eq]; rfl
  · simp only; rw [other _ (by omega) (h.level_out 64 (by omega)), show u1.mem = M1 e from mem0,
      h.walk_keep0 h.keep0_M1 64 (by omega), cw_eq]; rfl
  · simp only; rw [other _ (by omega) (h.level_out 72 (by omega)), show u1.mem = M1 e from mem0,
      h.walk_keep0 h.keep0_M1 72 (by omega), cw_eq]; rfl

end Setup

end Ssz.X86_64.ssz_child_level
