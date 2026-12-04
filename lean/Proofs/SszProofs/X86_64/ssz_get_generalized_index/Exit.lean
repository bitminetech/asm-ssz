import SszProofs.X86_64.ssz_get_generalized_index.Spine
import SszProofs.X86_64.ssz_hash_pair.Post

/-! Label 53 (the next step, offset 488), label 90 (the 64-bit limit and the index store), the
refusal codes (labels 81 to 86), and LEAVE. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

theorem e_l (j c : Nat) (d : Val) (hj : (j, c, d) ∈ [(640, 0x12, 0x21), (647, 0x13, 0x1a), (654, 0x14, 0x13),
    (661, 0x15, 0xc), (668, 0x16, 5)]) : listed gi j [movD .rax (BitVec.ofNat 64 c) 5] = true ∧
    listed gi (j + 5) [jm d 2] = true ∧
    BitVec.ofNat 64 (gi.offset + (j + 5)) + BitVec.ofNat 64 2 + d = BitVec.ofNat 64 (gi.offset + 680) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
  rcases hj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem e86_l : listed gi 675 [movD .rax (BitVec.ofNat 64 0x17) 5] = true := by decide +kernel
theorem fin_l : listed gi 621 [⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x10}) (.imm 0), 6⟩, jc .ne 0x2e 2] = true :=
  by decide +kernel
def ldG : Instr := ld .rdx .rsp 0 4
def stG : Instr := st .rdx .r8 0 3
def xorA : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
theorem ok1 : listed gi 629 [ldG] = true := by decide +kernel
theorem ok2 : listed gi 633 [stG] = true := by decide +kernel
theorem ok3 : listed gi 636 [xorA] = true := by decide +kernel
theorem ok4 : listed gi 638 [jm 0x28 2] = true := by decide +kernel

theorem movD_lit (c : Nat) (hc : c < 2 ^ 32) :
    (BitVec.ofNat 64 c &&& Size.d.mask &&& Size.d.mask : Val) = nv c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show Size.d.mask.toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Label 53 (offset 488): the next type and the next step, back to label 1. -/
theorem seg_nxt {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 488) (hk : k + 1 < 2 ^ 64) :
    ∃ tr t, Piece e u t tr [] 3 ∧ Com e m a (k + 1) t ∧ t.rip = pcAt e.link 74 ∧
      t.regs.get .r14 = u.regs.get .rdi ∧ (∀ g, g ≠ .r14 → g ≠ .rbp → t.regs.get g = u.regs.get g) ∧
      t.mem = u.mem := by
  have room := h.room.1
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e room 488 movTI nx1 u pc c.live (c.text h) c.rsp rfl rfl
    (u.regs.set .r14 (u.regs.get .rdi)) u.mem (by rw [movTI, movR, movReg_step u c.live])
    (by rw [movTI, movR, movReg_step u c.live]) (by rw [movTI, movR, movReg_step u c.live])
    (by rw [movTI, movR, movReg_step u c.live]; exact c.live)
  rw [movTI, movR, accessOf_movReg] at p1
  have c1 := c.set l1 .r14 _ (by simp [comRegs]) g1 m1
  obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e room 491 incB nx2 u1 rp1 l1 (c1.text h) c1.rsp rfl rfl
    (u1.regs.set .rbp (nv (k + 1))) u1.mem
    (by rw [incB, inc_step u1 l1, c1.rbp]; unfold nv; rw [BitVec.ofNat_add])
    (by rw [incB, inc_step u1 l1]) (by rw [incB, inc_step u1 l1]) (by rw [incB, inc_step u1 l1]; exact l1)
  rw [incB, acc_inc] at p2
  have c2 : Com e m a (k + 1) u2 := by
    have r : ∀ g ∈ [GPR.rsp, .rbx, .r15, .r12, .r13], u2.regs.get g = u1.regs.get g := by
      intro g hg; rw [g2, Regs.get_set_ne _ _ _ _ (by simp at hg; rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide)]
    exact ⟨l2, (r .rsp (by simp)).trans c1.rsp, m2 ▸ c1.keep, m2 ▸ c1.slot, (r .rbx (by simp)).trans c1.rbx,
      by rw [g2, Regs.get_set_same], (r .r15 (by simp)).trans c1.r15, (r .r12 (by simp)).trans c1.r12,
      (r .r13 (by simp)).trans c1.r13⟩
  obtain ⟨tr3, t3, p3, g3, m3, l3, r3⟩ := jmp' e room h.adm.valid 494 0xfffffffffffffe57 5 nx3 74 (by decide)
    (by decide +kernel) u2 rp2 l2 (c2.text h) c2.rsp
  refine ⟨tr1 ++ tr2 ++ tr3, t3, by simpa using (p1.append p2).append p3, c2.frame l3 (fun g _ => by rw [g3]) m3, r3,
    by rw [g3, g2, Regs.get_set_ne _ _ _ _ (by decide), g1, Regs.get_set_same], ?_, by rw [m3, m2, m1]⟩
  intro g h14 hbp
  rw [g3, g2, Regs.get_set_ne _ _ _ _ (Ne.symm hbp), g1, Regs.get_set_ne _ _ _ _ (Ne.symm h14)]

/-- Labels 81 to 85: a refusal code in RAX, then label 99. -/
theorem seg_err {k : Nat} {u : Cpu} (c : Com e m a k u) (j code : Nat) (d : Val)
    (hj : (j, code, d) ∈ [(640, 0x12, 0x21), (647, 0x13, 0x1a), (654, 0x14, 0x13), (661, 0x15, 0xc), (668, 0x16, 5)])
    (pc : u.rip = pcAt e.link j) :
    ∃ tr t, Piece e u t tr [] 2 ∧ Com e m a k t ∧ t.rip = pcAt e.link 680 ∧ t.regs.get .rax = nv code ∧
      t.mem = u.mem := by
  have room := h.room.1
  obtain ⟨l1, l2, tg⟩ := e_l j code d hj
  have hc : code < 2 ^ 32 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
    rcases hj with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
  obtain ⟨tr1, u1, p1, g1, m1, rp1, ll1⟩ := one_step e room j _ l1 u pc c.live (c.text h) c.rsp rfl rfl
    (u.regs.set .rax (nv code)) u.mem (by rw [movD, movImmD_step u c.live, movD_lit code hc])
    (by rw [movD, movImmD_step u c.live]) (by rw [movD, movImmD_step u c.live]) (by rw [movD, movImmD_step u c.live]; exact c.live)
  rw [movD, acc_movImmD] at p1
  have c1 := c.set ll1 .rax _ (by simp [comRegs]) g1 m1
  obtain ⟨tr2, t2, p2, g2, m2, ll2, r2⟩ := jmp' e room h.adm.valid (j + 5) d 2 l2 680 (by decide) tg u1 rp1 ll1
    (c1.text h) c1.rsp
  exact ⟨tr1 ++ tr2, t2, by simpa using p1.append p2, c1.frame ll2 (fun g _ => by rw [g2]) m2, r2,
    by rw [g2, g1, Regs.get_set_same], by rw [m2, m1]⟩

/-- Label 86: the code 23 in RAX, then label 99. -/
theorem seg_e86 {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 675) :
    ∃ tr t, Piece e u t tr [] 1 ∧ Com e m a k t ∧ t.rip = pcAt e.link 680 ∧ t.regs.get .rax = nv 0x17 ∧
      t.mem = u.mem := by
  have room := h.room.1
  obtain ⟨tr1, u1, p1, g1, m1, rp1, ll1⟩ := one_step e room 675 _ e86_l u pc c.live (c.text h) c.rsp rfl rfl
    (u.regs.set .rax (nv 0x17)) u.mem (by rw [movD, movImmD_step u c.live, movD_lit 0x17 (by decide)])
    (by rw [movD, movImmD_step u c.live]) (by rw [movD, movImmD_step u c.live]) (by rw [movD, movImmD_step u c.live]; exact c.live)
  rw [movD, acc_movImmD] at p1
  exact ⟨tr1, u1, p1, c.set ll1 .rax _ (by simp [comRegs]) g1 m1, rp1, by rw [g1, Regs.get_set_same], m1⟩

/-- Label 90 (offset 621): an overflow goes to label 86. -/
theorem seg_fin {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 621) (o : Bool)
    (flag : u.mem.readSize .q (nv (sp e + 16)) = nv (if o then 1 else 0)) :
    ∃ tr t, Piece e u t tr [rd (sp e + 16)] 2 ∧ t.regs = u.regs ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.rip = (if o then pcAt e.link 675 else pcAt e.link 629) := by
  have room := h.room.1
  obtain ⟨tr, t, p, g, mm, l, r⟩ := flag_jump' e room h.adm.valid 621 _ .ne 0x2e 2 fin_l 675 (by decide)
    (by decide +kernel) u pc c.live (c.text h) c.rsp rfl rfl _ _ (cmpMI_step u c.live .rsp 0x10 0 6)
  have a16 : nv (sp e) + 0x10 = nv (sp e + 16) := sp_add e 16
  rw [acc_cmpMI, c.rsp, a16] at p
  refine ⟨tr, t, by simpa [rd] using p, g, mm, l, ?_⟩
  rw [r, ne_sub, c.rsp, a16, flag]
  cases o <;> simp <;> rfl

/-- Offset 629: store the index to `gindex`, status 0, then label 99. -/
theorem seg_ok {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 629) (idx : Nat)
    (r8 : u.regs.get .r8 = nv idx) :
    ∃ tr t, Piece e u t tr [rd (sp e), wr a.gindex] 4 ∧ t.ms = none ∧ t.rip = pcAt e.link 680 ∧
      t.regs.get .rsp = nv (sp e) ∧ t.regs.get .rax = nv 0 ∧ t.mem = u.mem.writeSize .q (nv a.gindex) (nv idx) := by
  have room := h.room.1
  have a0 : u.regs.get .rsp + 0 = nv (sp e) := by rw [c.rsp, add0]
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e room 629 ldG ok1 u pc c.live (c.text h) c.rsp rfl rfl
    (u.regs.set .rdx (nv a.gindex)) u.mem (by rw [ldG, ld, movLoad_step u c.live, a0, c.slot])
    (by rw [ldG, ld, movLoad_step u c.live]) (by rw [ldG, ld, movLoad_step u c.live])
    (by rw [ldG, ld, movLoad_step u c.live]; exact c.live)
  rw [ldG, ld, accessOf_load, a0] at p1
  have c1 := c.set l1 .rdx _ (by simp [comRegs]) g1 m1
  have rdx1 : u1.regs.get .rdx + 0 = nv a.gindex := by rw [g1, Regs.get_set_same, add0]
  have r81 : u1.regs.get .r8 = nv idx := by rw [g1, Regs.get_set_ne _ _ _ _ (by decide), r8]
  obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e room 633 stG ok2 u1 rp1 l1 (c1.text h) c1.rsp rfl rfl
    u1.regs (u1.mem.writeSize .q (nv a.gindex) (nv idx)) (by rw [stG, st, movStore_step u1 l1])
    (by rw [stG, st, movStore_step u1 l1, rdx1, r81]) (by rw [stG, st, movStore_step u1 l1])
    (by rw [stG, st, movStore_step u1 l1]; exact l1)
  rw [stG, st, accessOf_store, rdx1] at p2
  have gb := h.gbuf
  have text2 : TextLoaded e.link u2.mem := by
    rw [m2]
    apply (textLoaded_store _).mpr (c1.text h)
    apply textApart_nat _ _ gb.2
    intro p lo hi
    exact h.adm.dataApart p ⟨lo, hi⟩
  obtain ⟨tr3, u3, p3, g3, m3, rp3, l3⟩ := one_step e room 636 xorA ok3 u2 rp2 l2 text2 (by rw [g2]; exact c1.rsp)
    rfl rfl (u2.regs.set .rax 0) u2.mem (by rw [xorA, zeroEax_step u2 l2]) (by rw [xorA, zeroEax_step u2 l2])
    (by rw [xorA, zeroEax_step u2 l2]) (by rw [xorA, zeroEax_step u2 l2]; exact l2)
  rw [xorA, accessOf_binRegReg] at p3
  obtain ⟨tr4, t4, p4, g4, m4, l4, r4⟩ := jmp' e room h.adm.valid 638 0x28 2 ok4 680 (by decide) (by decide +kernel)
    u3 rp3 l3 (by rw [m3]; exact text2) (by rw [g3, Regs.get_set_ne _ _ _ _ (by decide), g2]; exact c1.rsp)
  refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4, t4, by simpa [rd, wr] using ((p1.append p2).append p3).append p4, l4, r4,
    by rw [g4, g3, Regs.get_set_ne _ _ _ _ (by decide), g2]; exact c1.rsp,
    by rw [g4, g3, Regs.get_set_same]; rfl, by rw [m4, m3, m2, m1]⟩

/-- The six pops of LEAVE read these slots. -/
def leaveAcc (x : Nat) : List DataAccess :=
  [rd (x + 40), rd (x + 48), rd (x + 56), rd (x + 64), rd (x + 72), rd (x + 80)]

/-- LEAVE from label 99 and `ret`. -/
theorem seg_tail {t : Cpu} (live : t.ms = none) (pc : t.rip = pcAt e.link 680) (rsp : t.regs.get .rsp = nv (sp e))
    (text : TextLoaded e.link t.mem)
    (slots : ∀ p : Val, (e.cpu.regs.get .rsp).toNat - 48 ≤ p.toNat → p.toNat < (e.cpu.regs.get .rsp).toNat + 8 →
      t.mem.read p = (pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu).read p) :
    ∃ tr w, Piece e t w tr (leaveAcc (sp e)) 7 ∧ w.ms = none ∧ w.rip = pcAt e.link 694 ∧
      w.regs.get .rsp = e.cpu.regs.get .rsp ∧ w.mem = t.mem ∧ w.regs.get .rax = t.regs.get .rax ∧
      TextLoaded e.link w.mem ∧
      X86.step retI w = {w with
        regs := w.regs.set .rsp (e.cpu.regs.get .rsp + 8), rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)} ∧
      (∀ g ∈ calleeSaved, w.regs.get g = e.cpu.regs.get g) := by
  have room := h.room
  have rl := (e.cpu.regs.get .rsp).isLt
  have R : e.cpu.regs.get .rsp = nv (sp e + 88) := by
    apply BitVec.eq_of_toNat_eq; rw [nv_toNat (by simp only [sp]; omega)]; simp only [sp]; omega
  obtain ⟨lw, pw, rw', w15, w14, w13, w12, wbp, wbx, gw, mw⟩ := leave_final t live 0x28 4
  obtain ⟨tr, run, eq⟩ := block_run e.link 680 (leaveCode 0x28 4) leave_listed t pc (leave_straight t live 0x28 4 e.link text)
  have rsp_w : (runBlock (leaveCode 0x28 4) t).regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [rw', rsp, R]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (0x28 : Val).toNat = 40 from rfl, show (48 : Val).toNat = 48 from rfl]
    simp only [sp]; omega
  have sl (k : Nat) (hk : k ≤ 5) : slot t 0x28 k =
      (pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu).readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 48 + 8 * k)) := by
    unfold slot
    rw [rsp, ofNat_add_lit, ← BitVec.ofNat_add, show sp e + 40 + 8 * k = (e.cpu.regs.get .rsp).toNat - 48 + 8 * k by
      simp only [sp]; omega]
    apply load_congr
    intro j hj
    rw [← BitVec.ofNat_add]
    exact slots _ (by rw [nv_toNat (by omega)]; omega) (by rw [nv_toNat (by omega)]; omega)
  have rge : 48 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  obtain ⟨s15, s14, s13, s12, sbp, sbx⟩ := Ssz.X86_64.ssz_hash_pair.pushMem_slot e.cpu.mem (e.cpu.regs.get .rsp) e.cpu rge
  have ra : (runBlock (leaveCode 0x28 4) t).mem.readSize .q (e.cpu.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [mw]
    apply load_congr
    intro j hj
    rw [slots _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      pushMem_outside _ _ _ rge _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
  have dep : ∀ x : Nat, sp e ≤ x → x ≤ sp e + 88 → (e.cpu.regs.get .rsp + 8 - nv x).toNat ≤ 96 := by
    intro x lo hi
    rw [BitVec.toNat_sub, BitVec.toNat_add, nv_toNat (by simp only [sp] at hi; omega), show (8 : Val).toNat = 8 from rfl]
    simp only [sp] at *; omega
  refine ⟨tr, _, ⟨run, ?_, ?_, ?_, ?_⟩, lw, ?_, rsp_w, mw, ?_, by rw [mw]; exact text, ?_, ?_⟩
  · rw [eq, leave_access t live, rsp]
    simp only [ofNat_add_lit, leaveAcc, rd]
  · rw [← List.length_map (f := Prod.snd), eq]; rfl
  · intro x hx
    apply leave_plain 0x28 4
    rw [← eq]; exact List.mem_map_of_mem hx
  · intro x hx
    rw [eq] at hx
    have := leave_rsp t live 0x28 4
    have hm := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [this, rsp] at hm
    simp only [ofNat_add_lit, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0]
    all_goals exact dep _ (by omega) (by omega)
  · rw [pw, pc, pc_next]
  · exact gw .rax (by simp)
  · rw [retI, ret_step _ lw 1 (by rw [rsp_w, ra]; exact h.adm.returnCanonical), rsp_w, ra]
  · intro g hg
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [wbx, sl 5 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 5 = (e.cpu.regs.get .rsp).toNat - 8 by omega, sbx]
    · rw [wbp, sl 4 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 4 = (e.cpu.regs.get .rsp).toNat - 16 by omega, sbp]
    · rw [w12, sl 3 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 3 = (e.cpu.regs.get .rsp).toNat - 24 by omega, s12]
    · rw [w13, sl 2 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 2 = (e.cpu.regs.get .rsp).toNat - 32 by omega, s13]
    · rw [w14, sl 1 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 1 = (e.cpu.regs.get .rsp).toNat - 40 by omega, s14]
    · rw [w15, sl 0 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 0 = (e.cpu.regs.get .rsp).toNat - 48 by omega, s15]

end

end Ssz.X86_64.ssz_get_generalized_index
