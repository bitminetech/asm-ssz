import SszProofs.X86_64.ssz_get_generalized_index.Leaf

/-! Labels 50 to 53 (offsets 350 to 440): the list shift, the shift by the tree
depth with the overflow check, the next type and the next step. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

theorem setcc_val (x : Val) (z : Bool) :
    ((x &&& ~~~Size.b.mask ||| (if z = false then 1#64 else 0#64) &&& Size.b.mask) &&& Size.b.mask &&& Size.b.mask
      &&& Size.d.mask) = nv (if z = false then 1 else 0) := by
  have ad0 : x &&& (0 : Val) = 0 := by simp
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc x, BitVec.not_and_self, ad0]
  cases z <;> decide
theorem subD (d : Nat) (hd : d ≤ 64) :
    Flags.subResult .d (nv 64 &&& Size.d.mask) (nv d &&& Size.d.mask) &&& Size.d.mask = nv (64 - d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Flags.subResult, Value.trunc, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat,
    show Size.d.mask.toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega
theorem movRRd_val (d : Nat) (hd : d < 2 ^ 32) : (nv d &&& Size.d.mask &&& Size.d.mask) = nv d := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show Size.d.mask.toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega
theorem shl_nv (x n : Nat) : nv x <<< n = nv ((x <<< n) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
theorem or_nv (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : nv x ||| nv y = nv (x ||| y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, nv_toNat hx, nv_toNat hy, nv_toNat (Nat.or_lt_two_pow hx hy)]

theorem or_nz (o z : Bool) :
    nv (if o then 1 else 0) ||| nv (if z = false then 1 else 0) = nv (if (o || !z) then 1 else 0) := by
  cases o <;> cases z <;> decide

def setneI : Instr := ⟨.setcc .ne (.reg .rax), 3⟩
def movzI : Instr := ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩
def subD_I : Instr := ⟨.bin .sub .d (.reg .rcx) (.reg .r11), 3⟩
def shrClI : Instr := ⟨.shift .shr .q (.reg .rax) .cl, 3⟩
def movCD : Instr := ⟨.mov .d (.reg .rcx) (.reg .r11), 3⟩
def shlClI : Instr := ⟨.shift .shl .q (.reg .r8) .cl, 3⟩
def orRS : Instr := ⟨.bin .or .q (.reg .r8) (.reg .rsi), 3⟩
def shl1I : Instr := ⟨.shift .shl .q (.reg .r8) (.imm8 1), 3⟩
def ldDep : Instr := ld .r11 .rsp 8 5
def movTI : Instr := movR .r14 .rdi
def incB : Instr := ⟨.un .inc .q (.reg .rbp), 3⟩
theorem lA_l : listed gi 350 lstA = true := lstA_listed
theorem lB_l : listed gi 356 lstB = true := lstB_listed
theorem lC_l : listed gi 362 lstC = true := lstC_listed
theorem lD1 : listed gi 368 [movR .rax .r8] = true := by decide +kernel
theorem lD2 : listed gi 371 [shrI .rax 0x3f] = true := by decide +kernel
theorem lD3 : listed gi 375 [orF] = true := by decide +kernel
theorem lD4 : listed gi 380 [shl1I] = true := by decide +kernel
theorem dA1 : listed gi 383 [ldDep] = true := by decide +kernel
theorem dA2 : listed gi 388 [testR .r11, jc .e 0x25 2] = true := by decide +kernel
theorem dB1 : listed gi 393 [movD .rcx 0x40 5] = true := by decide +kernel
theorem dB2 : listed gi 398 [subD_I] = true := by decide +kernel
theorem dB3 : listed gi 401 [movR .rax .r8] = true := by decide +kernel
theorem dB4 : listed gi 404 [shrClI] = true := by decide +kernel
theorem dB5 : listed gi 407 [testR .rax] = true := by decide +kernel
theorem dB6 : listed gi 410 [setneI] = true := by decide +kernel
theorem dB7 : listed gi 413 [movzI] = true := by decide +kernel
theorem dB8 : listed gi 416 [orF] = true := by decide +kernel
theorem dB9 : listed gi 421 [movCD] = true := by decide +kernel
theorem dB10 : listed gi 424 [shlClI] = true := by decide +kernel
theorem dB11 : listed gi 427 [orRS] = true := by decide +kernel
theorem nx1 : listed gi 430 [movTI] = true := by decide +kernel
theorem nx2 : listed gi 433 [incB] = true := by decide +kernel
theorem nx3 : listed gi 436 [jm 0xfffffffffffffe91 5] = true := by decide +kernel

/-- `one_step` that also keeps the flags. -/
theorem one_stepF (e : Env) (room : 88 ≤ (e.cpu.regs.get .rsp).toNat) (j : Nat) (i : Instr) (ok : listed gi j [i] = true)
    (u : Cpu) (pc : u.rip = pcAt e.link j) (live : u.ms = none) (text : TextLoaded e.link u.mem)
    (rsp : u.regs.get .rsp = nv (sp e)) (r : Crypto.X86_64.isReturn i = false) (cl : isCall i = false)
    (R : Regs) (M : Mem) (F : Flags) (hregs : (X86.step i u).regs = R) (hmem : (X86.step i u).mem = M)
    (hf : (X86.step i u).flags = F)
    (hrip : (X86.step i u).rip = u.rip + BitVec.ofNat 64 i.len) (hms : (X86.step i u).ms = none) :
    ∃ tr u1, Piece e u u1 tr (accessOf i u) 1 ∧ u1.regs = R ∧ u1.mem = M ∧ u1.rip = pcAt e.link (j + i.len) ∧
      u1.ms = none ∧ u1.flags = F := by
  obtain ⟨tr, p⟩ := jump_piece e room j i ok u pc live text r cl rsp
  exact ⟨tr, _, p, hregs, hmem, by rw [hrip, pc, pc_next], hms, hf⟩

def lsN (kind : Nat) : Nat := if kind = 8 then 2 else if kind = 4 then 4 else 6

theorem isL (x : Nat) : isListKind x = (decide (x = 4) || decide (x = 6) || decide (x = 8)) := by
  by_cases h1 : x = 4 <;> by_cases h2 : x = 6 <;> by_cases h3 : x = 8 <;>
    simp_all [isListKind, kindByteList, kindBitList, kindList]

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Label 50 (offset 350): a list kind goes to label 51, others to label 52. -/
theorem seg_lst {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 350) (kind : Nat)
    (r11 : u.regs.get .r11 = nv kind) (hk : kind < 2 ^ 64) :
    ∃ tr t, Piece e u t tr [] (lsN kind) ∧ t.regs = u.regs ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.rip = (if isListKind kind then pcAt e.link 368 else pcAt e.link 383) := by
  have room := h.room.1
  have v := h.adm.valid
  have accI : ∀ (x : Cpu) (w : Val), accessOf (cmpI .r11 w) x = [] := by
    intro x w; simp [accessOf, cmpI, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  obtain ⟨tr1, t1, p1, g1, m1, l1, r1⟩ := flag_jump' e room v 350 (cmpI .r11 8) .e 0xc 2 lA_l 368 (by decide)
    (by decide +kernel) u pc c.live (c.text h) c.rsp rfl rfl _ _ (cmpRegImm_step u c.live .r11 8 4)
  rw [accI] at p1
  rw [e_sub, r11, show (8 : Val) = nv 8 from rfl, nv_eq_lit kind 8 hk (by decide)] at r1
  by_cases h8 : kind = 8
  · refine ⟨tr1, t1, by simpa [lsN, h8] using p1, g1, m1, l1, by rw [r1, isL]; simp [h8]⟩
  have c1 := c.frame (t := t1) l1 (fun g _ => by rw [g1]) m1
  simp only [h8, decide_false, Bool.false_eq_true, if_false] at r1
  obtain ⟨tr2, t2, p2, g2, m2, l2, r2⟩ := flag_jump' e room v 356 (cmpI .r11 4) .e 6 2 lB_l 368 (by decide)
    (by decide +kernel) t1 r1 l1 (c1.text h) c1.rsp rfl rfl _ _ (cmpRegImm_step t1 l1 .r11 4 4)
  rw [accI] at p2
  rw [e_sub, g1, r11, show (4 : Val) = nv 4 from rfl, nv_eq_lit kind 4 hk (by decide)] at r2
  by_cases h4 : kind = 4
  · refine ⟨tr1 ++ tr2, t2, by simpa [lsN, h8, h4] using p1.append p2, by rw [g2, g1], by rw [m2, m1], l2, ?_⟩
    rw [r2, isL]; simp [h4]
  have c2 := c1.frame (t := t2) l2 (fun g _ => by rw [g2]) m2
  simp only [h4, decide_false, Bool.false_eq_true, if_false] at r2
  obtain ⟨tr3, t3, p3, g3, m3, l3, r3⟩ := flag_jump' e room v 362 (cmpI .r11 6) .ne 0xf 2 lC_l 383 (by decide)
    (by decide +kernel) t2 r2 l2 (c2.text h) c2.rsp rfl rfl _ _ (cmpRegImm_step t2 l2 .r11 6 4)
  rw [accI] at p3
  rw [ne_sub, g2, g1, r11, show (6 : Val) = nv 6 from rfl, nv_eq_lit kind 6 hk (by decide)] at r3
  refine ⟨tr1 ++ tr2 ++ tr3, t3, by simpa [lsN, h8, h4] using (p1.append p2).append p3, by rw [g3, g2, g1],
    by rw [m3, m2, m1], l3, ?_⟩
  rw [r3, isL]
  by_cases h6 : kind = 6 <;> simp [h4, h6, h8, cmpI]

/-- Label 51 (offset 368): the index shifts left by one; its top bit goes to the overflow word. -/
theorem seg_lstD {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 368) (idx : Nat) (o : Bool)
    (hi : idx < 2 ^ 64) (r8 : u.regs.get .r8 = nv idx)
    (flag : u.mem.readSize .q (nv (sp e + 16)) = nv (if o then 1 else 0)) :
    ∃ tr t, Piece e u t tr [rd (sp e + 16), wr (sp e + 16)] 4 ∧ Com e m a k t ∧ t.rip = pcAt e.link 383 ∧
      t.regs.get .r8 = nv (idx * 2 % 2 ^ 64) ∧
      (∀ g, g ≠ .rax → g ≠ .r8 → t.regs.get g = u.regs.get g) ∧
      t.mem = u.mem.writeSize .q (nv (sp e + 16)) (nv (if (o || decide (2 ^ 63 ≤ idx)) then 1 else 0)) := by
  have room := h.room.1
  have nz : (0x3f : BitVec 8).toNat % 64 ≠ 0 := by decide
  have nz1 : (1 : BitVec 8).toNat % 64 ≠ 0 := by decide
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e room 368 (movR .rax .r8) lD1 u pc c.live (c.text h) c.rsp rfl rfl
    (u.regs.set .rax (nv idx)) u.mem (by rw [movR, movReg_step u c.live, r8])
    (by rw [movR, movReg_step u c.live]) (by rw [movR, movReg_step u c.live]) (by rw [movR, movReg_step u c.live]; exact c.live)
  rw [movR, accessOf_movReg] at p1
  have c1 := c.set l1 .rax _ (by simp [comRegs]) g1 m1
  obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e room 371 (shrI .rax 0x3f) lD2 u1 rp1 l1 (c1.text h) c1.rsp rfl rfl
    (u1.regs.set .rax (nv (if 2 ^ 63 ≤ idx then 1 else 0))) u1.mem
    (by rw [shrI, shrI_step u1 l1 _ _ _ nz, g1, Regs.get_set_same, shr63 idx hi])
    (by rw [shrI, shrI_step u1 l1 _ _ _ nz]) (by rw [shrI, shrI_step u1 l1 _ _ _ nz])
    (by rw [shrI, shrI_step u1 l1 _ _ _ nz]; exact l1)
  rw [shrI, acc_shift] at p2
  have c2 := c1.set l2 .rax _ (by simp [comRegs]) g2 m2
  have a16 : u2.regs.get .rsp + 0x10 = nv (sp e + 16) := by rw [c2.rsp]; exact sp_add e 16
  have fl2 : u2.mem.readSize .q (nv (sp e + 16)) = nv (if o then 1 else 0) := by rw [m2, m1, flag]
  obtain ⟨tr3, u3, p3, g3, m3, rp3, l3⟩ := one_step e room 375 orF lD3 u2 rp2 l2 (c2.text h) c2.rsp rfl rfl
    u2.regs (u2.mem.writeSize .q (nv (sp e + 16)) (nv (if (o || decide (2 ^ 63 ≤ idx)) then 1 else 0)))
    (by rw [orF, orMR_step u2 l2]) (by rw [orF, orMR_step u2 l2, a16, fl2, g2, Regs.get_set_same, orP])
    (by rw [orF, orMR_step u2 l2]) (by rw [orF, orMR_step u2 l2]; exact l2)
  rw [orF, acc_orMR, a16] at p3
  have c3 := c2.store h l3 (fun g _ => by rw [g3]) 16 (by omega) _ m3
  obtain ⟨tr4, u4, p4, g4, m4, rp4, l4⟩ := one_step e room 380 shl1I lD4 u3 rp3 l3 (c3.text h) c3.rsp rfl rfl
    (u3.regs.set .r8 (nv (idx * 2 % 2 ^ 64))) u3.mem
    (by rw [shl1I, shlI_step u3 l3 _ _ _ nz1, g3, g2, Regs.get_set_ne _ _ _ _ (by decide), g1,
      Regs.get_set_ne _ _ _ _ (by decide), r8, shl1])
    (by rw [shl1I, shlI_step u3 l3 _ _ _ nz1]) (by rw [shl1I, shlI_step u3 l3 _ _ _ nz1])
    (by rw [shl1I, shlI_step u3 l3 _ _ _ nz1]; exact l3)
  rw [shl1I, acc_shift] at p4
  refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4, u4, by simpa [rd, wr] using ((p1.append p2).append p3).append p4,
    c3.set l4 .r8 _ (by simp [comRegs]) g4 m4, rp4, by rw [g4, Regs.get_set_same], ?_, by rw [m4, m3, m2, m1]⟩
  intro g ha h8
  rw [g4, Regs.get_set_ne _ _ _ _ (Ne.symm h8), g3, g2, Regs.get_set_ne _ _ _ _ (Ne.symm ha), g1,
    Regs.get_set_ne _ _ _ _ (Ne.symm ha)]

/-- Label 52 (offset 383): a depth of 0 goes to label 53. -/
theorem seg_depA {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 383) (d : Nat)
    (hd : d < 2 ^ 64) (dep : u.mem.readSize .q (nv (sp e + 8)) = nv d) :
    ∃ tr t, Piece e u t tr [rd (sp e + 8)] 3 ∧ t.regs = u.regs.set .r11 (nv d) ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.rip = (if d = 0 then pcAt e.link 430 else pcAt e.link 393) := by
  have room := h.room.1
  have a8 : u.regs.get .rsp + 8 = nv (sp e + 8) := by rw [c.rsp]; exact sp_add e 8
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e room 383 ldDep dA1 u pc c.live (c.text h) c.rsp rfl rfl
    (u.regs.set .r11 (nv d)) u.mem (by rw [ldDep, ld, movLoad_step u c.live, a8, dep])
    (by rw [ldDep, ld, movLoad_step u c.live]) (by rw [ldDep, ld, movLoad_step u c.live])
    (by rw [ldDep, ld, movLoad_step u c.live]; exact c.live)
  rw [ldDep, ld, accessOf_load, a8] at p1
  have c1 := c.set l1 .r11 _ (by simp [comRegs]) g1 m1
  obtain ⟨tr2, t2, p2, g2, m2, l2, r2⟩ := flag_jump' e room h.adm.valid 388 (testR .r11) .e 0x25 2 dA2 430 (by decide)
    (by decide +kernel) u1 rp1 l1 (c1.text h) c1.rsp rfl rfl _ _ (testRR_step u1 l1 .r11 3)
  have acc : accessOf (testR .r11) u1 = [] := by
    simp [accessOf, testR, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  rw [acc] at p2
  refine ⟨tr1 ++ tr2, t2, by simpa [rd] using p1.append p2, by rw [g2, g1], by rw [m2, m1], l2, ?_⟩
  rw [r2, e_logic, g1, Regs.get_set_same]
  have : decide (nv d = 0) = decide (d = 0) := by
    rw [show (0 : Val) = nv 0 from rfl, nv_eq_lit d 0 hd (by decide)]
  rw [this]
  by_cases h0 : d = 0 <;> simp [h0, testR]

/-- Offset 393: the overflow check and the shift by the depth `d` (1 to 64), then label 53. -/
theorem seg_depB {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 393) (d idx leaf : Nat) (o : Bool)
    (hd1 : 1 ≤ d) (hd : d ≤ 64) (hi : idx < 2 ^ 64) (hl : leaf < 2 ^ 64) (r11 : u.regs.get .r11 = nv d)
    (r8 : u.regs.get .r8 = nv idx) (rsi : u.regs.get .rsi = nv leaf)
    (flag : u.mem.readSize .q (nv (sp e + 16)) = nv (if o then 1 else 0)) :
    ∃ tr t, Piece e u t tr [rd (sp e + 16), wr (sp e + 16)] 11 ∧ Com e m a k t ∧ t.rip = pcAt e.link 430 ∧
      t.regs.get .r8 = nv ((idx <<< (d % 64)) % 2 ^ 64 ||| leaf) ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r8 → t.regs.get g = u.regs.get g) ∧
      t.mem = u.mem.writeSize .q (nv (sp e + 16)) (nv (if (o || decide (idx >>> (64 - d) ≠ 0)) then 1 else 0)) := by
  have room := h.room.1
  have live := c.live
  -- 1
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e room 393 (movD .rcx 0x40 5) dB1 u pc live (c.text h) c.rsp rfl rfl
    (u.regs.set .rcx (nv 64)) u.mem
    (by rw [movD, movImmD_step u live, show ((0x40 : Val) &&& Size.d.mask &&& Size.d.mask) = nv 64 by decide])
    (by rw [movD, movImmD_step u live]) (by rw [movD, movImmD_step u live]) (by rw [movD, movImmD_step u live]; exact live)
  rw [movD, acc_movImmD] at p1
  have c1 := c.set l1 .rcx _ (by simp [comRegs]) g1 m1
  -- 2
  have r11_1 : u1.regs.get .r11 = nv d := by rw [g1, Regs.get_set_ne _ _ _ _ (by decide), r11]
  obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e room 398 subD_I dB2 u1 rp1 l1 (c1.text h) c1.rsp rfl rfl
    (u1.regs.set .rcx (nv (64 - d))) u1.mem
    (by rw [subD_I, subRRd_step u1 l1, r11_1, g1, Regs.get_set_same, subD d hd])
    (by rw [subD_I, subRRd_step u1 l1]) (by rw [subD_I, subRRd_step u1 l1]) (by rw [subD_I, subRRd_step u1 l1]; exact l1)
  have acc2 : accessOf subD_I u1 = [] := by simp [accessOf, subD_I, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  rw [acc2] at p2
  have c2 := c1.set l2 .rcx _ (by simp [comRegs]) g2 m2
  -- 3
  have r8_2 : u2.regs.get .r8 = nv idx := by
    rw [g2, Regs.get_set_ne _ _ _ _ (by decide), g1, Regs.get_set_ne _ _ _ _ (by decide), r8]
  obtain ⟨tr3, u3, p3, g3, m3, rp3, l3⟩ := one_step e room 401 (movR .rax .r8) dB3 u2 rp2 l2 (c2.text h) c2.rsp rfl rfl
    (u2.regs.set .rax (nv idx)) u2.mem (by rw [movR, movReg_step u2 l2, r8_2])
    (by rw [movR, movReg_step u2 l2]) (by rw [movR, movReg_step u2 l2]) (by rw [movR, movReg_step u2 l2]; exact l2)
  rw [movR, accessOf_movReg] at p3
  have c3 := c2.set l3 .rax _ (by simp [comRegs]) g3 m3
  -- 4
  have cl3 : clCount u3 = 64 - d := by
    rw [clCount_eq, g3, Regs.get_set_ne _ _ _ _ (by decide), g2, Regs.get_set_same, nv_toNat (by omega)]; omega
  have shv : nv idx >>> (64 - d) = nv (idx >>> (64 - d)) := by
    rw [shr_nv _ _ hi, Nat.shiftRight_eq_div_pow]
  obtain ⟨tr4, u4, p4, g4, m4, rp4, l4⟩ := one_step e room 404 shrClI dB4 u3 rp3 l3 (c3.text h) c3.rsp rfl rfl
    (u3.regs.set .rax (nv (idx >>> (64 - d)))) u3.mem
    (by rw [shrClI, shrCl_step u3 l3, cl3, g3, Regs.get_set_same, shv])
    (by rw [shrClI, shrCl_step u3 l3]) (by rw [shrClI, shrCl_step u3 l3]) (by rw [shrClI, shrCl_step u3 l3]; exact l3)
  rw [shrClI, acc_shift] at p4
  have c4 := c3.set l4 .rax _ (by simp [comRegs]) g4 m4
  -- 5
  have ts := testRR_step u4 l4 .rax 3
  obtain ⟨tr5, u5, p5, g5, m5, rp5, l5, f5⟩ := one_stepF e room 407 (testR .rax) dB5 u4 rp4 l4 (c4.text h) c4.rsp rfl rfl
    u4.regs u4.mem _ (by rw [testR, ts]) (by rw [testR, ts]) (by rw [testR, ts]) (by rw [testR, ts]) (by rw [testR, ts]; exact l4)
  have acc5 : accessOf (testR .rax) u4 = [] := by
    simp [accessOf, testR, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  rw [acc5] at p5
  have c5 := c4.frame l5 (fun g _ => by rw [g5]) m5
  have zf5 : u5.flags.zf = decide (idx >>> (64 - d) = 0) := by
    rw [f5, logic_zf, g4, Regs.get_set_same, show (0 : Val) = nv 0 from rfl,
      nv_eq_lit _ 0 (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi) (by decide)]
  -- 6, 7
  have sn := setne_step u5 l5 3
  obtain ⟨tr6, u6, p6, g6, m6, rp6, l6⟩ := one_step e room 410 setneI dB6 u5 rp5 l5 (c5.text h) c5.rsp rfl rfl
    _ u5.mem (by rw [setneI, sn]) (by rw [setneI, sn]) (by rw [setneI, sn]) (by rw [setneI, sn]; exact l5)
  rw [setneI, acc_setne] at p6
  have c6 := c5.set l6 .rax _ (by simp [comRegs]) g6 m6
  have mz := movzbl_step u6 l6 3
  obtain ⟨tr7, u7, p7, g7, m7, rp7, l7⟩ := one_step e room 413 movzI dB7 u6 rp6 l6 (c6.text h) c6.rsp rfl rfl
    (u6.regs.set .rax (nv (if decide (idx >>> (64 - d) = 0) = false then 1 else 0))) u6.mem
    (by rw [movzI, mz, g6, Regs.get_set_same, ← zf5, setcc_val])
    (by rw [movzI, mz]) (by rw [movzI, mz]) (by rw [movzI, mz]; exact l6)
  rw [movzI, acc_movzbl] at p7
  have c7 := c6.set l7 .rax _ (by simp [comRegs]) g7 m7
  -- 8
  have a16 : u7.regs.get .rsp + 0x10 = nv (sp e + 16) := by rw [c7.rsp]; exact sp_add e 16
  have fl7 : u7.mem.readSize .q (nv (sp e + 16)) = nv (if o then 1 else 0) := by
    rw [m7, m6, m5, m4, m3, m2, m1, flag]
  have ov : (o || !decide (idx >>> (64 - d) = 0)) = (o || decide (idx >>> (64 - d) ≠ 0)) := by
    by_cases hz : idx >>> (64 - d) = 0 <;> simp [hz]
  obtain ⟨tr8, u8, p8, g8, m8, rp8, l8⟩ := one_step e room 416 orF dB8 u7 rp7 l7 (c7.text h) c7.rsp rfl rfl
    u7.regs (u7.mem.writeSize .q (nv (sp e + 16)) (nv (if (o || decide (idx >>> (64 - d) ≠ 0)) then 1 else 0)))
    (by rw [orF, orMR_step u7 l7]) (by rw [orF, orMR_step u7 l7, a16, fl7, g7, Regs.get_set_same, or_nz, ov])
    (by rw [orF, orMR_step u7 l7]) (by rw [orF, orMR_step u7 l7]; exact l7)
  rw [orF, acc_orMR, a16] at p8
  have c8 := c7.store h l8 (fun g _ => by rw [g8]) 16 (by omega) _ m8
  -- 9
  have r11_8 : u8.regs.get .r11 = nv d := by
    rw [g8, g7, Regs.get_set_ne _ _ _ _ (by decide), g6, Regs.get_set_ne _ _ _ _ (by decide), g5, g4,
      Regs.get_set_ne _ _ _ _ (by decide), g3, Regs.get_set_ne _ _ _ _ (by decide), g2,
      Regs.get_set_ne _ _ _ _ (by decide), r11_1]
  obtain ⟨tr9, u9, p9, g9, m9, rp9, l9⟩ := one_step e room 421 movCD dB9 u8 rp8 l8 (c8.text h) c8.rsp rfl rfl
    (u8.regs.set .rcx (nv d)) u8.mem (by rw [movCD, movRRd_step u8 l8, r11_8, movRRd_val d (by omega)])
    (by rw [movCD, movRRd_step u8 l8]) (by rw [movCD, movRRd_step u8 l8]) (by rw [movCD, movRRd_step u8 l8]; exact l8)
  rw [movCD, acc_movRRd] at p9
  have c9 := c8.set l9 .rcx _ (by simp [comRegs]) g9 m9
  -- 10
  have cl9 : clCount u9 = d % 64 := by
    rw [clCount_eq, g9, Regs.get_set_same, nv_toNat (by omega)]
  have r8_9 : u9.regs.get .r8 = nv idx := by
    rw [g9, Regs.get_set_ne _ _ _ _ (by decide), g8, g7, Regs.get_set_ne _ _ _ _ (by decide), g6,
      Regs.get_set_ne _ _ _ _ (by decide), g5, g4, Regs.get_set_ne _ _ _ _ (by decide), g3,
      Regs.get_set_ne _ _ _ _ (by decide), r8_2]
  obtain ⟨tr10, u10, p10, g10, m10, rp10, l10⟩ := one_step e room 424 shlClI dB10 u9 rp9 l9 (c9.text h) c9.rsp rfl rfl
    (u9.regs.set .r8 (nv ((idx <<< (d % 64)) % 2 ^ 64))) u9.mem
    (by rw [shlClI, shlCl_step u9 l9, cl9, r8_9, shl_nv])
    (by rw [shlClI, shlCl_step u9 l9]) (by rw [shlClI, shlCl_step u9 l9]) (by rw [shlClI, shlCl_step u9 l9]; exact l9)
  rw [shlClI, acc_shift] at p10
  have c10 := c9.set l10 .r8 _ (by simp [comRegs]) g10 m10
  -- 11
  have rsi10 : u10.regs.get .rsi = nv leaf := by
    rw [g10, Regs.get_set_ne _ _ _ _ (by decide), g9, Regs.get_set_ne _ _ _ _ (by decide), g8, g7,
      Regs.get_set_ne _ _ _ _ (by decide), g6, Regs.get_set_ne _ _ _ _ (by decide), g5, g4,
      Regs.get_set_ne _ _ _ _ (by decide), g3, Regs.get_set_ne _ _ _ _ (by decide), g2,
      Regs.get_set_ne _ _ _ _ (by decide), g1, Regs.get_set_ne _ _ _ _ (by decide), rsi]
  have orr := orRR_step u10 l10 .r8 .rsi 3
  obtain ⟨tr11, u11, p11, g11, m11, rp11, l11⟩ := one_step e room 427 orRS dB11 u10 rp10 l10 (c10.text h) c10.rsp rfl rfl
    (u10.regs.set .r8 (nv ((idx <<< (d % 64)) % 2 ^ 64 ||| leaf))) u10.mem
    (by rw [orRS, orr, rsi10, g10, Regs.get_set_same, or_nv _ _ (Nat.mod_lt _ (by decide)) hl])
    (by rw [orRS, orr]) (by rw [orRS, orr]) (by rw [orRS, orr]; exact l10)
  rw [orRS, accessOf_binRegReg] at p11
  refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6 ++ tr7 ++ tr8 ++ tr9 ++ tr10 ++ tr11, u11, ?_,
    c10.set l11 .r8 _ (by simp [comRegs]) g11 m11, rp11, by rw [g11, Regs.get_set_same], ?_,
    by rw [m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1]⟩
  · have := (((((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8).append p9).append
      p10).append p11
    simpa [rd, wr] using this
  · intro g ha hc h8
    rw [g11, Regs.get_set_ne _ _ _ _ (Ne.symm h8), g10, Regs.get_set_ne _ _ _ _ (Ne.symm h8), g9,
      Regs.get_set_ne _ _ _ _ (Ne.symm hc), g8, g7, Regs.get_set_ne _ _ _ _ (Ne.symm ha), g6,
      Regs.get_set_ne _ _ _ _ (Ne.symm ha), g5, g4, Regs.get_set_ne _ _ _ _ (Ne.symm ha), g3,
      Regs.get_set_ne _ _ _ _ (Ne.symm ha), g2, Regs.get_set_ne _ _ _ _ (Ne.symm hc), g1,
      Regs.get_set_ne _ _ _ _ (Ne.symm hc)]

end

end Ssz.X86_64.ssz_get_generalized_index
