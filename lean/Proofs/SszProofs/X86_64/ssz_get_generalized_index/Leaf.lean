import SszProofs.X86_64.ssz_get_generalized_index.Container

/-! A position step of a non-container (offsets 244 to 349): the position bound,
the byte and bit leaves, and the leaf of a vector or list, then label 50. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

theorem posD1_listed : listed gi 288 [cmpCh, jc .e 9 2] = true := by decide +kernel
theorem posD2_listed : listed gi 295 [cmpR .r10 .rax, jc .ae 0x16c 6] = true := by decide +kernel
theorem pB1 (j : Nat) (hj : j = 316 ∨ j = 346) : listed gi j [movR .rsi .r10] = true := by
  rcases hj with rfl | rfl <;> decide +kernel
theorem pB2 : listed gi 319 [shrI .rsi 5] = true := by decide +kernel
theorem pB2' : listed gi 349 [shrI .rsi 8] = true := by decide +kernel
theorem pB3 (j : Nat) (hj : j = 323 ∨ j = 353) : listed gi j [movD .r9 1 6] = true := by
  rcases hj with rfl | rfl <;> decide +kernel
theorem pB4 (j : Nat) (hj : j = 329 ∨ j = 359) : listed gi j [movR .rdi .r14] = true := by
  rcases hj with rfl | rfl <;> decide +kernel
theorem pB5 : listed gi 332 [jm 0x43 2] = true := by decide +kernel
theorem pB5' : listed gi 362 [jm 0x25 2] = true := by decide +kernel
def ldE : Instr := ld .rdi .r14 0x10 4
def cmpE : Instr := ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 0}) (.imm 2), 4⟩
def ldS : Instr := ld .rax .rdi 0x18 4
def mulI : Instr := ⟨.muldiv .mul .q (.reg .r10), 3⟩
def shrdI : Instr := ⟨.dshift .shrd .q (.reg .rax) .rdx (.imm8 5), 5⟩
theorem eA1 : listed gi 364 [ldE] = true := by decide +kernel
theorem eA2 : listed gi 368 [imul72 .rdi] = true := by decide +kernel
theorem eA3 : listed gi 372 [addR .rdi .r12] = true := by decide +kernel
theorem eA4 : listed gi 375 [movD .rax 0x20 5] = true := by decide +kernel
theorem eA5 : listed gi 380 [cmpE, jc .a 4 2] = true := by decide +kernel
theorem eB1 : listed gi 386 [ldS] = true := by decide +kernel
theorem eC1 : listed gi 390 [mulI] = true := by decide +kernel
theorem eC2 : listed gi 393 [shrdI] = true := by decide +kernel
theorem eC3 : listed gi 398 [movR .rsi .rax] = true := by decide +kernel

/-- Instructions of the kind dispatch from offset 304. -/
def kdN (kind : Nat) : Nat := if kind = 3 then 2 else if kind = 4 then 4 else if kind = 5 then 6 else 8

theorem movD_val (r : GPR) (v : Nat) (hv : v < 2 ^ 32) :
    (BitVec.ofNat 64 v &&& Size.d.mask &&& Size.d.mask : Val) = nv v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show Size.d.mask.toNat = 2 ^ 32 - 1 from rfl]
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shr_nv (x n : Nat) (hx : x < 2 ^ 64) : nv x >>> n = nv (x / 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, nv_toNat hx, Nat.shiftRight_eq_div_pow, nv_toNat (by
    have := Nat.div_le_self x (2 ^ n); omega)]

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Label 20 (offset 288): a progressive node has no position limit; any other node refuses a
position at or past its length (label 85). -/
theorem seg_posD {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 288) (i : Nat)
    (hi : i < (dOf m a).nodesCount) (r14 : u.regs.get .r14 = nv ((dOf m a).nodeAddr i)) (stp len : Nat)
    (hs : stp < 2 ^ 64) (hl : len < 2 ^ 64) (r10 : u.regs.get .r10 = nv stp) (rax : u.regs.get .rax = nv len) :
    ∃ tr t, Piece e u t tr [rd ((dOf m a).nodeAddr i + 56)] (if (nodeRec (dOf m a) i).chunks = chunksSpine then 2 else 4) ∧
      t.regs = u.regs ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.rip = (if (nodeRec (dOf m a) i).chunks ≠ chunksSpine ∧ len ≤ stp then pcAt e.link 668 else pcAt e.link 304) := by
  have room := h.room.1
  have v := h.adm.valid
  set ch := (nodeRec (dOf m a) i).chunks with hch
  have hcl : ch < 2 ^ 64 := u64_lt _ _
  have rdc : u.mem.readSize .q (u.regs.get .r14 + 0x38) = nv ch := by
    rw [r14, ofNat_add_lit]
    have := h.node_u64 c.keep i hi 56 (by omega)
    rw [← nodeAddr_eq] at this
    exact this
  obtain ⟨tr1, t1, p1, g1, m1, l1, r1⟩ := flag_jump' e room v 288 cmpCh .e 9 2 posD1_listed 304 (by decide)
    (by decide +kernel) u pc c.live (c.text h) c.rsp rfl rfl _ _ (cmpMI_step u c.live .r14 0x38 0xffffffffffffffff 5)
  rw [cmpCh, acc_cmpMI, r14, ofNat_add_lit] at p1
  rw [e_sub, rdc, nv_eq_spine ch hcl] at r1
  by_cases hsp : ch = chunksSpine
  · simp only [hsp, decide_true, if_true] at r1
    refine ⟨tr1, t1, by simpa [hsp, rd] using p1, g1, m1, l1, ?_⟩
    rw [r1, if_neg (fun hh => hh.1 hsp)]
  · have hsp' : ¬ ch = chunksSpine := hsp
    simp only [hsp', decide_false, Bool.false_eq_true, if_false] at r1
    have c1 := c.frame (t := t1) l1 (fun g _ => by rw [g1]) m1
    obtain ⟨tr2, t2, p2, g2, m2, l2, r2⟩ := flag_jump' e room v 295 (cmpR .r10 .rax) .ae 0x16c 6 posD2_listed 668
      (by decide) (by decide +kernel) t1 r1 l1 (c1.text h) c1.rsp rfl rfl _ _ (cmpRegReg_step t1 l1 .r10 .rax 3)
    have acc : accessOf (cmpR .r10 .rax) t1 = [] := by
      simp [accessOf, cmpR, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
    rw [acc] at p2
    refine ⟨tr1 ++ tr2, t2, by simpa [hsp', rd] using p1.append p2, by rw [g2, g1], by rw [m2, m1], l2, ?_⟩
    rw [r2, ae_sub, g1, r10, rax, nv_toNat hs, nv_toNat hl]
    by_cases hc : len ≤ stp <;> simp [hc, hsp', cmpR]

/-- Offsets 304 to 293: bytes go to label 21, bits to label 23, others to label 24. -/
theorem seg_kind {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 304) (kind : Nat)
    (r11 : u.regs.get .r11 = nv kind) (hk : kind < 2 ^ 64) :
    ∃ tr t, Piece e u t tr [] (kdN kind) ∧ t.regs = u.regs ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.rip = (if kind = 3 ∨ kind = 4 then pcAt e.link 316 else if kind = 5 ∨ kind = 6 then pcAt e.link 346
        else pcAt e.link 364) := by
  have room := h.room.1
  have v := h.adm.valid
  have accI : ∀ (x : Cpu) (w : Val), accessOf (cmpI .r11 w) x = [] := by
    intro x w; simp [accessOf, cmpI, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  obtain ⟨tr1, t1, p1, g1, m1, l1, r1⟩ := flag_jump' e room v 304 (cmpI .r11 3) .e 6 2 posE_listed 316 (by decide)
    (by decide +kernel) u pc c.live (c.text h) c.rsp rfl rfl _ _ (cmpRegImm_step u c.live .r11 3 4)
  rw [accI] at p1
  rw [e_sub, r11, show (3 : Val) = nv 3 from rfl, nv_eq_lit kind 3 hk (by decide)] at r1
  by_cases h3 : kind = 3
  · refine ⟨tr1, t1, by simpa [kdN, h3] using p1, g1, m1, l1, by rw [r1]; simp [h3]⟩
  have c1 := c.frame (t := t1) l1 (fun g _ => by rw [g1]) m1
  simp only [h3, decide_false, Bool.false_eq_true, if_false] at r1
  obtain ⟨tr2, t2, p2, g2, m2, l2, r2⟩ := flag_jump' e room v 310 (cmpI .r11 4) .ne 0x12 2 posF_listed 334 (by decide)
    (by decide +kernel) t1 r1 l1 (c1.text h) c1.rsp rfl rfl _ _ (cmpRegImm_step t1 l1 .r11 4 4)
  rw [accI] at p2
  rw [ne_sub, g1, r11, show (4 : Val) = nv 4 from rfl, nv_eq_lit kind 4 hk (by decide)] at r2
  by_cases h4 : kind = 4
  · refine ⟨tr1 ++ tr2, t2, by simpa [kdN, h3, h4] using p1.append p2, by rw [g2, g1], by rw [m2, m1], l2, ?_⟩
    rw [r2]; simp [h4, cmpI]
  have c2 := c1.frame (t := t2) l2 (fun g _ => by rw [g2]) m2
  simp only [h4, decide_false, Bool.not_false, if_true] at r2
  obtain ⟨tr3, t3, p3, g3, m3, l3, r3⟩ := flag_jump' e room v 334 (cmpI .r11 5) .e 6 2 posG_listed 346 (by decide)
    (by decide +kernel) t2 r2 l2 (c2.text h) c2.rsp rfl rfl _ _ (cmpRegImm_step t2 l2 .r11 5 4)
  rw [accI] at p3
  rw [e_sub, g2, g1, r11, show (5 : Val) = nv 5 from rfl, nv_eq_lit kind 5 hk (by decide)] at r3
  by_cases h5 : kind = 5
  · refine ⟨tr1 ++ tr2 ++ tr3, t3, by simpa [kdN, h3, h4, h5] using (p1.append p2).append p3, by rw [g3, g2, g1],
      by rw [m3, m2, m1], l3, ?_⟩
    rw [r3]; simp [h5]
  have c3 := c2.frame (t := t3) l3 (fun g _ => by rw [g3]) m3
  simp only [h5, decide_false, Bool.false_eq_true, if_false] at r3
  obtain ⟨tr4, t4, p4, g4, m4, l4, r4⟩ := flag_jump' e room v 340 (cmpI .r11 6) .ne 0x12 2 posH_listed 364 (by decide)
    (by decide +kernel) t3 r3 l3 (c3.text h) c3.rsp rfl rfl _ _ (cmpRegImm_step t3 l3 .r11 6 4)
  rw [accI] at p4
  rw [ne_sub, g3, g2, g1, r11, show (6 : Val) = nv 6 from rfl, nv_eq_lit kind 6 hk (by decide)] at r4
  refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4, t4, by simpa [kdN, h3, h4, h5] using ((p1.append p2).append p3).append p4,
    by rw [g4, g3, g2, g1], by rw [m4, m3, m2, m1], l4, ?_⟩
  rw [r4]
  by_cases h6 : kind = 6 <;> simp [h3, h4, h5, h6, cmpI]

/-- Labels 21 and 23: a byte leaf (shift 5) or a bit leaf (shift 8), then label 50. -/
theorem seg_packed {k : Nat} {u : Cpu} (c : Com e m a k u) (j : Nat) (sh : BitVec 8) (d : Val)
    (hj : j = 316 ∧ sh = 5 ∧ d = 0x43 ∨ j = 346 ∧ sh = 8 ∧ d = 0x25) (pc : u.rip = pcAt e.link j) (stp : Nat)
    (hs : stp < 2 ^ 64) (r10 : u.regs.get .r10 = nv stp) :
    ∃ tr t, Piece e u t tr [] 5 ∧ Com e m a k t ∧ t.regs.get .rsi = nv (stp / 2 ^ sh.toNat) ∧
      t.regs.get .r9 = nv 1 ∧ t.regs.get .rdi = u.regs.get .r14 ∧
      (∀ g, g ≠ .rsi → g ≠ .r9 → g ≠ .rdi → t.regs.get g = u.regs.get g) ∧ t.mem = u.mem ∧
      t.rip = pcAt e.link 401 := by
  have room := h.room.1
  have v := h.adm.valid
  have hsh : sh.toNat < 64 := by rcases hj with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
  have nz : sh.toNat % 64 ≠ 0 := by rcases hj with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e room j (movR .rsi .r10)
    (pB1 j (by rcases hj with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [h1])) u pc c.live (c.text h) c.rsp rfl rfl
    (u.regs.set .rsi (nv stp)) u.mem (by rw [movR, movReg_step u c.live, r10])
    (by rw [movR, movReg_step u c.live]) (by rw [movR, movReg_step u c.live]) (by rw [movR, movReg_step u c.live]; exact c.live)
  rw [movR, accessOf_movReg] at p1
  have c1 := c.set l1 .rsi _ (by simp [comRegs]) g1 m1
  obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e room (j + 3) (shrI .rsi sh)
    (by rcases hj with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩; exacts [pB2, pB2']) u1 rp1 l1 (c1.text h) c1.rsp rfl rfl
    (u1.regs.set .rsi (nv (stp / 2 ^ sh.toNat))) u1.mem
    (by rw [shrI, shrI_step u1 l1 _ _ _ nz, g1, Regs.get_set_same, Nat.mod_eq_of_lt hsh, shr_nv _ _ hs])
    (by rw [shrI, shrI_step u1 l1 _ _ _ nz]) (by rw [shrI, shrI_step u1 l1 _ _ _ nz])
    (by rw [shrI, shrI_step u1 l1 _ _ _ nz]; exact l1)
  rw [shrI, acc_shift] at p2
  have c2 := c1.set l2 .rsi _ (by simp [comRegs]) g2 m2
  obtain ⟨tr3, u3, p3, g3, m3, rp3, l3⟩ := one_step e room (j + 3 + 4) (movD .r9 1 6)
    (pB3 _ (by rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)) u2 rp2 l2 (c2.text h) c2.rsp rfl rfl
    (u2.regs.set .r9 (nv 1)) u2.mem (by rw [movD, movImmD_step u2 l2, show ((1 : Val) &&& Size.d.mask &&& Size.d.mask) = nv 1 by decide])
    (by rw [movD, movImmD_step u2 l2]) (by rw [movD, movImmD_step u2 l2]) (by rw [movD, movImmD_step u2 l2]; exact l2)
  rw [movD, acc_movImmD] at p3
  have c3 := c2.set l3 .r9 _ (by simp [comRegs]) g3 m3
  have r14' : u3.regs.get .r14 = u.regs.get .r14 := by
    rw [g3, Regs.get_set_ne _ _ _ _ (by decide), g2, Regs.get_set_ne _ _ _ _ (by decide), g1,
      Regs.get_set_ne _ _ _ _ (by decide)]
  obtain ⟨tr4, u4, p4, g4, m4, rp4, l4⟩ := one_step e room (j + 3 + 4 + 6) (movR .rdi .r14)
    (pB4 _ (by rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)) u3 rp3 l3 (c3.text h) c3.rsp rfl rfl
    (u3.regs.set .rdi (u.regs.get .r14)) u3.mem (by rw [movR, movReg_step u3 l3, r14'])
    (by rw [movR, movReg_step u3 l3]) (by rw [movR, movReg_step u3 l3]) (by rw [movR, movReg_step u3 l3]; exact l3)
  rw [movR, accessOf_movReg] at p4
  have c4 := c3.set l4 .rdi _ (by simp [comRegs]) g4 m4
  obtain ⟨tr5, t5, p5, g5, m5, l5, r5⟩ := jmp' e room v (j + 3 + 4 + 6 + 3) d 2
    (by rcases hj with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩; exacts [pB5, pB5']) 401 (by decide)
    (by rcases hj with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> decide +kernel) u4 rp4 l4 (c4.text h) c4.rsp
  refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5, t5, by simpa using (((p1.append p2).append p3).append p4).append p5,
    c4.frame l5 (fun g _ => by rw [g5]) m5, ?_, ?_, ?_, ?_, by rw [m5, m4, m3, m2, m1], r5⟩
  · rw [g5, g4, Regs.get_set_ne _ _ _ _ (by decide), g3, Regs.get_set_ne _ _ _ _ (by decide), g2, Regs.get_set_same]
  · rw [g5, g4, Regs.get_set_ne _ _ _ _ (by decide), g3, Regs.get_set_same]
  · rw [g5, g4, Regs.get_set_same]
  · intro g hs' h9 hd
    rw [g5, g4, Regs.get_set_ne _ _ _ _ (Ne.symm hd), g3, Regs.get_set_ne _ _ _ _ (Ne.symm h9), g2,
      Regs.get_set_ne _ _ _ _ (Ne.symm hs'), g1, Regs.get_set_ne _ _ _ _ (Ne.symm hs')]

/-- Label 25 (offset 390): the leaf position × size / 32, then label 50. -/
theorem seg_elemC {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 390) (stp size : Nat)
    (hs : stp < 2 ^ 64) (hz : size < 2 ^ 64) (r10 : u.regs.get .r10 = nv stp) (rax : u.regs.get .rax = nv size) :
    ∃ tr t, Piece e u t tr [] 3 ∧ Com e m a k t ∧ t.regs.get .rsi = nv (stp * size / 32 % 2 ^ 64) ∧
      (∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rsi → t.regs.get g = u.regs.get g) ∧ t.mem = u.mem ∧
      t.rip = pcAt e.link 401 := by
  have room := h.room.1
  have mp := mul_step u c.live .r10 3
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e room 390 mulI eC1 u pc c.live (c.text h) c.rsp rfl rfl
    _ u.mem (by rw [mulI, mp]) (by rw [mulI, mp]) (by rw [mulI, mp]) (by rw [mulI, mp]; exact c.live)
  rw [mulI, acc_mul] at p1
  have c1 := c.frame l1 (fun g hg => by
    rw [g1]; simp only [comRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) m1
  have sd := shrd5_step u1 l1 5
  obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e room 393 shrdI eC2 u1 rp1 l1 (c1.text h) c1.rsp rfl rfl
    _ u1.mem (by rw [shrdI, sd]) (by rw [shrdI, sd]) (by rw [shrdI, sd]) (by rw [shrdI, sd]; exact l1)
  rw [shrdI, acc_shrd] at p2
  have c2 := c1.set l2 .rax _ (by simp [comRegs]) g2 m2
  have val : u2.regs.get .rax = nv (stp * size / 32 % 2 ^ 64) := by
    rw [g2, Regs.get_set_same, g1]
    simp only [Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ GPR.rax)]
    rw [mul_shrd, rax, r10, nv_toNat hs, nv_toNat hz, Nat.mul_comm]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.mod_mod]
  obtain ⟨tr3, u3, p3, g3, m3, rp3, l3⟩ := one_step e room 398 (movR .rsi .rax) eC3 u2 rp2 l2 (c2.text h) c2.rsp rfl rfl
    (u2.regs.set .rsi (nv (stp * size / 32 % 2 ^ 64))) u2.mem (by rw [movR, movReg_step u2 l2, val])
    (by rw [movR, movReg_step u2 l2]) (by rw [movR, movReg_step u2 l2]) (by rw [movR, movReg_step u2 l2]; exact l2)
  rw [movR, accessOf_movReg] at p3
  refine ⟨tr1 ++ tr2 ++ tr3, u3, by simpa using (p1.append p2).append p3, c2.set l3 .rsi _ (by simp [comRegs]) g3 m3,
    by rw [g3, Regs.get_set_same], ?_, by rw [m3, m2, m1], rp3⟩
  intro g ha hd hs'
  rw [g3, Regs.get_set_ne _ _ _ _ (Ne.symm hs'), g2, Regs.get_set_ne _ _ _ _ (Ne.symm ha), g1,
    Regs.get_set_ne _ _ _ _ (Ne.symm hd), Regs.get_set_ne _ _ _ _ (Ne.symm ha)]

/-- The element size the code uses: `ssz_size` for a basic element, else 32. -/
def eSize (D : Descriptor) (el : Nat) : Nat :=
  if (nodeRec D el).kind ≤ kindBoolean then (nodeRec D el).sszSize else 32

/-- Label 24 (offset 364): the element node and its size, to label 25. -/
theorem seg_elemA {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 364) (i : Nat)
    (hi : i < (dOf m a).nodesCount) (r14 : u.regs.get .r14 = nv ((dOf m a).nodeAddr i))
    (hel : (nodeRec (dOf m a) i).element < (dOf m a).nodesCount) :
    ∃ tr t, Piece e u t tr ([rd ((dOf m a).nodeAddr i + 16), rd ((dOf m a).nodeAddr (nodeRec (dOf m a) i).element)] ++
        (if (nodeRec (dOf m a) (nodeRec (dOf m a) i).element).kind ≤ kindBoolean
          then [rd ((dOf m a).nodeAddr (nodeRec (dOf m a) i).element + 24)] else []))
        (if (nodeRec (dOf m a) (nodeRec (dOf m a) i).element).kind ≤ kindBoolean then 7 else 6) ∧ Com e m a k t ∧
      t.regs.get .rdi = nv ((dOf m a).nodeAddr (nodeRec (dOf m a) i).element) ∧
      t.regs.get .rax = nv (eSize (dOf m a) (nodeRec (dOf m a) i).element) ∧
      (∀ g, g ≠ .rax → g ≠ .rdi → t.regs.get g = u.regs.get g) ∧ t.mem = u.mem ∧ t.rip = pcAt e.link 390 := by
  have room := h.room.1
  have v := h.adm.valid
  set el := (nodeRec (dOf m a) i).element with hel'
  set ek := (nodeRec (dOf m a) el).kind with hek
  have rd1 : u.mem.readSize .q (u.regs.get .r14 + 0x10) = nv el := by
    rw [r14, ofNat_add_lit]
    have := h.node_u64 c.keep i hi 16 (by omega)
    rw [← nodeAddr_eq] at this; exact this
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e room 364 ldE eA1 u pc c.live (c.text h) c.rsp rfl rfl
    (u.regs.set .rdi (nv el)) u.mem (by rw [ldE, ld, movLoad_step u c.live, rd1])
    (by rw [ldE, ld, movLoad_step u c.live]) (by rw [ldE, ld, movLoad_step u c.live])
    (by rw [ldE, ld, movLoad_step u c.live]; exact c.live)
  rw [ldE, ld, accessOf_load, r14, ofNat_add_lit] at p1
  have c1 := c.set l1 .rdi _ (by simp [comRegs]) g1 m1
  obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e room 368 (imul72 .rdi) eA2 u1 rp1 l1 (c1.text h) c1.rsp rfl rfl
    (u1.regs.set .rdi (nv el * 0x48)) u1.mem
    (by rw [imul72, imulRI_step u1 l1, imul_eq, g1, Regs.get_set_same])
    (by rw [imul72, imulRI_step u1 l1]) (by rw [imul72, imulRI_step u1 l1]) (by rw [imul72, imulRI_step u1 l1]; exact l1)
  rw [imul72, acc_imulRI] at p2
  have c2 := c1.set l2 .rdi _ (by simp [comRegs]) g2 m2
  obtain ⟨tr3, u3, p3, g3, m3, rp3, l3⟩ := one_step e room 372 (addR .rdi .r12) eA3 u2 rp2 l2 (c2.text h) c2.rsp rfl rfl
    (u2.regs.set .rdi (nv ((dOf m a).nodeAddr el))) u2.mem
    (by rw [addR, addRR_step u2 l2, c2.r12, g2, Regs.get_set_same, nodeAddr_mul, nodeAddr_eq])
    (by rw [addR, addRR_step u2 l2]) (by rw [addR, addRR_step u2 l2]) (by rw [addR, addRR_step u2 l2]; exact l2)
  rw [addR, accessOf_binRegReg] at p3
  have c3 := c2.set l3 .rdi _ (by simp [comRegs]) g3 m3
  obtain ⟨tr4, u4, p4, g4, m4, rp4, l4⟩ := one_step e room 375 (movD .rax 0x20 5) eA4 u3 rp3 l3 (c3.text h) c3.rsp rfl rfl
    (u3.regs.set .rax (nv 32)) u3.mem
    (by rw [movD, movImmD_step u3 l3, show ((0x20 : Val) &&& Size.d.mask &&& Size.d.mask) = nv 32 by decide])
    (by rw [movD, movImmD_step u3 l3]) (by rw [movD, movImmD_step u3 l3]) (by rw [movD, movImmD_step u3 l3]; exact l3)
  rw [movD, acc_movImmD] at p4
  have c4 := c3.set l4 .rax _ (by simp [comRegs]) g4 m4
  have rdi4 : u4.regs.get .rdi = nv ((dOf m a).nodeAddr el) := by
    rw [g4, Regs.get_set_ne _ _ _ _ (by decide), g3, Regs.get_set_same]
  have rdk : u4.mem.readSize .q (u4.regs.get .rdi + 0) = nv ek := by
    rw [rdi4, add0, m4, m3, m2, m1]
    have := h.node_u64 c.keep el hel 0 (by omega)
    rw [Nat.add_zero, ← nodeAddr_eq] at this; exact this
  obtain ⟨tr5, t5, p5, g5, m5, l5, r5⟩ := flag_jump' e room v 380 cmpE .a 4 2 eA5 390 (by decide) (by decide +kernel)
    u4 rp4 l4 (c4.text h) c4.rsp rfl rfl _ _ (cmpMI_step u4 l4 .rdi 0 2 4)
  rw [cmpE, acc_cmpMI, rdi4, add0] at p5
  have ekl : ek < 2 ^ 64 := u64_lt _ _
  rw [a_sub, rdk, nv_toNat ekl, show (2 : Val).toNat = 2 from rfl] at r5
  have c5 := c4.frame (t := t5) l5 (fun g _ => by rw [g5]) m5
  have other : ∀ g, g ≠ .rax → g ≠ .rdi → u4.regs.get g = u.regs.get g := by
    intro g ha hd
    rw [g4, Regs.get_set_ne _ _ _ _ (Ne.symm ha), g3, Regs.get_set_ne _ _ _ _ (Ne.symm hd), g2,
      Regs.get_set_ne _ _ _ _ (Ne.symm hd), g1, Regs.get_set_ne _ _ _ _ (Ne.symm hd)]
  by_cases hb : ek ≤ kindBoolean
  · simp only [show ¬ (2 < ek) by unfold kindBoolean at hb; omega, decide_false, Bool.false_eq_true, if_false] at r5
    have rds : t5.mem.readSize .q (t5.regs.get .rdi + 0x18) = nv (nodeRec (dOf m a) el).sszSize := by
      rw [g5, rdi4, ofNat_add_lit, m5, m4, m3, m2, m1]
      have := h.node_u64 c.keep el hel 24 (by omega)
      rw [← nodeAddr_eq] at this; exact this
    obtain ⟨tr6, u6, p6, g6, m6, rp6, l6⟩ := one_step e room 386 ldS eB1 t5 r5 l5 (c5.text h) c5.rsp rfl rfl
      (t5.regs.set .rax (nv (nodeRec (dOf m a) el).sszSize)) t5.mem (by rw [ldS, ld, movLoad_step t5 l5, rds])
      (by rw [ldS, ld, movLoad_step t5 l5]) (by rw [ldS, ld, movLoad_step t5 l5])
      (by rw [ldS, ld, movLoad_step t5 l5]; exact l5)
    rw [ldS, ld, accessOf_load, g5, rdi4, ofNat_add_lit] at p6
    refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6, u6, ?_, c5.set l6 .rax _ (by simp [comRegs]) g6 m6, ?_, ?_, ?_,
      by rw [m6, m5, m4, m3, m2, m1], rp6⟩
    · have := ((((p1.append p2).append p3).append p4).append p5).append p6
      simpa [rd, hb] using this
    · rw [g6, Regs.get_set_ne _ _ _ _ (by decide), g5, rdi4]
    · rw [g6, Regs.get_set_same, eSize, if_pos hb]
    · intro g ha hd; rw [g6, Regs.get_set_ne _ _ _ _ (Ne.symm ha), g5, other g ha hd]
  · simp only [show 2 < ek by unfold kindBoolean at hb; omega, decide_true, if_true] at r5
    refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5, t5, ?_, c5, ?_, ?_, ?_, by rw [m5, m4, m3, m2, m1], r5⟩
    · have := (((p1.append p2).append p3).append p4).append p5
      simpa [rd, hb] using this
    · rw [g5, rdi4]
    · rw [g5, g4, Regs.get_set_same, eSize, if_neg hb]
    · intro g ha hd; rw [g5, other g ha hd]

end

end Ssz.X86_64.ssz_get_generalized_index
