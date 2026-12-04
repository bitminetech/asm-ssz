import SszProofs.X86_64.ssz_get_generalized_index.Length

/-! A position step, first part (offsets 201 to 204): the tree depth from the
chunk count, the depth local, the length and the container test. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

def ldCh : Instr := ld .rax .r14 0x38 4
def xorC : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
def sub1 : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 1), 4⟩
def bsrI : Instr := ⟨.bitcnt .bsr .q .rcx (.reg .rax), 4⟩
def incC : Instr := ⟨.un .inc .q (.reg .rcx), 3⟩
def stD : Instr := st .rsp .rcx 8 5
def ldLen : Instr := ld .rax .r14 8 4
theorem ldCh_listed : listed gi 201 [ldCh] = true := by decide +kernel
theorem xorC_listed : listed gi 205 [xorC] = true := by decide +kernel
theorem sub1_listed : listed gi 207 [sub1, jc .be 7 2] = true := by decide +kernel
theorem bsrI_listed : listed gi 213 [bsrI] = true := by decide +kernel
theorem incC_listed : listed gi 217 [incC] = true := by decide +kernel
theorem stD_listed : listed gi 220 [stD] = true := by decide +kernel
theorem ldLen_listed : listed gi 225 [ldLen] = true := by decide +kernel
theorem cmp9_listed : listed gi 229 [cmpI .r11 9, jc .ne 0x35 2] = true := by decide +kernel

theorem Com.set {e : Env} {m : Bytes} {a : Args} {k : Nat} {u t : Cpu} (c : Com e m a k u) (l : t.ms = none) (r : GPR)
    (v : Val) (hr : r ∉ comRegs) (g : t.regs = u.regs.set r v) (mm : t.mem = u.mem) : Com e m a k t :=
  c.frame l (fun x hx => by rw [g, Regs.get_set_ne _ _ _ _ (by rintro rfl; exact hr hx)]) mm

theorem fieldAddr_shl (el st F : Nat) :
    (nv el + nv st) <<< ((5 : BitVec 8).toNat % 64) + nv F = nv (F + 32 * (el + st)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show (5 : BitVec 8).toNat % 64 = 5 from rfl,
    Nat.shiftLeft_eq]
  omega

theorem nodeAddr_mul (x N : Nat) : nv x * 0x48 + nv N = nv (N + 72 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, show (0x48 : Val).toNat = 72 from rfl]
  omega

def ldEl : Instr := ld .rax .r14 0x10 4
def shl5 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5), 4⟩
def ldF : Instr := ld .rdi .rax 0 3
theorem stD_l : listed gi 220 [stD] = true := by decide +kernel
theorem contA_l : listed gi 235 [cmpR .r10 .rax, jc .ae 0x1a1 6] = true := by decide +kernel
theorem cB1 : listed gi 244 [ldEl] = true := by decide +kernel
theorem cB2 : listed gi 248 [addR .rax .r10] = true := by decide +kernel
theorem cB3 : listed gi 251 [shl5] = true := by decide +kernel
theorem cB4 : listed gi 255 [addR .rax .r13] = true := by decide +kernel
theorem cB5 : listed gi 258 [ldF] = true := by decide +kernel
theorem cB6 : listed gi 261 [imul72 .rdi] = true := by decide +kernel
theorem cB7 : listed gi 265 [addR .rdi .r12] = true := by decide +kernel
theorem cB8 : listed gi 268 [movR .rsi .r10] = true := by decide +kernel
theorem cB9 : listed gi 271 [cmpCh, jc .ne 0x7b 2] = true := by decide +kernel
def ldFl : Instr := ld .rsi .rax 0x18 4
theorem cB10 : listed gi 278 [ldFl] = true := by decide +kernel
theorem cB11 : listed gi 282 [shrI .rsi 8] = true := by decide +kernel
theorem cB12 : listed gi 286 [jm 0x71 2] = true := by decide +kernel

/-- The number of instructions from offset 201 to label 11. -/
def depN (chunks : Nat) : Nat := if chunks ≤ 1 then 4 else 6

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Offsets 201 to 190: the tree depth in RCX. -/
theorem seg_depth {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 201) (i : Nat)
    (hi : i < (dOf m a).nodesCount) (r14 : u.regs.get .r14 = nv ((dOf m a).nodeAddr i)) :
    ∃ tr t, Piece e u t tr [rd ((dOf m a).nodeAddr i + 56)] (depN (nodeRec (dOf m a) i).chunks) ∧
      t.regs.get .rcx = nv (treeDepth (nodeRec (dOf m a) i).chunks) ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → t.regs.get g = u.regs.get g) ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.rip = pcAt e.link 220 := by
  have room := h.room.1
  have v := h.adm.valid
  have live := c.live
  set ch := (nodeRec (dOf m a) i).chunks with hch
  have hcl : ch < 2 ^ 64 := u64_lt _ _
  have rdc : u.mem.readSize .q (u.regs.get .r14 + 0x38) = nv ch := by
    rw [r14, ofNat_add_lit]
    have := h.node_u64 c.keep i hi 56 (by omega)
    rw [← nodeAddr_eq] at this
    exact this
  -- ld chunks
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e room 201 ldCh ldCh_listed u pc live (c.text h) c.rsp rfl rfl
    (u.regs.set .rax (nv ch)) u.mem (by rw [ldCh, ld, movLoad_step u live, rdc])
    (by rw [ldCh, ld, movLoad_step u live]) (by rw [ldCh, ld, movLoad_step u live]) (by rw [ldCh, ld, movLoad_step u live]; exact live)
  rw [ldCh, ld, accessOf_load, r14, ofNat_add_lit] at p1
  have c1 : Com e m a k u1 := c.frame l1 (fun g hg => by
    rw [g1]; simp only [comRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) m1
  -- xor ecx
  obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e room 205 xorC xorC_listed u1 rp1 l1 (c1.text h) c1.rsp rfl rfl
    (u1.regs.set .rcx 0) u1.mem (by rw [xorC, zeroD_step u1 l1]) (by rw [xorC, zeroD_step u1 l1])
    (by rw [xorC, zeroD_step u1 l1]) (by rw [xorC, zeroD_step u1 l1]; exact l1)
  have c2 : Com e m a k u2 := c1.frame l2 (fun g hg => by
    rw [g2]; simp only [comRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) m2
  have acc2 : accessOf xorC u1 = [] := by simp [accessOf, xorC, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  rw [acc2] at p2
  -- sub rax 1; jbe
  have ra2 : u2.regs.get .rax = nv ch := by rw [g2, g1]; simp
  obtain ⟨u3, e3⟩ : ∃ u3, u3 = X86.step sub1 u2 := ⟨_, rfl⟩
  have s3 := subRI_step u2 l2 .rax 1 4
  rw [← sub1, ← e3] at s3
  have f3 := fun (P : Cpu → Prop) (hp : P u3) => hp
  obtain ⟨tr3, p3⟩ := jump_piece e room 207 sub1 (listed_cons sub1_listed).1 u2 rp2 l2 (c2.text h) rfl rfl c2.rsp
  rw [← e3, show accessOf sub1 u2 = [] by simp [accessOf, sub1, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess]] at p3
  have l3 : u3.ms = none := by rw [s3]; exact l2
  have c3 : Com e m a k u3 := c2.frame l3 (fun g hg => by
    rw [s3]; simp only [comRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (by rw [s3])
  have rp3 : u3.rip = pcAt e.link 211 := by rw [s3, rp2]; exact pc_next e.link 207 4
  obtain ⟨tr4, p4⟩ := jcc_piece e room 211 .be 7 2 (listed_cons sub1_listed).2 220 (by decide) (by decide +kernel)
    u3 rp3 l3 (c3.text h) c3.rsp v
  have cond : Cc.be.eval u3.flags = decide (ch ≤ 1) := by
    rw [s3]; simp only [be_sub, ra2, nv_toNat hcl]; rfl
  rw [cond] at p4
  by_cases hc : ch ≤ 1
  · simp only [hc, decide_true, if_true] at p4
    refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4, {u3 with rip := pcAt e.link 220}, ?_, ?_, ?_, ?_, l3, rfl⟩
    · have := ((p1.append p2).append p3).append p4
      simpa [depN, hc, rd] using this
    · simp only [s3, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rcx), g2, Regs.get_set_same]
      unfold treeDepth; rw [if_pos (by omega)]; rfl
    · intro g ha hc'
      simp only [s3, Regs.get_set_ne _ _ _ _ (Ne.symm ha), g2, Regs.get_set_ne _ _ _ _ (Ne.symm hc'), g1]
    · simp only [s3, m2, m1]
  · simp only [hc, decide_false, Bool.false_eq_true, if_false] at p4
    have r3a : u3.regs.get .rax = nv (ch - 1) := by
      rw [s3]; simp only [Regs.get_set_same, ra2]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, nv_toNat hcl, nv_toNat (by omega), show (1 : Val).toNat = 1 from rfl]
      omega
    have nz : nv (ch - 1) ≠ 0 := by
      intro hz; have := congrArg BitVec.toNat hz; rw [nv_toNat (by omega)] at this
      simp at this; omega
    generalize hu4 : ({u3 with rip := pcAt e.link (211 + 2)} : Cpu) = u4 at p4
    have l4 : u4.ms = none := by rw [← hu4]; exact l3
    have rp4 : u4.rip = pcAt e.link 213 := by rw [← hu4]
    have g4 : u4.regs = u3.regs := by rw [← hu4]
    have m4 : u4.mem = u3.mem := by rw [← hu4]
    have c4 : Com e m a k u4 := c3.frame l4 (fun g _ => by rw [g4]) m4
    have r4a : u4.regs.get .rax = nv (ch - 1) := by rw [g4, r3a]
    have bs := bsr_step u4 l4 .rcx .rax 4 (by rw [r4a]; exact nz)
    rw [r4a, bsr_index _ nz, nv_toNat (by omega)] at bs
    obtain ⟨tr5, u5, p5, g5, m5, rp5, l5⟩ := one_step e room 213 bsrI bsrI_listed u4 rp4 l4 (c4.text h) c4.rsp rfl rfl
      (u4.regs.set .rcx (nv (Nat.log2 (ch - 1)))) u4.mem (by rw [bsrI, bs]) (by rw [bsrI, bs])
      (by rw [bsrI, bs]) (by rw [bsrI, bs]; exact l4)
    rw [bsrI, acc_bsr] at p5
    have c5 : Com e m a k u5 := c4.frame l5 (fun g hg => by
      rw [g5]; simp only [comRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) m5
    obtain ⟨tr6, u6, p6, g6, m6, rp6, l6⟩ := one_step e room 217 incC incC_listed u5 rp5 l5 (c5.text h) c5.rsp rfl rfl
      (u5.regs.set .rcx (nv (Nat.log2 (ch - 1) + 1))) u5.mem
      (by rw [incC, inc_step u5 l5, g5]; simp only [Regs.get_set_same]; unfold nv; rw [BitVec.ofNat_add])
      (by rw [incC, inc_step u5 l5]) (by rw [incC, inc_step u5 l5]) (by rw [incC, inc_step u5 l5]; exact l5)
    rw [incC, acc_inc] at p6
    refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6, u6, ?_, ?_, ?_, ?_, l6, rp6⟩
    · have := ((((p1.append p2).append p3).append p4).append p5).append p6
      simpa [depN, hc, rd] using this
    · rw [g6, Regs.get_set_same]
      unfold treeDepth; rw [if_neg (by omega)]
    · intro g ha hc'
      rw [g6, Regs.get_set_ne _ _ _ _ (Ne.symm hc'), g5, Regs.get_set_ne _ _ _ _ (Ne.symm hc'), g4, s3,
        Regs.get_set_ne _ _ _ _ (Ne.symm ha), g2, Regs.get_set_ne _ _ _ _ (Ne.symm hc'), g1,
        Regs.get_set_ne _ _ _ _ (Ne.symm ha)]
    · rw [m6, m5, m4, s3, m2, m1]

/-- Label 11 (offset 220): store the depth, load the length, test for a container. -/
theorem seg_posC {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 220) (i : Nat)
    (hi : i < (dOf m a).nodesCount) (r14 : u.regs.get .r14 = nv ((dOf m a).nodeAddr i)) (depth kind : Nat)
    (rcx : u.regs.get .rcx = nv depth) (r11 : u.regs.get .r11 = nv kind) (hk : kind < 2 ^ 64) :
    ∃ tr t, Piece e u t tr [wr (sp e + 8), rd ((dOf m a).nodeAddr i + 8)] 4 ∧ Com e m a k t ∧
      t.regs = u.regs.set .rax (nv (nodeRec (dOf m a) i).length) ∧
      t.mem = u.mem.writeSize .q (nv (sp e + 8)) (nv depth) ∧
      t.rip = (if kind = kindContainer then pcAt e.link 235 else pcAt e.link 288) := by
  have room := h.room.1
  have v := h.adm.valid
  have a8 : u.regs.get .rsp + 8 = nv (sp e + 8) := by rw [c.rsp]; exact sp_add e 8
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e room 220 stD stD_l u pc c.live (c.text h) c.rsp rfl rfl
    u.regs (u.mem.writeSize .q (nv (sp e + 8)) (nv depth)) (by rw [stD, st, movStore_step u c.live])
    (by rw [stD, st, movStore_step u c.live, a8, rcx]) (by rw [stD, st, movStore_step u c.live])
    (by rw [stD, st, movStore_step u c.live]; exact c.live)
  rw [stD, st, accessOf_store, a8] at p1
  have c1 : Com e m a k u1 := c.store h l1 (fun g _ => by rw [g1]) 8 (by omega) _ m1
  have rdl : u1.mem.readSize .q (u1.regs.get .r14 + 8) = nv (nodeRec (dOf m a) i).length := by
    rw [g1, r14, ofNat_add_lit]
    have := h.node_u64 c1.keep i hi 8 (by omega)
    rw [← nodeAddr_eq] at this
    exact this
  obtain ⟨tr2, u2, p2, g2, m2, rp2, l2⟩ := one_step e room 225 ldLen ldLen_listed u1 rp1 l1 (c1.text h) c1.rsp rfl rfl
    (u1.regs.set .rax (nv (nodeRec (dOf m a) i).length)) u1.mem (by rw [ldLen, ld, movLoad_step u1 l1, rdl])
    (by rw [ldLen, ld, movLoad_step u1 l1]) (by rw [ldLen, ld, movLoad_step u1 l1])
    (by rw [ldLen, ld, movLoad_step u1 l1]; exact l1)
  rw [ldLen, ld, accessOf_load, g1, r14, ofNat_add_lit] at p2
  have c2 : Com e m a k u2 := c1.set l2 .rax _ (by simp [comRegs]) g2 m2
  obtain ⟨tr3, t3, p3, g3, m3, l3, r3⟩ := flag_jump' e room v 229 (cmpI .r11 9) .ne 0x35 2 cmp9_listed 288
    (by decide) (by decide +kernel) u2 rp2 l2 (c2.text h) c2.rsp rfl rfl _ _ (cmpRegImm_step u2 l2 .r11 9 4)
  have acc3 : accessOf (cmpI .r11 9) u2 = [] := by
    simp [accessOf, cmpI, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  rw [acc3] at p3
  have kr : u2.regs.get .r11 = nv kind := by
    rw [g2, Regs.get_set_ne _ _ _ _ (by decide), g1, r11]
  refine ⟨tr1 ++ tr2 ++ tr3, t3, by simpa [wr, rd] using (p1.append p2).append p3, c2.frame l3 (fun g _ => by rw [g3]) m3,
    by rw [g3, g2, g1], by rw [m3, m2, m1], ?_⟩
  rw [r3, ne_sub, kr, show (9 : Val) = nv 9 from rfl, nv_eq_lit kind 9 hk (by decide)]
  by_cases h9 : kind = 9 <;> simp [h9, kindContainer, cmpI]

end

end Ssz.X86_64.ssz_get_generalized_index
