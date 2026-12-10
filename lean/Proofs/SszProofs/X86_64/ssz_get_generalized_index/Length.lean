import SszProofs.X86_64.ssz_get_generalized_index.Head

/-! The length step (offsets 115 to 172): the list kind test, the last step test
and the right child. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

theorem nv_eq_lit (x v : Nat) (hx : x < 2 ^ 64) (hv : v < 2 ^ 64) :
    decide (nv x = BitVec.ofNat 64 v) = decide (x = v) := by
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact nv_inj hx hv

/-- The number of instructions of the list kind test. -/
def lkN (kind : Nat) : Nat := if kind = 4 then 2 else if kind = 6 then 4 else 6

def leaK : Instr := ⟨.lea .q .rax {base := some .rbp, disp := 1}, 4⟩
def lenB4 : List Instr := [movR .rax .r8, shrI .rax 0x3f, orF,
  ⟨.lea .q .r8 {base := some .r8, index := some .r8, scale := .s1, disp := 1}, 5⟩]
theorem lenA1_listed : listed gi 137 [leaK] = true := by decide +kernel
theorem lenA2_listed : listed gi 141 [cmpR .rax .rbx, jc .ne 0x1f8 6] = true := by decide +kernel
theorem lenB4_listed : listed gi 150 lenB4 = true := by decide +kernel
theorem lenB5_listed : listed gi 167 [jm 0x1c1 5] = true := by decide +kernel

theorem orP (x : Bool) (q : Prop) [Decidable q] :
    nv (if x then 1 else 0) ||| nv (if q then 1 else 0) = nv (if (x || decide q) then 1 else 0) := by
  cases x <;> by_cases hq : q <;> simp [hq] <;> decide

theorem or01 (x y : Bool) :
    nv (if x then 1 else 0) ||| nv (if y then 1 else 0) = nv (if (x || y) then 1 else 0) := by
  cases x <;> cases y <;> decide

/-- `cmpq $SSZ_CHUNKS_SPINE, 0x38(%r14)`: the progressive test of the current node. -/
def cmpCh : Instr := ⟨.bin .cmp .q (.mem {base := some .r14, disp := 0x38}) (.imm 0xffffffffffffffff), 5⟩
theorem act1_listed : listed gi 172 [cmpI .r10 0xfffffffffffffffe, jc .ne 0x17 2] = true := by decide +kernel
theorem act2_listed : listed gi 178 [cmpI .r11 9, jc .ne 0x1cb 6] = true := by decide +kernel
theorem act3_listed : listed gi 188 [cmpCh, jc .ne 0x1c0 6] = true := by decide +kernel
theorem act4_listed : listed gi 199 [jm 0xffffffffffffffc0 2] = true := by decide +kernel

theorem act_lit : (0xfffffffffffffffe : Val) = nv stepActiveFields := by decide +kernel
theorem spine_lit : (0xffffffffffffffff : Val) = nv chunksSpine := by decide +kernel

theorem nv_eq_act (x : Nat) (hx : x < 2 ^ 64) :
    decide (nv x = (0xfffffffffffffffe : Val)) = decide (x = stepActiveFields) := by
  rw [act_lit, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  exact nv_inj hx (by unfold stepActiveFields; decide)

theorem nv_eq_spine (x : Nat) (hx : x < 2 ^ 64) :
    decide (nv x = (0xffffffffffffffff : Val)) = decide (x = chunksSpine) := by
  rw [spine_lit, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  exact nv_inj hx (by unfold chunksSpine; decide)

/-- The accesses of the active fields test: the chunk count of a container is read. -/
def actAcc (Nd kind stp : Nat) : List DataAccess :=
  if stp = stepActiveFields ∧ kind = kindContainer then [rd (Nd + 56)] else []

/-- The instructions of the active fields test. -/
def actLen (kind chunks stp : Nat) : Nat :=
  if stp = stepActiveFields then (if kind = kindContainer then (if chunks = chunksSpine then 7 else 6) else 4) else 2

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Offsets 115 to 131: a list kind goes to label 2, any other kind to label 82. -/
theorem seg_lkind {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 115) (kind : Nat)
    (r11 : u.regs.get .r11 = nv kind) (hk : kind < 2 ^ 64) :
    ∃ tr t, Piece e u t tr [] (lkN kind) ∧ t.regs = u.regs ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.rip = (if isListKind kind then pcAt e.link 137 else pcAt e.link 647) := by
  have room := h.room.1
  have v := h.adm.valid
  obtain ⟨tr1, t1, p1, g1, m1, l1, r1⟩ := flag_jump' e room v 115 (cmpI .r11 4) .e 0x10 2 h5_listed 137 (by decide)
    (by decide +kernel) u pc c.live (c.text h) c.rsp rfl rfl _ _ (cmpRegImm_step u c.live .r11 4 4)
  rw [e_sub, r11, show (4 : Val) = nv 4 from rfl, nv_eq_lit kind 4 hk (by decide)] at r1
  have isL : ∀ x : Nat, isListKind x = (decide (x = 4) || decide (x = 6) || decide (x = 8)) := by
    intro x
    by_cases h1 : x = 4 <;> by_cases h2 : x = 6 <;> by_cases h3 : x = 8 <;>
      simp_all [isListKind, kindByteList, kindBitList, kindList]
  by_cases h4 : kind = 4
  · simp only [h4, decide_true, if_true] at r1
    refine ⟨tr1, t1, ?_, g1, m1, l1, ?_⟩
    · simpa [lkN, h4, accessOf, cmpI, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess] using p1
    · rw [r1, isL, h4]; simp
  simp only [h4, decide_false, Bool.false_eq_true, if_false] at r1
  have c1 := c.frame (t := t1) l1 (fun g _ => by rw [g1]) m1
  obtain ⟨tr2, t2, p2, g2, m2, l2, r2⟩ := flag_jump' e room v 121 (cmpI .r11 6) .e 0xa 2 h6_listed 137 (by decide)
    (by decide +kernel) t1 r1 l1 (c1.text h) c1.rsp rfl rfl _ _ (cmpRegImm_step t1 l1 .r11 6 4)
  rw [e_sub, g1, r11, show (6 : Val) = nv 6 from rfl, nv_eq_lit kind 6 hk (by decide)] at r2
  have acc1 : accessOf (cmpI .r11 4) u = [] := by simp [accessOf, cmpI, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  have acc2 : accessOf (cmpI .r11 6) t1 = [] := by simp [accessOf, cmpI, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  rw [acc1] at p1
  rw [acc2] at p2
  by_cases h6 : kind = 6
  · simp only [h6, decide_true, if_true] at r2
    refine ⟨tr1 ++ tr2, t2, ?_, by rw [g2, g1], by rw [m2, m1], l2, ?_⟩
    · have := p1.append p2; simpa [lkN, h4, h6] using this
    · rw [r2, isL, h6]; simp
  simp only [h6, decide_false, Bool.false_eq_true, if_false] at r2
  have c2 := c1.frame (t := t2) l2 (fun g _ => by rw [g2]) m2
  obtain ⟨tr3, t3, p3, g3, m3, l3, r3⟩ := flag_jump' e room v 127 (cmpI .r11 8) .ne 0x1fe 6 h7_listed 647 (by decide)
    (by decide +kernel) t2 r2 l2 (c2.text h) c2.rsp rfl rfl _ _ (cmpRegImm_step t2 l2 .r11 8 4)
  rw [ne_sub, g2, g1, r11, show (8 : Val) = nv 8 from rfl, nv_eq_lit kind 8 hk (by decide)] at r3
  have acc3 : accessOf (cmpI .r11 8) t2 = [] := by simp [accessOf, cmpI, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  rw [acc3] at p3
  refine ⟨tr1 ++ tr2 ++ tr3, t3, ?_, by rw [g3, g2, g1], by rw [m3, m2, m1], l3, ?_⟩
  · have := (p1.append p2).append p3; simpa [lkN, h4, h6] using this
  · rw [r3, isL]
    by_cases h8 : kind = 8
    · simp [h8, cmpI]
    · simp [h8, h4, h6]

/-- Label 2 (offset 137): the length step must be the last step. -/
theorem seg_lenA {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 137) (hk : k < cnt m a) :
    ∃ tr t, Piece e u t tr [] 3 ∧ t.regs = u.regs.set .rax (nv (k + 1)) ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.rip = (if k + 1 = cnt m a then pcAt e.link 150 else pcAt e.link 654) := by
  have room := h.room.1
  have v := h.adm.valid
  have hc := u64_lt m (a.path + 16)
  obtain ⟨tr1, u1, p1, g1, m1, rp1, l1⟩ := one_step e room 137 leaK lenA1_listed u pc c.live (c.text h) c.rsp rfl rfl
    (u.regs.set .rax (nv (k + 1))) u.mem
    (by rw [leaK, lea_step u c.live, c.rbp]; simp only; unfold nv; rw [BitVec.ofNat_add]; rfl)
    (by rw [leaK, lea_step u c.live]) (by rw [leaK, lea_step u c.live]) (by rw [leaK, lea_step u c.live]; exact c.live)
  rw [leaK, accessOf_lea] at p1
  have c1 : Com e m a k u1 := c.frame l1 (fun g hg => by
    rw [g1]; simp only [comRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) m1
  obtain ⟨tr2, t2, p2, g2, m2, l2, r2⟩ := flag_jump' e room v 141 (cmpR .rax .rbx) .ne 0x1f8 6 lenA2_listed 654
    (by decide) (by decide +kernel) u1 rp1 l1 (c1.text h) c1.rsp rfl rfl _ _ (cmpRegReg_step u1 l1 .rax .rbx 3)
  have acc2 : accessOf (cmpR .rax .rbx) u1 = [] := by
    simp [accessOf, cmpR, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  rw [acc2] at p2
  refine ⟨_, t2, by simpa using p1.append p2, by rw [g2, g1], by rw [m2, m1], l2, ?_⟩
  rw [r2, ne_sub, c1.rbx, g1, Regs.get_set_same]
  rw [show decide (nv (k + 1) = nv (cnt m a)) = decide (k + 1 = cnt m a) from by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact nv_inj (by unfold cnt pathCount at hk; omega) hc]
  by_cases he : k + 1 = cnt m a <;> simp [he, cmpR]

/-- Offset 150: the right child, then label 90. -/
theorem seg_lenB {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 150) (idx : Nat) (o : Bool)
    (hi : idx < 2 ^ 64) (r8 : u.regs.get .r8 = nv idx)
    (flag : u.mem.readSize .q (nv (sp e + 16)) = nv (if o then 1 else 0)) :
    ∃ tr t, Piece e u t tr [rd (sp e + 16), wr (sp e + 16)] 5 ∧ Com e m a k t ∧ t.rip = pcAt e.link 621 ∧
      t.regs.get .r8 = nv (idx * 2 % 2 ^ 64 + 1) ∧
      t.mem.readSize .q (nv (sp e + 16)) = nv (if (o || decide (2 ^ 63 ≤ idx)) then 1 else 0) := by
  have room := h.room.1
  have v := h.adm.valid
  have live := c.live
  have nz : (0x3f : BitVec 8).toNat % 64 ≠ 0 := by decide
  have a16 : u.regs.get .rsp + 0x10 = nv (sp e + 16) := by rw [c.rsp]; exact sp_add e 16
  have st : ∀ x : Cpu, x.ms = none → X86.step (shrI .rax 0x3f) x = _ := fun x lx => shrI_step x lx .rax 0x3f 4 nz
  have straight : Straight e.link lenB4 u := by
    simp only [Straight, lenB4, movR, orF, movReg_step, st, orMR_step, leaIdx_step, live]
    simp only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp), a16]
    have tl := fun v => (textLoaded_store (v := v) (local_apart h 16 (by omega))).mpr (c.text h)
    simp [c.text h, tl, shrI]
  have rsps : ∀ x ∈ observe u lenB4, x.1.regs.get .rsp = nv (sp e) := by
    simp only [observe, lenB4, movR, orF, movReg_step, st, orMR_step, live]
    simp [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp), c.rsp]
  have accs : accessList (observe u lenB4) = [rd (sp e + 16), wr (sp e + 16)] := by
    simp only [observe, lenB4, movR, orF, accessList, List.flatMap_cons, List.flatMap_nil, movReg_step, st,
      orMR_step, live]
    simp only [accessOf_movReg, shrI, acc_shift, acc_orMR, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp), a16]
    simp [rd, wr, accessOf, Crypto.X86_64.dataAccesses]
  obtain ⟨tr1, p1⟩ := block_piece e room 150 lenB4 lenB4_listed u pc straight
    (by simp [lenB4, movR, shrI, orF, Crypto.X86_64.isReturn, isCall]) rsps
  rw [accs] at p1
  have l1 : (runBlock lenB4 u).ms = none := by
    simp only [runBlock, List.foldl, lenB4, movR, orF, movReg_step, st, orMR_step, leaIdx_step, live]
  have m1 : (runBlock lenB4 u).mem =
      u.mem.writeSize .q (nv (sp e + 16)) (nv (if (o || decide (2 ^ 63 ≤ idx)) then 1 else 0)) := by
    simp only [runBlock, List.foldl, lenB4, movR, orF, movReg_step, st, orMR_step, leaIdx_step, live]
    simp only [Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp), r8, a16, shr63 idx hi,
      flag, orP]
  have g1 : ∀ g, g ≠ .rax → g ≠ .r8 → (runBlock lenB4 u).regs.get g = u.regs.get g := by
    intro g h1 h2
    simp only [runBlock, List.foldl, lenB4, movR, orF, movReg_step, st, orMR_step, leaIdx_step, live]
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm h1), Regs.get_set_ne _ _ _ _ (Ne.symm h2)]
  have g8 : (runBlock lenB4 u).regs.get .r8 = nv (idx * 2 % 2 ^ 64 + 1) := by
    simp only [runBlock, List.foldl, lenB4, movR, orF, movReg_step, st, orMR_step, leaIdx_step, live]
    simp only [Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.r8), r8, lea_dbl]
  have rp1 : (runBlock lenB4 u).rip = pcAt e.link 167 := by
    simp only [runBlock, List.foldl, lenB4, movR, orF, movReg_step, st, orMR_step, leaIdx_step, live]
    rw [pc]; simp only [shrI, BitVec.add_assoc, ← BitVec.ofNat_add]; exact pc_next e.link 150 17
  generalize runBlock lenB4 u = u1 at p1 l1 m1 g1 g8 rp1
  have c1 : Com e m a k u1 := c.store h l1 (fun g hg => by
    simp only [comRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
    apply g1 <;> rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) 16 (by omega) _ m1
  obtain ⟨tr2, t2, p2, g2, m2, l2, r2⟩ := jmp' e room v 167 0x1c1 5 lenB5_listed 621 (by decide) (by decide +kernel)
    u1 rp1 l1 (c1.text h) c1.rsp
  refine ⟨tr1 ++ tr2, t2, by simpa [lenB4] using p1.append p2, c1.frame l2 (fun g _ => by rw [g2]) m2, r2, by rw [g2, g8], ?_⟩
  rw [m2, m1, load_store]

/-- Offset 172: the active fields step (-2) on a container with `chunks` = `SSZ_CHUNKS_SPINE` goes to
label 2 (offset 137), on any other node to `NO_MIXIN` (offset 647); any other step goes on to offset 201. -/
theorem seg_act {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 172) (i : Nat)
    (hi : i < (dOf m a).nodesCount) (r14 : u.regs.get .r14 = nv ((dOf m a).nodeAddr i)) (stp kind : Nat)
    (hs : stp < 2 ^ 64) (hk : kind < 2 ^ 64) (r10 : u.regs.get .r10 = nv stp) (r11 : u.regs.get .r11 = nv kind) :
    ∃ tr t, Piece e u t tr (actAcc ((dOf m a).nodeAddr i) kind stp) (actLen kind (nodeRec (dOf m a) i).chunks stp) ∧
      t.regs = u.regs ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.rip = (if stp = stepActiveFields then
        (if kind = kindContainer ∧ (nodeRec (dOf m a) i).chunks = chunksSpine then pcAt e.link 137 else pcAt e.link 647)
        else pcAt e.link 201) := by
  have room := h.room.1
  have v := h.adm.valid
  have accI : ∀ (x : Cpu) (w : Val) (r : GPR), accessOf (cmpI r w) x = [] := by
    intro x w r; simp [accessOf, cmpI, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  set ch := (nodeRec (dOf m a) i).chunks with hch
  have hcl : ch < 2 ^ 64 := u64_lt _ _
  obtain ⟨tr1, t1, p1, g1, m1, l1, r1⟩ := flag_jump' e room v 172 (cmpI .r10 0xfffffffffffffffe) .ne 0x17 2 act1_listed 201
    (by decide) (by decide +kernel) u pc c.live (c.text h) c.rsp rfl rfl _ _
    (cmpRegImm_step u c.live .r10 0xfffffffffffffffe 4)
  rw [accI] at p1
  rw [ne_sub, r10, nv_eq_act stp hs] at r1
  by_cases ha : stp = stepActiveFields
  swap
  · simp only [ha, decide_false, Bool.not_false, if_true] at r1
    refine ⟨tr1, t1, by simpa [actAcc, actLen, ha] using p1, g1, m1, l1, ?_⟩
    rw [r1, if_neg ha]
  simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, if_false] at r1
  have c1 := c.frame (t := t1) l1 (fun g _ => by rw [g1]) m1
  obtain ⟨tr2, t2, p2, g2, m2, l2, r2⟩ := flag_jump' e room v 178 (cmpI .r11 9) .ne 0x1cb 6 act2_listed 647 (by decide)
    (by decide +kernel) t1 r1 l1 (c1.text h) c1.rsp rfl rfl _ _ (cmpRegImm_step t1 l1 .r11 9 4)
  rw [accI] at p2
  rw [ne_sub, g1, r11, show (9 : Val) = nv 9 from rfl, nv_eq_lit kind 9 hk (by decide)] at r2
  by_cases h9 : kind = kindContainer
  swap
  · have h9' : ¬ kind = 9 := h9
    simp only [h9', decide_false, Bool.not_false, if_true] at r2
    refine ⟨tr1 ++ tr2, t2, by simpa [actAcc, actLen, ha, h9] using p1.append p2, by rw [g2, g1], by rw [m2, m1], l2, ?_⟩
    rw [r2, if_pos ha, if_neg (fun hh => h9 hh.1)]
  have h9' : kind = 9 := h9
  simp only [h9', decide_true, Bool.not_true, Bool.false_eq_true, if_false] at r2
  have c2 := c1.frame (t := t2) l2 (fun g _ => by rw [g2]) m2
  have rdc : t2.mem.readSize .q (t2.regs.get .r14 + 0x38) = nv ch := by
    rw [g2, g1, r14, ofNat_add_lit, m2, m1]
    have := h.node_u64 c.keep i hi 56 (by omega)
    rw [← nodeAddr_eq] at this
    exact this
  obtain ⟨tr3, t3, p3, g3, m3, l3, r3⟩ := flag_jump' e room v 188 cmpCh .ne 0x1c0 6 act3_listed 647 (by decide)
    (by decide +kernel) t2 r2 l2 (c2.text h) c2.rsp rfl rfl _ _ (cmpMI_step t2 l2 .r14 0x38 0xffffffffffffffff 5)
  rw [cmpCh, acc_cmpMI, g2, g1, r14, ofNat_add_lit] at p3
  rw [ne_sub, rdc, nv_eq_spine ch hcl] at r3
  by_cases hsp : ch = chunksSpine
  swap
  · have hsp' : ¬ ch = chunksSpine := hsp
    simp only [hsp', decide_false, Bool.not_false, if_true] at r3
    refine ⟨tr1 ++ tr2 ++ tr3, t3, ?_, by rw [g3, g2, g1], by rw [m3, m2, m1], l3, ?_⟩
    · have := (p1.append p2).append p3
      simpa [actAcc, actLen, ha, h9, hsp', rd] using this
    · rw [r3, if_pos ha, if_neg (fun hh => hsp' hh.2)]
  simp only [hsp, decide_true, Bool.not_true, Bool.false_eq_true, if_false] at r3
  have c3 := c2.frame (t := t3) l3 (fun g _ => by rw [g3]) m3
  obtain ⟨tr4, t4, p4, g4, m4, l4, r4⟩ := jmp' e room v 199 0xffffffffffffffc0 2 act4_listed 137 (by decide)
    (by decide +kernel) t3 r3 l3 (c3.text h) c3.rsp
  refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4, t4, ?_, by rw [g4, g3, g2, g1], by rw [m4, m3, m2, m1], l4, ?_⟩
  · have := ((p1.append p2).append p3).append p4
    simpa [actAcc, actLen, ha, h9, hsp, rd] using this
  · rw [r4, if_pos ha, if_pos ⟨h9, hsp⟩]

end

end Ssz.X86_64.ssz_get_generalized_index
