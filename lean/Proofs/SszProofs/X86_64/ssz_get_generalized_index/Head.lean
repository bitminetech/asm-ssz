import SszProofs.X86_64.ssz_get_generalized_index.Piece

/-! The loop head: the step bound test, the step load, the packed and basic tests
and the length step test (offsets 74 to 115). -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

/-- The loop state at label 1 before step `k`, for the walk state `st`. -/
structure Head (e : Env) (m : Bytes) (a : Args) (k : Nat) (st : GState) (s : Cpu) : Prop where
  com : Com e m a k s
  rip : s.rip = pcAt e.link 74
  r14 : s.regs.get .r14 = nv ((dOf m a).nodeAddr st.node)
  r8 : s.regs.get .r8 = nv st.index
  r9 : s.regs.get .r9 = nv (if st.packed then 1 else 0)
  flag : s.mem.readSize .q (nv (sp e + 16)) = nv (if st.over then 1 else 0)

/-- What the walk keeps: a node of the descriptor, a 64-bit index, and an index that is not 0
until the walk has overflowed. -/
def WalkOk (D : Descriptor) (st : GState) : Prop :=
  st.node < D.nodesCount ∧ st.index < 2 ^ 64 ∧ (st.over = false → 1 ≤ st.index)

def rd (x : Nat) : DataAccess := ⟨false, nv x, 8⟩
def wr (x : Nat) : DataAccess := ⟨true, nv x, 8⟩

theorem add0 (x : Val) : x + 0 = x := BitVec.add_zero x

def ldStep : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .r15, index := some .rbp, scale := .s8, disp := 0}), 4⟩
theorem h2a_listed : listed gi 83 [ldStep] = true := by decide +kernel
theorem h2b_listed : listed gi 87 [testR .r9, jc .ne 0x220 6] = true := by decide +kernel
theorem h3a_listed : listed gi 96 [ld .r11 .r14 0 3] = true := by decide +kernel
theorem h3b_listed : listed gi 99 [cmpI .r11 2, jc .be 0x213 6] = true := by decide +kernel

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Label 1 with `k` at the step count: to label 90. -/
theorem seg_done {k : Nat} {s : Cpu} (c : Com e m a k s) (pc : s.rip = pcAt e.link 74) (hk : k = cnt m a) :
    ∃ tr t, Piece e s t tr [] 2 ∧ t.rip = pcAt e.link 621 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  have room := h.room.1
  obtain ⟨tr, p⟩ := flag_jump e room h.adm.valid 74 (cmpR .rbp .rbx) .ae 0x21a 6 head_listed 621 (by decide)
    (by decide +kernel) s pc c.live (c.text h) c.rsp rfl rfl _ _ (cmpRegReg_step s c.live .rbp .rbx 3)
  refine ⟨tr, _, p, ?_, rfl, rfl, c.live⟩
  simp only [ae_sub, c.rbp, c.rbx, hk]
  simp

/-- Label 1 with `k` below the step count: to offset 83. -/
theorem seg_head {k : Nat} {s : Cpu} (c : Com e m a k s) (pc : s.rip = pcAt e.link 74) (hk : k < cnt m a) :
    ∃ tr t, Piece e s t tr [] 2 ∧ t.rip = pcAt e.link 83 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  have room := h.room.1
  obtain ⟨tr, p⟩ := flag_jump e room h.adm.valid 74 (cmpR .rbp .rbx) .ae 0x21a 6 head_listed 621 (by decide)
    (by decide +kernel) s pc c.live (c.text h) c.rsp rfl rfl _ _ (cmpRegReg_step s c.live .rbp .rbx 3)
  refine ⟨tr, _, p, ?_, rfl, rfl, c.live⟩
  have hc := u64_lt m (a.path + 16)
  simp only [ae_sub, c.rbp, c.rbx, nv_toNat (show k < 2 ^ 64 by unfold cnt pathCount at hk; omega),
    nv_toNat (show cnt m a < 2 ^ 64 from hc), show ¬ cnt m a ≤ k by omega, decide_false, Bool.false_eq_true, if_false]
  rfl

omit h in
theorem listed_cons {j : Nat} {i : Instr} {rest : List Instr} (hl : listed gi j (i :: rest) = true) :
    listed gi j [i] = true ∧ listed gi (j + i.len) rest = true := by
  simp only [listed, Bool.and_true, Bool.and_eq_true] at hl ⊢
  exact ⟨hl.1, hl.2⟩

/-- Offset 83: load step `k`, test the packed flag. -/
theorem seg_h2 {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 83) (hk : k < cnt m a) (p : Bool)
    (r9 : u.regs.get .r9 = nv (if p then 1 else 0)) :
    ∃ tr t, Piece e u t tr [rd (stepsBase m a + 8 * k)] 3 ∧ t.rip = (if p then pcAt e.link 640 else pcAt e.link 96) ∧
      t.regs = u.regs.set .r10 (nv (stepAt m a k)) ∧ t.mem = u.mem ∧ t.ms = none := by
  have room := h.room.1
  have addr : u.regs.get .r15 + u.regs.get .rbp * 8 = nv (stepsBase m a + 8 * k) := by
    rw [c.r15, c.rbp]; unfold nv; rw [BitVec.ofNat_add, Nat.mul_comm, BitVec.ofNat_mul]; rfl
  have e1 : X86.step ldStep u = {u with regs := u.regs.set .r10 (nv (stepAt m a k)), rip := u.rip + BitVec.ofNat 64 4} := by
    rw [ldStep, ldIdx_step u c.live, addr, h.step_u64 c.keep k hk]
  obtain ⟨tr1, p1⟩ := jump_piece e room 83 _ h2a_listed u pc c.live (c.text h) rfl rfl c.rsp
  rw [ldStep, acc_ldIdx, addr, ← ldStep] at p1
  have f_rip : (X86.step ldStep u).rip = pcAt e.link 87 := by rw [e1, pc]; exact pc_next e.link 83 4
  have f_live : (X86.step ldStep u).ms = none := by rw [e1]; exact c.live
  have f_rsp : (X86.step ldStep u).regs.get .rsp = nv (sp e) := by rw [e1]; simp [c.rsp]
  have f_regs : (X86.step ldStep u).regs = u.regs.set .r10 (nv (stepAt m a k)) := by rw [e1]
  have f_mem : (X86.step ldStep u).mem = u.mem := by rw [e1]
  have f_text : TextLoaded e.link (X86.step ldStep u).mem := by rw [f_mem]; exact c.text h
  generalize X86.step ldStep u = u1 at p1 f_rip f_live f_text f_rsp f_regs f_mem
  obtain ⟨tr2, t2, p2, g2, m2, l2, r2⟩ := flag_jump' e room h.adm.valid 87 (testR .r9) .ne 0x220 6 h2b_listed 640
    (by decide) (by decide +kernel) u1 f_rip f_live f_text f_rsp rfl rfl _ _ (testRR_step u1 f_live .r9 3)
  have acc : accessOf (testR .r9) u1 = [] := by
    simp [accessOf, testR, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  rw [acc] at p2
  refine ⟨_, t2, by simpa [rd] using p1.append p2, ?_, by rw [g2, f_regs], by rw [m2, f_mem], l2⟩
  rw [r2]
  simp only [ne_logic, f_regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r10 ≠ GPR.r9), r9]
  cases p <;> simp <;> rfl

/-- Offset 96: load the kind, test for a basic type. -/
theorem seg_h3 {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 96) (i : Nat)
    (hi : i < (dOf m a).nodesCount) (r14 : u.regs.get .r14 = nv ((dOf m a).nodeAddr i)) :
    ∃ tr t, Piece e u t tr [rd ((dOf m a).nodeAddr i)] 3 ∧
      t.rip = (if (nodeRec (dOf m a) i).kind ≤ kindBoolean then pcAt e.link 640 else pcAt e.link 109) ∧
      t.regs = u.regs.set .r11 (nv (nodeRec (dOf m a) i).kind) ∧ t.mem = u.mem ∧ t.ms = none := by
  have room := h.room.1
  have rdk : u.mem.readSize .q (u.regs.get .r14 + 0) = nv (nodeRec (dOf m a) i).kind := by
    rw [r14, add0, nodeAddr_eq]
    have := h.node_u64 c.keep i hi 0 (by omega)
    rw [Nat.add_zero] at this
    exact this
  have e1 : X86.step (ld .r11 .r14 0 3) u =
      {u with regs := u.regs.set .r11 (nv (nodeRec (dOf m a) i).kind), rip := u.rip + BitVec.ofNat 64 3} := by
    rw [ld, movLoad_step u c.live, rdk]
  obtain ⟨tr1, p1⟩ := jump_piece e room 96 _ h3a_listed u pc c.live (c.text h) rfl rfl c.rsp
  rw [ld, accessOf_load, r14, add0, ← ld] at p1
  have f_rip : (X86.step (ld .r11 .r14 0 3) u).rip = pcAt e.link 99 := by rw [e1, pc]; exact pc_next e.link 96 3
  have f_live : (X86.step (ld .r11 .r14 0 3) u).ms = none := by rw [e1]; exact c.live
  have f_rsp : (X86.step (ld .r11 .r14 0 3) u).regs.get .rsp = nv (sp e) := by rw [e1]; simp [c.rsp]
  have f_regs : (X86.step (ld .r11 .r14 0 3) u).regs = u.regs.set .r11 (nv (nodeRec (dOf m a) i).kind) := by rw [e1]
  have f_mem : (X86.step (ld .r11 .r14 0 3) u).mem = u.mem := by rw [e1]
  have f_text : TextLoaded e.link (X86.step (ld .r11 .r14 0 3) u).mem := by rw [f_mem]; exact c.text h
  generalize X86.step (ld .r11 .r14 0 3) u = u1 at p1 f_rip f_live f_text f_rsp f_regs f_mem
  obtain ⟨tr2, t2, p2, g2, m2, l2, r2⟩ := flag_jump' e room h.adm.valid 99 (cmpI .r11 2) .be 0x213 6 h3b_listed 640
    (by decide) (by decide +kernel) u1 f_rip f_live f_text f_rsp rfl rfl _ _ (cmpRegImm_step u1 f_live .r11 2 4)
  have acc : accessOf (cmpI .r11 2) u1 = [] := by
    simp [accessOf, cmpI, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  rw [acc] at p2
  refine ⟨_, t2, by simpa [rd] using p1.append p2, ?_, by rw [g2, f_regs], by rw [m2, f_mem], l2⟩
  rw [r2]
  simp only [be_sub, f_regs, Regs.get_set_same]
  have hkind : (nodeRec (dOf m a) i).kind < 2 ^ 64 := u64_lt _ _
  rw [nv_toNat hkind, show (2 : Val).toNat = 2 from rfl]
  by_cases hb : (nodeRec (dOf m a) i).kind ≤ 2 <;> simp [hb, kindBoolean] <;> rfl

/-- Offset 109: the length step test. -/
theorem seg_h4 {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 109) (step : Nat)
    (r10 : u.regs.get .r10 = nv step) (hs : step < 2 ^ 64) :
    ∃ tr t, Piece e u t tr [] 2 ∧ t.rip = (if step = stepLength then pcAt e.link 115 else pcAt e.link 172) ∧
      t.regs = u.regs ∧ t.mem = u.mem ∧ t.ms = none := by
  have room := h.room.1
  obtain ⟨tr, p⟩ := flag_jump e room h.adm.valid 109 (cmpI .r10 0xffffffffffffffff) .ne 0x39 2 h4_listed 172
    (by decide) (by decide +kernel) u pc c.live (c.text h) c.rsp rfl rfl _ _ (cmpRegImm_step _ c.live .r10 _ 4)
  refine ⟨tr, _, p, ?_, rfl, rfl, c.live⟩
  by_cases hl : step = stepLength
  · simp only [ne_sub, r10]
    subst hl; simp; rfl
  · have : nv step ≠ 0xffffffffffffffff := by
      intro e'; apply hl
      have := congrArg BitVec.toNat e'
      rw [nv_toNat hs] at this; exact this
    rw [if_pos (by simp only [ne_sub, r10, this, decide_false, Bool.not_false]), if_neg hl]

end

end Ssz.X86_64.ssz_get_generalized_index
