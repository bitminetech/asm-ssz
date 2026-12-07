import SszProofs.X86_64.ssz_deserialize.ZeroFill

/-! The size check between the passes (offsets 0x17c to 0x199): `rdi = value`; for a variable-size
type `value.size` against the measured size `sz` (`BUFFER_TOO_SMALL` at 0x2bc when smaller), then
`rdi = value + 8`. A fixed-size type goes straight to 0x199 with `rdi = value`. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsz dsr jbI leaZ jcc8 jcc32 jmp8 jmp32 callI cmpRI cmpRR testRR movImmD zeroR15 subRR addRI8 preD ctxD topA fixChk argD fixB fixE fixT varB varE varT endB l_enter_s l_pre_s l_jb_s l_ctx_s l_top_s l_je_s l_chk_s l_jne5_s l_c28_s l_fixB_s l_fixCall_s l_fixE_s l_fixT_s l_varB_s l_varCall_s l_varE_s l_varT_s l_end_s l_zero_s l_ok_s l_leave_s l_ret_s size_s sizeChk zeroL wrB l_enter_r l_pre_r l_jb_r l_ctx_r l_top_r l_je_r l_chk_r l_jne5_r l_c28_r l_fixB_r l_fixCall_r l_fixE_r l_fixT_r l_varB_r l_varCall_r l_varE_r l_varT_r l_end_r l_zero_r l_sizeChk_r l_jb2_r l_zeroL_r l_wr_r l_top2_r l_je2_r l_chk2_r l_jne52_r l_c282_r l_fixB2_r l_fixCall2_r l_fixE2_r l_fixT2_r l_varB2_r l_varCall2_r l_varE2_r l_varT2_r l_end2_r l_zero2_r l_leave_r l_ret_r size_r ctx_plain arg_plain leaZ_step ctxN ctxM1 ctxF ctxM ctx_facts ctx_access ctx_rsp ctx_straight arg_facts arg_access arg_rsp arg_straight pre_plain pre_facts pre_access pre_rsp pre_straight topT topT_plain leaIdx1_step topS topC topM topT_facts topT_access topT_rsp topT_straight fixB_plain varB_plain fixM1 fixM varM fixB_facts varB_facts fixB_access varB_access fixB_rsp varB_rsp fixB_straight varB_straight )
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld stR movR leaI)
open Ssz.X86_64.ssz_hash_tree_root (addRR imulI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)
open Ssz.X86_64.ssz_hash_tree_root (movE)

def cI0 : Instr := movR .rdi .r14
def cI1 : Instr := Ssz.X86_64.ssz_level_root.cmpMI .r12 0x18 0 6
def cI2 : Instr := jcc8 .ne 0x12
def cI3 : Instr := ld .rax .r14 0 3
def cI4 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 0x30}), 5⟩
def cI5 : Instr := jcc32 .b 0x127
def cI6 : Instr := addRI8 .rdi 8

theorem l_cI0 : listed dsr 0x17c [cI0] = true := by decide +kernel
theorem l_cI1 : listed dsr 0x17f [cI1] = true := by decide +kernel
theorem l_cI2 : listed dsr 0x185 [cI2] = true := by decide +kernel
theorem l_cI3 : listed dsr 0x187 [cI3] = true := by decide +kernel
theorem l_cI4 : listed dsr 0x18a [cI4] = true := by decide +kernel
theorem l_cI5 : listed dsr 0x18f [cI5] = true := by decide +kernel
theorem l_cI6 : listed dsr 0x195 [cI6] = true := by decide +kernel
theorem l_err1 : listed dsr 0x2bc [movE] = true := by decide +kernel

theorem c_t2 (link : Link) : pcOf dsr link 0x185 + BitVec.ofNat 64 2 + 0x12 = pcOf dsr link 0x199 :=
  pcOf_jump dsr link 0x185 2 0x199 0x12 (by decide +kernel)
theorem c_t5 (link : Link) : pcOf dsr link 0x18f + BitVec.ofNat 64 6 + 0x127 = pcOf dsr link 0x2bc :=
  pcOf_jump dsr link 0x18f 6 0x2bc 0x127 (by decide +kernel)

theorem ZS.flags {e : Env} {m : Bytes} {a : Args} {X : Address → Prop} {sz j : Nat} {rd : Val} {u : Cpu}
    (hu : ZS e m a X sz j rd u) (f : Flags) (hf : f.df = false) (len : Nat) :
    ZS e m a X sz (j + len) rd {u with rip := u.rip + BitVec.ofNat 64 len, flags := f} :=
  ⟨hu.live, hf, by show u.rip + _ = _; rw [hu.rip, pcOf_next], hu.rsp, hu.rbx, hu.r12, hu.r13, hu.r14, hu.rbp,
    hu.rdi, hu.mm, hu.size⟩

theorem ZS.rax {e : Env} {m : Bytes} {a : Args} {X : Address → Prop} {sz j : Nat} {rd : Val} {u : Cpu}
    (hu : ZS e m a X sz j rd u) (v : Val) (f : Flags) (hf : f.df = false) (len : Nat) :
    ZS e m a X sz (j + len) rd {u with regs := u.regs.set .rax v, rip := u.rip + BitVec.ofNat 64 len, flags := f} :=
  ⟨hu.live, hf, by show u.rip + _ = _; rw [hu.rip, pcOf_next],
    by show (u.regs.set .rax v).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rsp,
    by show (u.regs.set .rax v).get .rbx = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rbx,
    by show (u.regs.set .rax v).get .r12 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r12,
    by show (u.regs.set .rax v).get .r13 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r13,
    by show (u.regs.set .rax v).get .r14 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r14,
    by show (u.regs.set .rax v).get .rbp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rbp,
    by show (u.regs.set .rax v).get .rdi = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rdi,
    hu.mm, hu.size⟩

theorem ZS.setRdi {e : Env} {m : Bytes} {a : Args} {X : Address → Prop} {sz j : Nat} {rd : Val} {u : Cpu}
    (hu : ZS e m a X sz j rd u) (v rd' : Val) (hv : v = rd') (f : Flags) (hf : f.df = false) (len : Nat) :
    ZS e m a X sz (j + len) rd' {u with regs := u.regs.set .rdi v, rip := u.rip + BitVec.ofNat 64 len, flags := f} :=
  ⟨hu.live, hf, by show u.rip + _ = _; rw [hu.rip, pcOf_next],
    by show (u.regs.set .rdi v).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rsp,
    by show (u.regs.set .rdi v).get .rbx = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rbx,
    by show (u.regs.set .rdi v).get .r12 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r12,
    by show (u.regs.set .rdi v).get .r13 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r13,
    by show (u.regs.set .rdi v).get .r14 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r14,
    by show (u.regs.set .rdi v).get .rbp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rbp,
    by show (u.regs.set .rdi v).get .rdi = _; rw [Regs.get_set_same, hv],
    hu.mm, hu.size⟩

theorem ZS.jump {e : Env} {m : Bytes} {a : Args} {X : Address → Prop} {sz j : Nat} {rd : Val} {u : Cpu}
    (hu : ZS e m a X sz j rd u) (j' : Nat) : ZS e m a X sz j' rd {u with rip := pcOf dsr e.link j'} :=
  ⟨hu.live, hu.df, rfl, hu.rsp, hu.rbx, hu.r12, hu.r13, hu.r14, hu.rbp, hu.rdi, hu.mm, hu.size⟩

open Crypto.ARM64.Imported (DataAccess)

def capacityReads (e : Env) (m : Bytes) (a : Args) : List DataAccess :=
  [⟨false, nv (rootAddr m a + 24), 8⟩, ⟨false, nv a.value, 8⟩, ⟨false, SP e + 0x30, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {X : Address → Prop} {sz j : Nat} {rd : Val}

theorem zsone {u : Cpu} (hu : ZS e m a X sz j rd u) (i : Instr) (hl : listed dsr j [i] = true)
    (hr : Crypto.X86_64.isReturn i = false) (hc : isCall i = false)
    (hs : SafeAcc e (Allowed e m a) (accessOf i u)) : SPiece e m a u (X86.step i u) [(u.rip, i)] 1 :=
  one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines]) j i hl u hu.rip hu.live
    (h.mm_text hu.mm) hr hc hs (by rw [hu.rsp]; exact h.dsp)

/-- `mov rdi, r14` and the compare of `ssz_size` with 0. -/
theorem scHeadObserved {u : Cpu} (hu : ZS e m a X sz 0x17c rd u) (hb : Big m a) :
    ∃ tr w, SPiece e m a u w tr 2 ∧ ZS e m a X sz 0x185 (nv a.value) w ∧
      Cc.ne.eval w.flags = decide ((rootNode m a.type).sszSize ≠ 0) ∧
      FillObs e u tr [⟨false, nv (rootAddr m a + 24), 8⟩] := by
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have s0 : X86.step cI0 u = {u with regs := u.regs.set .rdi (u.regs.get .r14), rip := u.rip + BitVec.ofNat 64 3} :=
    movReg_step u hu.live .rdi .r14 3
  have hu1 : ZS e m a X sz 0x17f (nv a.value) (X86.step cI0 u) := by
    rw [s0]; exact ZS.setRdi hu _ _ hu.r14 u.flags hu.df 3
  have p1 := h.zsone hu cI0 l_cI0 rfl rfl (by simp [cI0, movR, accessOf_movReg, safeAcc_nil])
  have s1 := Ssz.X86_64.ssz_level_root.cmpMId_step (X86.step cI0 u) hu1.live .r12 0x18 0 6
  have rs : (X86.step cI0 u).mem.readSize .q ((X86.step cI0 u).regs.get .r12 + 0x18) =
      nv (rootNode m a.type).sszSize := by
    rw [hu1.r12, ofNat_add_lit, s0]
    show u.mem.readSize .q (nv (rootAddr m a + 24)) = _
    rw [h.root_word hu.mm 24 (by omega), h.rootNode_eq]; rfl
  have p2 := h.zsone hu1 cI1 l_cI1 rfl rfl (by
    rw [show accessOf cI1 (X86.step cI0 u) = [⟨false, (X86.step cI0 u).regs.get .r12 + 0x18, 8⟩] from
      Ssz.X86_64.ssz_level_root.accessOf_cmpMId _ _ _ _ _, hu1.r12, ofNat_add_lit]
    intro acc hacc j hj
    simp only [List.mem_singleton] at hacc; subst hacc
    simp only at hj ⊢
    right; right
    simp only [Allowed, Bool.false_eq_true, if_false]
    rw [nv_nv]
    exact Or.inl (h.desc_r _ (by omega) (by omega)))
  have sl : (rootNode m a.type).sszSize < 2 ^ 64 := by
    rw [h.rootNode_eq]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have o1 : FillObs e u [(u.rip, cI0)] [] := .one (by simp [cI0, movR, accessOf_movReg]) (by rfl)
  have o2 : FillObs e (X86.step cI0 u) [((X86.step cI0 u).rip, cI1)]
      [⟨false, nv (rootAddr m a + 24), 8⟩] := by
    apply FillObs.one
    · rw [show accessOf cI1 (X86.step cI0 u) = [⟨false, (X86.step cI0 u).regs.get .r12 + 0x18, 8⟩] from
        Ssz.X86_64.ssz_level_root.accessOf_cmpMId _ _ _ _ _, hu1.r12, ofNat_add_lit]
    · rfl
  refine ⟨_, _, p1.append p2, ?_, ?_, FillObs.append p1 p2 o1 o2⟩
  · show ZS e m a X sz 0x185 (nv a.value) (X86.step cI1 (X86.step cI0 u))
    rw [show X86.step cI1 (X86.step cI0 u) = _ from s1]
    exact ZS.flags hu1 _ (by rw [df_sub]; exact hu1.df) 6
  · show Cc.ne.eval (X86.step cI1 (X86.step cI0 u)).flags = _
    rw [show X86.step cI1 (X86.step cI0 u) = _ from s1]
    show Cc.ne.eval (Flags.sub .q _ _ _) = _
    rw [rs, ssz_value_level.ne_sub]
    by_cases c : (rootNode m a.type).sszSize = 0
    · simp [c]
    · have nz : nv (rootNode m a.type).sszSize ≠ (0#64 : Val) := fun c' => c ((nv_eq_zero _ sl).mp c')
      simp [nz, c]

/-- A fixed-size type: straight to 0x199 with `rdi = value`. -/
theorem scFixedObserved {u : Cpu} (hu : ZS e m a X sz 0x17c rd u) (hb : Big m a) (hs : (rootNode m a.type).sszSize ≠ 0) :
    ∃ tr w, SPiece e m a u w tr 3 ∧ ZE e m a X a.value sz w ∧
      FillObs e u tr [⟨false, nv (rootAddr m a + 24), 8⟩] := by
  obtain ⟨tr1, w1, p1, hw1, ev, o1⟩ := h.scHeadObserved hu hb
  have ev' : Cc.ne.eval w1.flags = true := by rw [ev]; simp [hs]
  have cn := zcan h.adm.valid 0x199 (by decide +kernel)
  have st : X86.step cI2 w1 = {w1 with rip := pcOf dsr e.link 0x199} := by
    have := jcc_taken w1 hw1.live .ne 0x12 2 ev' (by rw [hw1.rip, c_t2]; exact cn)
    unfold cI2 jcc8; rw [this, hw1.rip, c_t2]
  have p2 := h.zsone hw1 cI2 l_cI2 rfl rfl (by simp [cI2, jcc8, accessOf_jcc, safeAcc_nil])
  have o2 : FillObs e w1 [(w1.rip, cI2)] [] := .one (by simp [cI2, jcc8, accessOf_jcc]) (by rfl)
  refine ⟨_, _, p1.append p2, ?_, ?_⟩
  · rw [st]; exact ZS.jump hw1 0x199
  · simpa only [List.append_nil] using FillObs.append p1 p2 o1 o2

/-- For a variable-size type the value extent is the `size` field, at least 8 bytes. -/
theorem val8 (hs : (rootNode m a.type).sszSize = 0) : a.value + 8 ≤ 2 ^ 64 ∧ Ssz.Contract.Deserialize.valueExtent m a = u64At m a.value := by
  have e := h.entry
  have ve : Ssz.Contract.Deserialize.valueExtent m a = u64At m a.value := by unfold Ssz.Contract.Deserialize.valueExtent Ssz.Contract.Deserialize.root; rw [if_pos hs]
  have c5 := e.2.2.2.2.1 hs
  have c6 := e.2.2.2.2.2.1
  rw [ve] at c6
  exact ⟨by omega, ve⟩

/-- Variable size: the first five instructions, to the `jb`. -/
theorem scVarObserved {u : Cpu} (hu : ZS e m a X sz 0x17c rd u) (hb : Big m a) (hs : (rootNode m a.type).sszSize = 0)
    (hv : ∀ j < 8, ¬X (nv (a.value + j))) (hsz : sz < 2 ^ 64) :
    ∃ tr w, SPiece e m a u w tr 5 ∧ ZS e m a X sz 0x18f (nv a.value) w ∧
      Cc.b.eval w.flags = decide (u64At m a.value < sz) ∧ FillObs e u tr (capacityReads e m a) := by
  obtain ⟨v8, _⟩ := h.val8 hs
  have rm := h.room
  have dsp := h.dsp
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  obtain ⟨tr1, w1, p1, hw1, ev, o1⟩ := h.scHeadObserved hu hb
  have ev' : Cc.ne.eval w1.flags = false := by rw [ev]; simp [hs]
  have st2 : X86.step cI2 w1 = {w1 with rip := w1.rip + BitVec.ofNat 64 2} := by
    unfold cI2 jcc8; exact jcc_not w1 hw1.live .ne 0x12 2 ev'
  have hw2 : ZS e m a X sz 0x187 (nv a.value) (X86.step cI2 w1) := by
    rw [st2]; exact ZS.flags hw1 w1.flags hw1.df 2
  have p2 := h.zsone hw1 cI2 l_cI2 rfl rfl (by simp [cI2, jcc8, accessOf_jcc, safeAcc_nil])
  -- ld rax, (r14)
  have s3 := movLoad_step (X86.step cI2 w1) hw2.live .rax .r14 0 3
  have rd3 : (X86.step cI2 w1).mem.readSize .q ((X86.step cI2 w1).regs.get .r14 + 0) = nv (u64At m a.value) := by
    rw [hw2.r14, show nv a.value + (0 : Val) = nv a.value from BitVec.add_zero _]
    apply h.u64_mm hw2.mm a.value
    intro j hj
    refine ⟨fun st => h.readable_not_stack (p := nv (a.value + j)) (Or.inr (Or.inr (Or.inr (Or.inr ?_)))) st, hv j hj⟩
    unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
  have hw3 : ZS e m a X sz 0x18a (nv a.value) (X86.step cI3 (X86.step cI2 w1)) := by
    show ZS e m a X sz 0x18a (nv a.value) (X86.step ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 0}), 3⟩ _)
    rw [s3]; exact ZS.rax hw2 _ _ hw2.df 3
  have p3 := h.zsone hw2 cI3 l_cI3 rfl rfl (by
    rw [show accessOf cI3 (X86.step cI2 w1) = [⟨false, (X86.step cI2 w1).regs.get .r14 + 0, 8⟩] by
      simp [cI3, ld, accessOf_load], hw2.r14, show nv a.value + (0 : Val) = nv a.value from BitVec.add_zero _]
    intro acc hacc j hj
    simp only [List.mem_singleton] at hacc; subst hacc
    simp only at hj ⊢
    right; right
    simp only [Allowed, Bool.false_eq_true, if_false]
    rw [nv_nv]
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))))))
  -- cmp rax, 0x30(rsp)
  have s4 := Ssz.X86_64.MerkleSteps.cmpRM_step (X86.step cI3 (X86.step cI2 w1)) hw3.live .rax .rsp 0x30 5
  have rd4 : (X86.step cI3 (X86.step cI2 w1)).mem.readSize .q ((X86.step cI3 (X86.step cI2 w1)).regs.get .rsp + 0x30) = nv sz := by
    rw [hw3.rsp, spv, ofNat_add_lit]
    have := hw3.size
    rw [spv, ofNat_add_lit] at this
    exact this
  have rax4 : (X86.step cI3 (X86.step cI2 w1)).regs.get .rax = nv (u64At m a.value) := by
    show (X86.step ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 0}), 3⟩ _).regs.get .rax = _
    rw [s3]; show ((X86.step cI2 w1).regs.set .rax _).get .rax = _
    rw [Regs.get_set_same, rd3]
  have hw4 : ZS e m a X sz 0x18f (nv a.value) (X86.step cI4 (X86.step cI3 (X86.step cI2 w1))) := by
    show ZS e m a X sz 0x18f (nv a.value) (X86.step ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 0x30}), 5⟩ _)
    rw [s4]; exact ZS.flags hw3 _ (by rw [df_sub]; exact hw3.df) 5
  have p4 := h.zsone hw3 cI4 l_cI4 rfl rfl (by
    rw [show accessOf cI4 (X86.step cI3 (X86.step cI2 w1)) =
      [⟨false, (X86.step cI3 (X86.step cI2 w1)).regs.get .rsp + 0x30, 8⟩] by
      simp [cI4, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes],
      hw3.rsp, spv, ofNat_add_lit]
    intro acc hacc j hj
    simp only [List.mem_singleton] at hacc; subst hacc
    simp only at hj ⊢
    left
    rw [nv_nv]
    exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
  have ul : u64At m a.value < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have o2 : FillObs e w1 [(w1.rip, cI2)] [] := .one (by simp [cI2, jcc8, accessOf_jcc]) (by rfl)
  have o3 : FillObs e (X86.step cI2 w1) [((X86.step cI2 w1).rip, cI3)] [⟨false, nv a.value, 8⟩] := by
    apply FillObs.one
    · rw [show accessOf cI3 (X86.step cI2 w1) = [⟨false, (X86.step cI2 w1).regs.get .r14 + 0, 8⟩] by
        simp [cI3, ld, accessOf_load], hw2.r14, show nv a.value + (0 : Val) = nv a.value from BitVec.add_zero _]
    · rfl
  have o4 : FillObs e (X86.step cI3 (X86.step cI2 w1))
      [((X86.step cI3 (X86.step cI2 w1)).rip, cI4)] [⟨false, SP e + 0x30, 8⟩] := by
    apply FillObs.one
    · rw [show accessOf cI4 (X86.step cI3 (X86.step cI2 w1)) =
        [⟨false, (X86.step cI3 (X86.step cI2 w1)).regs.get .rsp + 0x30, 8⟩] by
        simp [cI4, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes],
        hw3.rsp]
    · rfl
  have o12 := FillObs.append p1 p2 o1 o2
  have o123 := FillObs.append (p1.append p2) p3 o12 o3
  refine ⟨_, _, (((p1.append p2).append p3).append p4), hw4, ?_,
    FillObs.append ((p1.append p2).append p3) p4 o123 o4⟩
  show Cc.b.eval (X86.step cI4 (X86.step cI3 (X86.step cI2 w1))).flags = _
  rw [show X86.step cI4 (X86.step cI3 (X86.step cI2 w1)) = _ from s4]
  show (Flags.sub .q _ _ _).cf = _
  rw [ssz_value_level.sub_cf, rax4, rd4, toNat_ofNat_lt ul, toNat_ofNat_lt hsz]

/-- Variable size, `value.size < sz`: `jb` is taken, to 0x2bc (`BUFFER_TOO_SMALL`). -/
theorem scSmallObserved {u : Cpu} (hu : ZS e m a X sz 0x17c rd u) (hb : Big m a) (hs : (rootNode m a.type).sszSize = 0)
    (hv : ∀ j < 8, ¬X (nv (a.value + j))) (hsz : sz < 2 ^ 64) (hlt : u64At m a.value < sz) :
    ∃ tr w, SPiece e m a u w tr 6 ∧ ZS e m a X sz 0x2bc (nv a.value) w ∧
      FillObs e u tr (capacityReads e m a) := by
  obtain ⟨tr1, w1, p1, hw1, ev, o1⟩ := h.scVarObserved hu hb hs hv hsz
  have ev' : Cc.b.eval w1.flags = true := by rw [ev]; simp [hlt]
  have cn := zcan h.adm.valid 0x2bc (by decide +kernel)
  have st : X86.step cI5 w1 = {w1 with rip := pcOf dsr e.link 0x2bc} := by
    have := jcc_taken w1 hw1.live .b 0x127 6 ev' (by rw [hw1.rip, c_t5]; exact cn)
    unfold cI5 jcc32; rw [this, hw1.rip, c_t5]
  have p2 := h.zsone hw1 cI5 l_cI5 rfl rfl (by simp [cI5, jcc32, accessOf_jcc, safeAcc_nil])
  have o2 : FillObs e w1 [(w1.rip, cI5)] [] := .one (by simp [cI5, jcc32, accessOf_jcc]) (by rfl)
  refine ⟨_, _, p1.append p2, ?_, ?_⟩
  · rw [st]; exact ZS.jump hw1 0x2bc
  · simpa only [List.append_nil] using FillObs.append p1 p2 o1 o2

/-- Variable size, `sz ≤ value.size`: `jb` falls through, `rdi = value + 8`, to 0x199. -/
theorem scBigObserved {u : Cpu} (hu : ZS e m a X sz 0x17c rd u) (hb : Big m a) (hs : (rootNode m a.type).sszSize = 0)
    (hv : ∀ j < 8, ¬X (nv (a.value + j))) (hsz : sz < 2 ^ 64) (hge : ¬u64At m a.value < sz) :
    ∃ tr w, SPiece e m a u w tr 7 ∧ ZE e m a X (a.value + 8) sz w ∧
      FillObs e u tr (capacityReads e m a) := by
  obtain ⟨tr1, w1, p1, hw1, ev, o1⟩ := h.scVarObserved hu hb hs hv hsz
  have ev' : Cc.b.eval w1.flags = false := by rw [ev]; simp [hge]
  have st : X86.step cI5 w1 = {w1 with rip := w1.rip + BitVec.ofNat 64 6} := by
    unfold cI5 jcc32; exact jcc_not w1 hw1.live .b 0x127 6 ev'
  have hw2 : ZS e m a X sz 0x195 (nv a.value) (X86.step cI5 w1) := by
    rw [st]; exact ZS.flags hw1 w1.flags hw1.df 6
  have p2 := h.zsone hw1 cI5 l_cI5 rfl rfl (by simp [cI5, jcc32, accessOf_jcc, safeAcc_nil])
  have s6 := addRI_step (X86.step cI5 w1) hw2.live .rdi 8 4
  have hw3 : ZS e m a X sz 0x199 (nv (a.value + 8)) (X86.step cI6 (X86.step cI5 w1)) := by
    show ZS e m a X sz 0x199 (nv (a.value + 8)) (X86.step ⟨.bin .add .q (.reg .rdi) (.imm 8), 4⟩ _)
    rw [s6]
    exact ZS.setRdi hw2 _ _ (by rw [hw2.rdi, ofNat_add_lit]) _ (by rw [df_add]; exact hw2.df) 4
  have p3 := h.zsone hw2 cI6 l_cI6 rfl rfl (by simp [cI6, addRI8, accessOf_binRegImm, safeAcc_nil])
  have o2 : FillObs e w1 [(w1.rip, cI5)] [] := .one (by simp [cI5, jcc32, accessOf_jcc]) (by rfl)
  have o3 : FillObs e (X86.step cI5 w1) [((X86.step cI5 w1).rip, cI6)] [] :=
    .one (by simp [cI6, addRI8, accessOf_binRegImm]) (by rfl)
  refine ⟨_, _, (p1.append p2).append p3, hw3, ?_⟩
  simpa only [List.append_nil] using FillObs.append (p1.append p2) p3 (FillObs.append p1 p2 o1 o2) o3

theorem sc_head {u : Cpu} (hu : ZS e m a X sz 0x17c rd u) (hb : Big m a) :
    ∃ tr w, SPiece e m a u w tr 2 ∧ ZS e m a X sz 0x185 (nv a.value) w ∧
      Cc.ne.eval w.flags = decide ((rootNode m a.type).sszSize ≠ 0) := by
  obtain ⟨tr, w, run, state, cond, _⟩ := h.scHeadObserved hu hb
  exact ⟨tr, w, run, state, cond⟩

theorem sc_fixed {u : Cpu} (hu : ZS e m a X sz 0x17c rd u) (hb : Big m a) (hs : (rootNode m a.type).sszSize ≠ 0) :
    ∃ tr w, SPiece e m a u w tr 3 ∧ ZE e m a X a.value sz w := by
  obtain ⟨tr, w, run, state, _⟩ := h.scFixedObserved hu hb hs
  exact ⟨tr, w, run, state⟩

theorem sc_var_pre {u : Cpu} (hu : ZS e m a X sz 0x17c rd u) (hb : Big m a) (hs : (rootNode m a.type).sszSize = 0)
    (hv : ∀ j < 8, ¬X (nv (a.value + j))) (hsz : sz < 2 ^ 64) :
    ∃ tr w, SPiece e m a u w tr 5 ∧ ZS e m a X sz 0x18f (nv a.value) w ∧
      Cc.b.eval w.flags = decide (u64At m a.value < sz) := by
  obtain ⟨tr, w, run, state, cond, _⟩ := h.scVarObserved hu hb hs hv hsz
  exact ⟨tr, w, run, state, cond⟩

theorem sc_small {u : Cpu} (hu : ZS e m a X sz 0x17c rd u) (hb : Big m a) (hs : (rootNode m a.type).sszSize = 0)
    (hv : ∀ j < 8, ¬X (nv (a.value + j))) (hsz : sz < 2 ^ 64) (hlt : u64At m a.value < sz) :
    ∃ tr w, SPiece e m a u w tr 6 ∧ ZS e m a X sz 0x2bc (nv a.value) w := by
  obtain ⟨tr, w, run, state, _⟩ := h.scSmallObserved hu hb hs hv hsz hlt
  exact ⟨tr, w, run, state⟩

theorem sc_big {u : Cpu} (hu : ZS e m a X sz 0x17c rd u) (hb : Big m a) (hs : (rootNode m a.type).sszSize = 0)
    (hv : ∀ j < 8, ¬X (nv (a.value + j))) (hsz : sz < 2 ^ 64) (hge : ¬u64At m a.value < sz) :
    ∃ tr w, SPiece e m a u w tr 7 ∧ ZE e m a X (a.value + 8) sz w := by
  obtain ⟨tr, w, run, state, _⟩ := h.scBigObserved hu hb hs hv hsz hge
  exact ⟨tr, w, run, state⟩

end Setup

end Ssz.X86_64.ssz_deserialize
