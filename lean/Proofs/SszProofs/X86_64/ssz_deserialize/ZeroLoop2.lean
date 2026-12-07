import SszProofs.X86_64.ssz_deserialize.ZeroLoop

/-! The two zero loops as pieces, by induction on the bytes that remain. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsz dsr jbI leaZ jcc8 jcc32 jmp8 jmp32 callI cmpRI cmpRR testRR movImmD zeroR15 subRR addRI8 preD ctxD topA fixChk argD fixB fixE fixT varB varE varT endB l_enter_s l_pre_s l_jb_s l_ctx_s l_top_s l_je_s l_chk_s l_jne5_s l_c28_s l_fixB_s l_fixCall_s l_fixE_s l_fixT_s l_varB_s l_varCall_s l_varE_s l_varT_s l_end_s l_zero_s l_ok_s l_leave_s l_ret_s size_s sizeChk zeroL wrB l_enter_r l_pre_r l_jb_r l_ctx_r l_top_r l_je_r l_chk_r l_jne5_r l_c28_r l_fixB_r l_fixCall_r l_fixE_r l_fixT_r l_varB_r l_varCall_r l_varE_r l_varT_r l_end_r l_zero_r l_sizeChk_r l_jb2_r l_zeroL_r l_wr_r l_top2_r l_je2_r l_chk2_r l_jne52_r l_c282_r l_fixB2_r l_fixCall2_r l_fixE2_r l_fixT2_r l_varB2_r l_varCall2_r l_varE2_r l_varT2_r l_end2_r l_zero2_r l_leave_r l_ret_r size_r ctx_plain arg_plain leaZ_step ctxN ctxM1 ctxF ctxM ctx_facts ctx_access ctx_rsp ctx_straight arg_facts arg_access arg_rsp arg_straight pre_plain pre_facts pre_access pre_rsp pre_straight topT topT_plain leaIdx1_step topS topC topM topT_facts topT_access topT_rsp topT_straight fixB_plain varB_plain fixM1 fixM varM fixB_facts varB_facts fixB_access varB_access fixB_rsp varB_rsp fixB_straight varB_straight )
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld stR movR leaI)
open Ssz.X86_64.ssz_hash_tree_root (addRR imulI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

open Crypto.ARM64.Imported (DataAccess)

def FillObs (e : Env) (u : Cpu) (tr : List (Val × Instr)) (accesses : List DataAccess) : Prop :=
  accessList (observe u (tr.map Prod.snd)) = accesses ∧
    Machine.calls e.link (observe u (tr.map Prod.snd)) = []

def zeroAccesses (stride : Nat) : Nat → Nat → List DataAccess
  | _, 0 => []
  | p, n + 1 => ⟨true, nv p, stride⟩ :: zeroAccesses stride (p + stride) n

theorem FillObs.one {e : Env} {u : Cpu} {i : Instr} {j : Val} {ls : List DataAccess}
    (access : accessOf i u = ls) (call : callName e.link u i = none) : FillObs e u [(j, i)] ls := by
  constructor
  · simpa [accessList, observe] using access
  · simp [Machine.calls, observe, call]

theorem FillObs.append {e : Env} {m : Bytes} {a : Args} {u w g : Cpu}
    {x y : List (Val × Instr)} {n k : Nat} {A B : List DataAccess}
    (px : SPiece e m a u w x n) (_ : SPiece e m a w g y k)
    (ox : FillObs e u x A) (oy : FillObs e w y B) :
    FillObs e u (x ++ y) (A ++ B) := by
  rcases ox with ⟨a₁, c₁⟩
  rcases oy with ⟨a₂, c₂⟩
  unfold FillObs
  rw [List.map_append, observe_append, Run.final px.run]
  constructor
  · simp only [accessList, List.flatMap_append] at *
    rw [a₁, a₂]
  · rw [calls_append, c₁, c₂]
    rfl

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {X : Address → Prop} {M0 : Mem} {s0 hi : Nat}

/-- The head of the 8-byte loop: `rax = hi - q`, compared with 8. -/
theorem z1_cmpObserved {q : Nat} {u : Cpu} (hu : ZL e m a X M0 s0 hi 0x1a1 q q u) (hq : q ≤ hi) (hh : hi < 2 ^ 64) :
    ∃ tr w, SPiece e m a u w tr 3 ∧ ZL e m a X M0 s0 hi 0x1ab q q w ∧ Cc.b.eval w.flags = decide (hi - q < 8) ∧ FillObs e u tr [] := by
  have s1 : X86.step zI2 u = {u with regs := u.regs.set .rax (u.regs.get .rdx), rip := u.rip + BitVec.ofNat 64 3} :=
    movReg_step u hu.live .rax .rdx 3
  have hu1 : ZL e m a X M0 s0 hi 0x1a4 q q (X86.step zI2 u) := by
    rw [s1]; exact ZL.rax hu _ u.flags hu.df 3
  have p1 := h.zone hu zI2 l_zI2 rfl rfl (by simp [zI2, movR, accessOf_movReg, safeAcc_nil])
  have s2 : X86.step zI3 (X86.step zI2 u) = {X86.step zI2 u with
      regs := (X86.step zI2 u).regs.set .rax ((X86.step zI2 u).regs.get .rax - (X86.step zI2 u).regs.get .rdi),
      rip := (X86.step zI2 u).rip + BitVec.ofNat 64 3,
      flags := Flags.sub .q ((X86.step zI2 u).regs.get .rax) ((X86.step zI2 u).regs.get .rdi) (X86.step zI2 u).flags} :=
    Ssz.X86_64.ssz_decode_value.subRR_step (X86.step zI2 u) hu1.live .rax .rdi 3
  have hu2 : ZL e m a X M0 s0 hi 0x1a7 q q (X86.step zI3 (X86.step zI2 u)) := by
    rw [s2]; exact ZL.rax hu1 _ _ (by rw [df_sub]; exact hu1.df) 3
  have p2 := h.zone hu1 zI3 l_zI3 rfl rfl (by simp [zI3, subRR, accessOf_binRegReg, safeAcc_nil])
  have s3 := cmpRegImm_step (X86.step zI3 (X86.step zI2 u)) hu2.live .rax 8 4
  have hu3 : ZL e m a X M0 s0 hi 0x1ab q q (X86.step zI4 (X86.step zI3 (X86.step zI2 u))) := by
    show ZL e m a X M0 s0 hi 0x1ab q q (X86.step ⟨.bin .cmp .q (.reg .rax) (.imm 8), 4⟩ _)
    rw [s3]; exact ZL.flags hu2 _ (by rw [df_sub]; exact hu2.df) 4
  have p3 := h.zone hu2 zI4 l_zI4 rfl rfl (by simp [zI4, cmpRI, accessOf_binRegImm, safeAcc_nil])
  have o1 : FillObs e u [(u.rip, zI2)] [] :=
    .one (by simp [zI2, movR, accessOf_movReg]) (by rfl)
  have o2 : FillObs e (X86.step zI2 u) [((X86.step zI2 u).rip, zI3)] [] :=
    .one (by simp [zI3, subRR, accessOf_binRegReg]) (by rfl)
  have o3 : FillObs e (X86.step zI3 (X86.step zI2 u)) [((X86.step zI3 (X86.step zI2 u)).rip, zI4)] [] :=
    .one (by simp [zI4, cmpRI, accessOf_binRegImm]) (by rfl)
  refine ⟨_, _, (p1.append p2).append p3, hu3, ?_,
    FillObs.append (p1.append p2) p3 (FillObs.append p1 p2 o1 o2) o3⟩
  show Cc.b.eval (X86.step zI4 (X86.step zI3 (X86.step zI2 u))).flags = _
  rw [show X86.step zI4 (X86.step zI3 (X86.step zI2 u)) = _ from s3]
  show (Flags.sub .q _ _ _).cf = _
  rw [ssz_value_level.sub_cf, s2, s1]
  simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne, hu.rdx, hu.rdi]
  rw [nv_sub q hi hq hh, toNat_ofNat_lt (by omega)]
  rfl


/-- One round of the 8-byte loop: `8 ≤ hi - q`; seven instructions; back at 0x1a1 with `q + 8`. -/
theorem z1_iterObserved (hb : Big m a) {q : Nat} {u : Cpu} (hu : ZL e m a X M0 s0 hi 0x1a1 q q u) (hlo : s0 ≤ q) (hq : q + 8 ≤ hi)
    (hh : hi < 2 ^ 64) (hX : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → X p)
    (hnc : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → ¬CtxBytes a p) :
    ∃ tr w, SPiece e m a u w tr 7 ∧ ZL e m a X M0 s0 hi 0x1a1 (q + 8) (q + 8) w ∧ FillObs e u tr [⟨true, nv q, 8⟩] := by
  obtain ⟨tr1, w1, p1, hw1, ev, o1⟩ := h.z1_cmpObserved hu (by omega) hh
  have ev' : Cc.b.eval w1.flags = false := by rw [ev]; simp; omega
  -- jb not taken
  have st5 : X86.step zI5 w1 = {w1 with rip := w1.rip + BitVec.ofNat 64 2} := by
    unfold zI5 jcc8; exact jcc_not w1 hw1.live .b 0x0d 2 ev'
  have hw2 : ZL e m a X M0 s0 hi 0x1ad q q (X86.step zI5 w1) := by
    rw [st5]; exact ZL.flags hw1 w1.flags hw1.df 2
  have p2 := h.zone hw1 zI5 l_zI5 rfl rfl (by simp [zI5, jcc8, accessOf_jcc, safeAcc_nil])
  -- the zero store
  have addr : (X86.step zI5 w1).regs.get .rdi + 0 = BitVec.ofNat 64 q := by rw [hw2.rdi]; simp
  have st6 : X86.step zI6 (X86.step zI5 w1) = {X86.step zI5 w1 with
      mem := (X86.step zI5 w1).mem.writeSize .q ((X86.step zI5 w1).regs.get .rdi + 0) 0,
      rip := (X86.step zI5 w1).rip + BitVec.ofNat 64 7} := stImm_step (X86.step zI5 w1) hw2.live .rdi 0 0 7
  have inX (p : Val) (h1 : q ≤ p.toNat) (h2 : p.toNat < q + 8) : X p := hX p (by omega) (by omega)
  have inN (p : Val) (h1 : q ≤ p.toNat) (h2 : p.toNat < q + 8) : ¬CtxBytes a p := hnc p (by omega) (by omega)
  have hw3 : ZL e m a X M0 s0 hi 0x1b4 q (q + 8) (X86.step zI6 (X86.step zI5 w1)) := by
    rw [st6, addr]
    refine ⟨hw2.live, hw2.df, by show (X86.step zI5 w1).rip + _ = _; rw [hw2.rip, pcOf_next], hw2.rsp, hw2.rbx,
      hw2.r12, hw2.r13, hw2.r14, hw2.rbp, hw2.rdi, hw2.rdx, ?_, ?_⟩
    · exact h.mm_wq hb hw2.mm q (by omega) inX inN
    · exact hw2.zf.wq hlo (by omega)
  have p3 := h.zone hw2 zI6 l_zI6 rfl rfl (by
    rw [show accessOf zI6 (X86.step zI5 w1) = [⟨true, (X86.step zI5 w1).regs.get .rdi + 0, 8⟩] by
      simp [zI6, accessOf_stImm], addr]
    intro acc hacc j hj
    simp only [List.mem_singleton] at hacc; subst hacc
    simp only at hj ⊢
    right; right
    simp only [Allowed, if_true]
    exact hw2.mm.xw _ (inX _ (by rw [toNat_add_nat _ _ (by omega)]; omega) (by rw [toNat_add_nat _ _ (by omega)]; omega)))
  -- add rdi, 8
  have st7 := addRI_step (X86.step zI6 (X86.step zI5 w1)) hw3.live .rdi 8 4
  have hw4 : ZL e m a X M0 s0 hi 0x1b8 (q + 8) (q + 8) (X86.step zI7 (X86.step zI6 (X86.step zI5 w1))) := by
    show ZL e m a X M0 s0 hi 0x1b8 (q + 8) (q + 8) (X86.step ⟨.bin .add .q (.reg .rdi) (.imm 8), 4⟩ _)
    rw [st7]; exact ZL.rdi8 hw3 _ (by rw [df_add]; exact hw3.df) 4
  have p4 := h.zone hw3 zI7 l_zI7 rfl rfl (by simp [zI7, addRI8, accessOf_binRegImm, safeAcc_nil])
  -- jmp back
  have cn := zcan h.adm.valid 0x1a1 (by decide +kernel)
  have st8 : X86.step zI8 (X86.step zI7 (X86.step zI6 (X86.step zI5 w1))) =
      {X86.step zI7 (X86.step zI6 (X86.step zI5 w1)) with rip := pcOf dsr e.link 0x1a1} := by
    have := jmp_step (X86.step zI7 (X86.step zI6 (X86.step zI5 w1))) hw4.live 0xffffffffffffffe7 2 (by
      rw [hw4.rip, z_t8]; exact cn)
    unfold zI8 jmp8; rw [this, hw4.rip, z_t8]
  have p5 := h.zone hw4 zI8 l_zI8 rfl rfl (by simp [zI8, jmp8, accessOf_jmp, safeAcc_nil])
  have o2 : FillObs e w1 [(w1.rip, zI5)] [] :=
    .one (by simp [zI5, jcc8, accessOf_jcc]) (by rfl)
  have o3 : FillObs e (X86.step zI5 w1) [((X86.step zI5 w1).rip, zI6)] [⟨true, nv q, 8⟩] := by
    apply FillObs.one
    · rw [show accessOf zI6 (X86.step zI5 w1) = [⟨true, (X86.step zI5 w1).regs.get .rdi + 0, 8⟩] by
        simp [zI6, accessOf_stImm], addr]
    · rfl
  have o4 : FillObs e (X86.step zI6 (X86.step zI5 w1)) [((X86.step zI6 (X86.step zI5 w1)).rip, zI7)] [] := .one (by simp [zI7, addRI8, accessOf_binRegImm]) (by rfl)
  have o5 : FillObs e (X86.step zI7 (X86.step zI6 (X86.step zI5 w1))) [((X86.step zI7 (X86.step zI6 (X86.step zI5 w1))).rip, zI8)] [] := .one (by simp [zI8, jmp8, accessOf_jmp]) (by rfl)
  have o12 := FillObs.append p1 p2 o1 o2
  have o123 := FillObs.append (p1.append p2) p3 o12 o3
  have o1234 := FillObs.append ((p1.append p2).append p3) p4 o123 o4
  refine ⟨_, _, (((p1.append p2).append p3).append p4).append p5, ?_,
    FillObs.append (((p1.append p2).append p3).append p4) p5 o1234 o5⟩
  rw [st8]; exact ZL.jump hw4 0x1a1

/-- The 8-byte loop: from 0x1a1 with `q` to 0x1ba with the last `hi - q < 8` bytes left. -/
theorem z1_loopObserved (hb : Big m a) (hh : hi < 2 ^ 64) (hX : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → X p)
    (hnc : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → ¬CtxBytes a p) :
    ∀ (d q : Nat) (u : Cpu), hi - q = d → q ≤ hi → s0 ≤ q → ZL e m a X M0 s0 hi 0x1a1 q q u →
      ∃ tr w, SPiece e m a u w tr (7 * (d / 8) + 4) ∧
        ZL e m a X M0 s0 hi 0x1ba (q + 8 * (d / 8)) (q + 8 * (d / 8)) w ∧
          FillObs e u tr (zeroAccesses 8 q (d / 8)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro q u hd hq hlo hu
    by_cases c : 8 ≤ d
    · obtain ⟨tr1, w1, p1, hw1, o1⟩ := h.z1_iterObserved hb hu hlo (by omega) hh hX hnc
      obtain ⟨tr2, w2, p2, hw2, o2⟩ := ih (d - 8) (by omega) (q + 8) w1 (by omega) (by omega) (by omega) hw1
      have e1 : q + 8 + 8 * ((d - 8) / 8) = q + 8 * (d / 8) := by omega
      have e2 : 7 + (7 * ((d - 8) / 8) + 4) = 7 * (d / 8) + 4 := by omega
      rw [e1] at hw2
      have dEq : d / 8 = (d - 8) / 8 + 1 := by omega
      refine ⟨_, _, Piece.congr (p1.append p2) rfl e2, hw2, ?_⟩
      rw [dEq]
      exact FillObs.append p1 p2 o1 o2
    · obtain ⟨tr1, w1, p1, hw1, ev, o1⟩ := h.z1_cmpObserved hu hq hh
      have ev' : Cc.b.eval w1.flags = true := by rw [ev]; simp; omega
      have cn := zcan h.adm.valid 0x1ba (by decide +kernel)
      have st5 : X86.step zI5 w1 = {w1 with rip := pcOf dsr e.link 0x1ba} := by
        have := jcc_taken w1 hw1.live .b 0x0d 2 ev' (by rw [hw1.rip, z_t5]; exact cn)
        unfold zI5 jcc8; rw [this, hw1.rip, z_t5]
      have p2 := h.zone hw1 zI5 l_zI5 rfl rfl (by simp [zI5, jcc8, accessOf_jcc, safeAcc_nil])
      have d0 : d / 8 = 0 := by omega
      rw [d0]
      have o2 : FillObs e w1 [(w1.rip, zI5)] [] :=
        .one (by simp [zI5, jcc8, accessOf_jcc]) (by rfl)
      refine ⟨_, _, Piece.congr (p1.append p2) rfl (by omega), ?_, FillObs.append p1 p2 o1 o2⟩
      rw [st5]; simpa using ZL.jump hw1 0x1ba

/-- One round of the 1-byte loop: `q < hi`; five instructions. -/
theorem z2_iterObserved (hb : Big m a) {q : Nat} {u : Cpu} (hu : ZL e m a X M0 s0 hi 0x1ba q q u) (hlo : s0 ≤ q) (hq : q < hi)
    (hh : hi < 2 ^ 64) (hX : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → X p)
    (hnc : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → ¬CtxBytes a p) :
    ∃ tr w, SPiece e m a u w tr 5 ∧ ZL e m a X M0 s0 hi 0x1ba (q + 1) (q + 1) w ∧ FillObs e u tr [⟨true, nv q, 1⟩] := by
  have s9 := cmpRegReg_step u hu.live .rdi .rdx 3
  have hu1 : ZL e m a X M0 s0 hi 0x1bd q q (X86.step zI9 u) := by
    show ZL e m a X M0 s0 hi 0x1bd q q (X86.step ⟨.bin .cmp .q (.reg .rdi) (.reg .rdx), 3⟩ u)
    rw [s9]; exact ZL.flags hu _ (by rw [df_sub]; exact hu.df) 3
  have p1 := h.zone hu zI9 l_zI9 rfl rfl (by simp [zI9, cmpRR, accessOf_binRegReg, safeAcc_nil])
  have ev : Cc.ae.eval (X86.step zI9 u).flags = false := by
    rw [show X86.step zI9 u = _ from s9]
    show Cc.ae.eval (Flags.sub .q _ _ _) = _
    simp only [Cc.eval, ssz_value_level.sub_cf, hu.rdi, hu.rdx]
    have e1 : (nv q).toNat = q := toNat_ofNat_lt (by omega)
    have e2 : (nv hi).toNat = hi := toNat_ofNat_lt hh
    rw [e1, e2]
    simp; omega
  have st10 : X86.step zI10 (X86.step zI9 u) = {X86.step zI9 u with rip := (X86.step zI9 u).rip + BitVec.ofNat 64 2} := by
    unfold zI10 jcc8; exact jcc_not _ hu1.live .ae 8 2 ev
  have hu2 : ZL e m a X M0 s0 hi 0x1bf q q (X86.step zI10 (X86.step zI9 u)) := by
    rw [st10]; exact ZL.flags hu1 _ hu1.df 2
  have p2 := h.zone hu1 zI10 l_zI10 rfl rfl (by simp [zI10, jcc8, accessOf_jcc, safeAcc_nil])
  -- the zero byte
  have addr : (X86.step zI10 (X86.step zI9 u)).regs.get .rdi + 0 = BitVec.ofNat 64 q := by rw [hu2.rdi]; simp
  have st11 : X86.step zI11 (X86.step zI10 (X86.step zI9 u)) = {X86.step zI10 (X86.step zI9 u) with
      mem := (X86.step zI10 (X86.step zI9 u)).mem.writeSize .b ((X86.step zI10 (X86.step zI9 u)).regs.get .rdi + 0)
        (0 &&& Size.b.mask), rip := (X86.step zI10 (X86.step zI9 u)).rip + BitVec.ofNat 64 3} :=
    Ssz.X86_64.ssz_encode_value.stImmB_step (X86.step zI10 (X86.step zI9 u)) hu2.live .rdi 0 0 3
  have m0 : (0 : Val) &&& Size.b.mask = 0 := BitVec.zero_and
  have inX (p : Val) (h1 : p.toNat = q) : X p := hX p (by omega) (by omega)
  have inN (p : Val) (h1 : p.toNat = q) : ¬CtxBytes a p := hnc p (by omega) (by omega)
  have hu3 : ZL e m a X M0 s0 hi 0x1c2 q (q + 1) (X86.step zI11 (X86.step zI10 (X86.step zI9 u))) := by
    rw [st11, addr, m0]
    refine ⟨hu2.live, hu2.df, by show (X86.step zI10 (X86.step zI9 u)).rip + _ = _; rw [hu2.rip, pcOf_next], hu2.rsp,
      hu2.rbx, hu2.r12, hu2.r13, hu2.r14, hu2.rbp, hu2.rdi, hu2.rdx, ?_, ?_⟩
    · exact h.mm_wb hb hu2.mm q (by omega) inX inN
    · exact hu2.zf.wb hlo (by omega)
  have p3 := h.zone hu2 zI11 l_zI11 rfl rfl (by
    rw [show accessOf zI11 (X86.step zI10 (X86.step zI9 u)) =
      [⟨true, (X86.step zI10 (X86.step zI9 u)).regs.get .rdi + 0, 1⟩] by
      simp [zI11, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes], addr]
    intro acc hacc j hj
    simp only [List.mem_singleton] at hacc; subst hacc
    simp only at hj ⊢
    right; right
    simp only [Allowed, if_true]
    have j0 : j = 0 := by omega
    subst j0
    have e0 : (BitVec.ofNat 64 q + 0#64 : Val) = BitVec.ofNat 64 q := by simp
    rw [e0]
    exact hu2.mm.xw _ (inX _ (by rw [toNat_ofNat_lt (by omega)])))
  -- inc rdi
  have st12 := inc_step (X86.step zI11 (X86.step zI10 (X86.step zI9 u))) hu3.live .rdi 3
  have hu4 : ZL e m a X M0 s0 hi 0x1c5 (q + 1) (q + 1) (X86.step zI12 (X86.step zI11 (X86.step zI10 (X86.step zI9 u)))) := by
    show ZL e m a X M0 s0 hi 0x1c5 (q + 1) (q + 1) (X86.step ⟨.un .inc .q (.reg .rdi), 3⟩ _)
    rw [st12]; exact ZL.rdi1 hu3 _ (by rw [df_inc]; exact hu3.df) 3
  have p4 := h.zone hu3 zI12 l_zI12 rfl rfl (by simp [zI12, accessOf_inc, safeAcc_nil])
  -- jmp back
  have cn := zcan h.adm.valid 0x1ba (by decide +kernel)
  have st13 : X86.step zI13 (X86.step zI12 (X86.step zI11 (X86.step zI10 (X86.step zI9 u)))) =
      {X86.step zI12 (X86.step zI11 (X86.step zI10 (X86.step zI9 u))) with rip := pcOf dsr e.link 0x1ba} := by
    have := jmp_step (X86.step zI12 (X86.step zI11 (X86.step zI10 (X86.step zI9 u)))) hu4.live 0xfffffffffffffff3 2 (by
      rw [hu4.rip, z_t13]; exact cn)
    unfold zI13 jmp8; rw [this, hu4.rip, z_t13]
  have p5 := h.zone hu4 zI13 l_zI13 rfl rfl (by simp [zI13, jmp8, accessOf_jmp, safeAcc_nil])
  have o1 : FillObs e u [(u.rip, zI9)] [] :=
    .one (by simp [zI9, cmpRR, accessOf_binRegReg]) (by rfl)
  have o2 : FillObs e (X86.step zI9 u) [((X86.step zI9 u).rip, zI10)] [] :=
    .one (by simp [zI10, jcc8, accessOf_jcc]) (by rfl)
  have o3 : FillObs e (X86.step zI10 (X86.step zI9 u)) [((X86.step zI10 (X86.step zI9 u)).rip, zI11)]
      [⟨true, nv q, 1⟩] := by
    apply FillObs.one
    · rw [show accessOf zI11 (X86.step zI10 (X86.step zI9 u)) =
        [⟨true, (X86.step zI10 (X86.step zI9 u)).regs.get .rdi + 0, 1⟩] by
        simp [zI11, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes], addr]
    · rfl
  have o4 : FillObs e (X86.step zI11 (X86.step zI10 (X86.step zI9 u))) [((X86.step zI11 (X86.step zI10 (X86.step zI9 u))).rip, zI12)] [] := .one (by simp [zI12, accessOf_inc]) (by rfl)
  have o5 : FillObs e (X86.step zI12 (X86.step zI11 (X86.step zI10 (X86.step zI9 u)))) [((X86.step zI12 (X86.step zI11 (X86.step zI10 (X86.step zI9 u)))).rip, zI13)] [] := .one (by simp [zI13, jmp8, accessOf_jmp]) (by rfl)
  have o12 := FillObs.append p1 p2 o1 o2
  have o123 := FillObs.append (p1.append p2) p3 o12 o3
  have o1234 := FillObs.append ((p1.append p2).append p3) p4 o123 o4
  refine ⟨_, _, (((p1.append p2).append p3).append p4).append p5, ?_,
    FillObs.append (((p1.append p2).append p3).append p4) p5 o1234 o5⟩
  rw [st13]; exact ZL.jump hu4 0x1ba

/-- The 1-byte loop: from 0x1ba with `q` to 0x1c7 with `q = hi`. -/
theorem z2_loopObserved (hb : Big m a) (hh : hi < 2 ^ 64) (hX : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → X p)
    (hnc : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → ¬CtxBytes a p) :
    ∀ (d q : Nat) (u : Cpu), hi - q = d → q ≤ hi → s0 ≤ q → ZL e m a X M0 s0 hi 0x1ba q q u →
      ∃ tr w, SPiece e m a u w tr (5 * d + 2) ∧ ZL e m a X M0 s0 hi 0x1c7 hi hi w ∧
        FillObs e u tr (zeroAccesses 1 q d) := by
  intro d
  induction d with
  | zero =>
    intro q u hd hq hlo hu
    have s9 := cmpRegReg_step u hu.live .rdi .rdx 3
    have hu1 : ZL e m a X M0 s0 hi 0x1bd q q (X86.step zI9 u) := by
      show ZL e m a X M0 s0 hi 0x1bd q q (X86.step ⟨.bin .cmp .q (.reg .rdi) (.reg .rdx), 3⟩ u)
      rw [s9]; exact ZL.flags hu _ (by rw [df_sub]; exact hu.df) 3
    have p1 := h.zone hu zI9 l_zI9 rfl rfl (by simp [zI9, cmpRR, accessOf_binRegReg, safeAcc_nil])
    have ev : Cc.ae.eval (X86.step zI9 u).flags = true := by
      rw [show X86.step zI9 u = _ from s9]
      show Cc.ae.eval (Flags.sub .q _ _ _) = _
      simp only [Cc.eval, ssz_value_level.sub_cf, hu.rdi, hu.rdx]
      have e1 : (nv q).toNat = q := toNat_ofNat_lt (by omega)
      have e2 : (nv hi).toNat = hi := toNat_ofNat_lt hh
      rw [e1, e2]
      simp; omega
    have cn := zcan h.adm.valid 0x1c7 (by decide +kernel)
    have st10 : X86.step zI10 (X86.step zI9 u) = {X86.step zI9 u with rip := pcOf dsr e.link 0x1c7} := by
      have := jcc_taken _ hu1.live .ae 8 2 ev (by rw [hu1.rip, z_t10]; exact cn)
      unfold zI10 jcc8; rw [this, hu1.rip, z_t10]
    have p2 := h.zone hu1 zI10 l_zI10 rfl rfl (by simp [zI10, jcc8, accessOf_jcc, safeAcc_nil])
    have qh : q = hi := by omega
    subst qh
    have o1 : FillObs e u [(u.rip, zI9)] [] :=
      .one (by simp [zI9, cmpRR, accessOf_binRegReg]) (by rfl)
    have o2 : FillObs e (X86.step zI9 u) [((X86.step zI9 u).rip, zI10)] [] :=
      .one (by simp [zI10, jcc8, accessOf_jcc]) (by rfl)
    refine ⟨_, _, Piece.congr (p1.append p2) rfl (by omega), ?_, FillObs.append p1 p2 o1 o2⟩
    rw [st10]; exact ZL.jump hu1 0x1c7
  | succ d ih =>
    intro q u hd hq hlo hu
    obtain ⟨tr1, w1, p1, hw1, o1⟩ := h.z2_iterObserved hb hu hlo (by omega) hh hX hnc
    obtain ⟨tr2, w2, p2, hw2, o2⟩ := ih (q + 1) w1 (by omega) (by omega) (by omega) hw1
    exact ⟨_, _, Piece.congr (p1.append p2) rfl (by omega), hw2, FillObs.append p1 p2 o1 o2⟩

theorem z1_cmp {q : Nat} {u : Cpu} (hu : ZL e m a X M0 s0 hi 0x1a1 q q u) (hq : q ≤ hi) (hh : hi < 2 ^ 64) :
    ∃ tr w, SPiece e m a u w tr 3 ∧ ZL e m a X M0 s0 hi 0x1ab q q w ∧ Cc.b.eval w.flags = decide (hi - q < 8) := by
  obtain ⟨tr, w, run, state, cmp, _⟩ := h.z1_cmpObserved hu hq hh
  exact ⟨tr, w, run, state, cmp⟩

theorem z1_iter (hb : Big m a) {q : Nat} {u : Cpu} (hu : ZL e m a X M0 s0 hi 0x1a1 q q u) (hlo : s0 ≤ q) (hq : q + 8 ≤ hi)
    (hh : hi < 2 ^ 64) (hX : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → X p)
    (hnc : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → ¬CtxBytes a p) :
    ∃ tr w, SPiece e m a u w tr 7 ∧ ZL e m a X M0 s0 hi 0x1a1 (q + 8) (q + 8) w := by
  obtain ⟨tr, w, run, state, _⟩ := h.z1_iterObserved hb hu hlo hq hh hX hnc
  exact ⟨tr, w, run, state⟩

theorem z1_loop (hb : Big m a) (hh : hi < 2 ^ 64) (hX : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → X p)
    (hnc : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → ¬CtxBytes a p) :
    ∀ (d q : Nat) (u : Cpu), hi - q = d → q ≤ hi → s0 ≤ q → ZL e m a X M0 s0 hi 0x1a1 q q u →
      ∃ tr w, SPiece e m a u w tr (7 * (d / 8) + 4) ∧
        ZL e m a X M0 s0 hi 0x1ba (q + 8 * (d / 8)) (q + 8 * (d / 8)) w := by
  intro d q u hd hq hlo hu
  obtain ⟨tr, w, run, state, _⟩ := h.z1_loopObserved hb hh hX hnc d q u hd hq hlo hu
  exact ⟨tr, w, run, state⟩

theorem z2_iter (hb : Big m a) {q : Nat} {u : Cpu} (hu : ZL e m a X M0 s0 hi 0x1ba q q u) (hlo : s0 ≤ q) (hq : q < hi)
    (hh : hi < 2 ^ 64) (hX : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → X p)
    (hnc : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → ¬CtxBytes a p) :
    ∃ tr w, SPiece e m a u w tr 5 ∧ ZL e m a X M0 s0 hi 0x1ba (q + 1) (q + 1) w := by
  obtain ⟨tr, w, run, state, _⟩ := h.z2_iterObserved hb hu hlo hq hh hX hnc
  exact ⟨tr, w, run, state⟩

theorem z2_loop (hb : Big m a) (hh : hi < 2 ^ 64) (hX : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → X p)
    (hnc : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → ¬CtxBytes a p) :
    ∀ (d q : Nat) (u : Cpu), hi - q = d → q ≤ hi → s0 ≤ q → ZL e m a X M0 s0 hi 0x1ba q q u →
      ∃ tr w, SPiece e m a u w tr (5 * d + 2) ∧ ZL e m a X M0 s0 hi 0x1c7 hi hi w := by
  intro d q u hd hq hlo hu
  obtain ⟨tr, w, run, state, _⟩ := h.z2_loopObserved hb hh hX hnc d q u hd hq hlo hu
  exact ⟨tr, w, run, state⟩

end Setup

end Ssz.X86_64.ssz_deserialize
