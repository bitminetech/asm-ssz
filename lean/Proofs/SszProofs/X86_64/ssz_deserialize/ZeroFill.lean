import SszProofs.X86_64.ssz_deserialize.ZeroLoop2

/-! The whole zero fill (offsets 0x199 to 0x1c7): the entry state `ZE` (`rdi = s0`, the measured size
at `SP + 0x30`), the two loops, the state at 0x1c7. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsz dsr jbI leaZ jcc8 jcc32 jmp8 jmp32 callI cmpRI cmpRR testRR movImmD zeroR15 subRR addRI8 preD ctxD topA fixChk argD fixB fixE fixT varB varE varT endB l_enter_s l_pre_s l_jb_s l_ctx_s l_top_s l_je_s l_chk_s l_jne5_s l_c28_s l_fixB_s l_fixCall_s l_fixE_s l_fixT_s l_varB_s l_varCall_s l_varE_s l_varT_s l_end_s l_zero_s l_ok_s l_leave_s l_ret_s size_s sizeChk zeroL wrB l_enter_r l_pre_r l_jb_r l_ctx_r l_top_r l_je_r l_chk_r l_jne5_r l_c28_r l_fixB_r l_fixCall_r l_fixE_r l_fixT_r l_varB_r l_varCall_r l_varE_r l_varT_r l_end_r l_zero_r l_sizeChk_r l_jb2_r l_zeroL_r l_wr_r l_top2_r l_je2_r l_chk2_r l_jne52_r l_c282_r l_fixB2_r l_fixCall2_r l_fixE2_r l_fixT2_r l_varB2_r l_varCall2_r l_varE2_r l_varT2_r l_end2_r l_zero2_r l_leave_r l_ret_r size_r ctx_plain arg_plain leaZ_step ctxN ctxM1 ctxF ctxM ctx_facts ctx_access ctx_rsp ctx_straight arg_facts arg_access arg_rsp arg_straight pre_plain pre_facts pre_access pre_rsp pre_straight topT topT_plain leaIdx1_step topS topC topM topT_facts topT_access topT_rsp topT_straight fixB_plain varB_plain fixM1 fixM varM fixB_facts varB_facts fixB_access varB_access fixB_rsp varB_rsp fixB_straight varB_straight )
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld stR movR leaI)
open Ssz.X86_64.ssz_hash_tree_root (addRR imulI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

/-- The state before the zero fill at offset `j`: the measured size `sz` at `SP + 0x30`, `rdi = rd`. -/
structure ZS (e : Env) (m : Bytes) (a : Args) (X : Address → Prop) (sz j : Nat) (rd : Val) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcOf dsr e.link j
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  r12 : u.regs.get .r12 = nv (rootAddr m a)
  r13 : u.regs.get .r13 = nv a.serialized
  r14 : u.regs.get .r14 = nv a.value
  rbp : u.regs.get .rbp = nv a.scratch
  rdi : u.regs.get .rdi = rd
  mm : Mm e m a 0 X u.mem
  size : u.mem.readSize .q (SP e + 0x30) = nv sz

/-- The state at 0x199: the start `s0` of the fill. -/
abbrev ZE (e : Env) (m : Bytes) (a : Args) (X : Address → Prop) (s0 sz : Nat) (u : Cpu) : Prop :=
  ZS e m a X sz 0x199 (nv s0) u

theorem Mm.mono {e : Env} {m : Bytes} {a : Args} {wr : Nat} {X X' : Address → Prop} {M : Mem} (hM : Mm e m a wr X M)
    (hX : ∀ p, X p → X' p) (hw : ∀ p, X' p → writable m a p) : Mm e m a wr X' M :=
  ⟨hw, fun p cb => hX p (hM.hX p cb), fun p ns nx => hM.keep p ns (fun x => nx (hX p x)), hM.saved, hM.ctx⟩

open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The two instructions that set `rdx = r14 + size`. -/
theorem zfillStartObserved {X : Address → Prop} {s0 sz : Nat} {u : Cpu} (hu : ZE e m a X s0 sz u)
    (hfit : a.value + sz < 2 ^ 64) {X' : Address → Prop} (hX' : ∀ p, X p → X' p) (hw : ∀ p, X' p → writable m a p) :
    ∃ tr w, SPiece e m a u w tr 2 ∧ ZL e m a X' u.mem s0 (a.value + sz) 0x1a1 s0 s0 w ∧ FillObs e u tr [⟨false, SP e + 0x30, 8⟩] := by
  have rm := h.room
  have dsp := h.dsp
  have text := h.mm_text hu.mm
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  have s0' : X86.step zI0 u =
      { u with
        regs := u.regs.set .rdx (u.mem.readSize .q (u.regs.get .rsp + 0x30))
        rip := u.rip + BitVec.ofNat 64 5 } :=
    movLoad_step u hu.live .rdx .rsp 0x30 5
  have sz0 : u.mem.readSize .q (u.regs.get .rsp + 0x30) = nv sz := by
    rw [hu.rsp, spv, ofNat_add_lit]
    have := hu.size
    rw [spv, ofNat_add_lit] at this
    exact this
  have hl0 : (X86.step zI0 u).ms = none := by rw [s0']; exact hu.live
  have p1 := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines]) 0x199 zI0 l_zI0 u hu.rip
    hu.live text rfl rfl (by
      rw [show accessOf zI0 u = [⟨false, u.regs.get .rsp + 0x30, 8⟩] by simp [zI0, ld, accessOf_load]]
      intro acc hacc j hj
      simp only [List.mem_singleton] at hacc; subst hacc
      simp only at hj ⊢
      left
      rw [hu.rsp, spv, ofNat_add_lit, ← BitVec.ofNat_add]
      change stack e (nv ((e.cpu.regs.get .rsp).toNat - 120 + 48 + j))
      exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (by rw [hu.rsp]; exact dsp)
  have s1' : X86.step zI1 (X86.step zI0 u) =
      { X86.step zI0 u with
        regs := (X86.step zI0 u).regs.set .rdx ((X86.step zI0 u).regs.get .rdx + (X86.step zI0 u).regs.get .r14)
        rip := (X86.step zI0 u).rip + BitVec.ofNat 64 3
        flags := Flags.add .q ((X86.step zI0 u).regs.get .rdx) ((X86.step zI0 u).regs.get .r14) (X86.step zI0 u).flags } :=
    ssz_get_generalized_index.addRR_step (X86.step zI0 u) hl0 .rdx .r14 3
  have g0 (g : GPR) (hg : g ≠ .rdx) : (X86.step zI0 u).regs.get g = u.regs.get g := by
    rw [s0']; show (u.regs.set .rdx _).get g = _; rw [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have rdx0 : (X86.step zI0 u).regs.get .rdx = nv sz := by
    rw [s0']; show (u.regs.set .rdx _).get .rdx = _; rw [Regs.get_set_same, sz0]
  have t0 : TextLoaded e.link (X86.step zI0 u).mem := by rw [s0']; exact text
  have p2 := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines]) 0x19e zI1 l_zI1
    (X86.step zI0 u) (by rw [s0']; show u.rip + _ = _; rw [hu.rip, pcOf_next])
    hl0 t0 rfl rfl (by simp [zI1, addRR, accessOf_binRegReg, safeAcc_nil])
    (by rw [g0 .rsp (by decide), hu.rsp]; exact dsp)
  have o1 : FillObs e u [(u.rip, zI0)] [⟨false, SP e + 0x30, 8⟩] := by
    apply FillObs.one
    · rw [show accessOf zI0 u = [⟨false, u.regs.get .rsp + 0x30, 8⟩] by simp [zI0, ld, accessOf_load], hu.rsp]
    · rfl
  have o2 : FillObs e (X86.step zI0 u) [((X86.step zI0 u).rip, zI1)] [] :=
    .one (by simp [zI1, addRR, accessOf_binRegReg]) (by rfl)
  refine ⟨_, _, p1.append p2, ?_, FillObs.append p1 p2 o1 o2⟩
  rw [s1']
  refine ⟨hl0, ?df, ?rip, ?rsp, ?rbx, ?r12, ?r13, ?r14, ?rbp, ?rdi, ?rdx, ?mm, ?zf⟩
  case df =>
    show (Flags.add .q _ _ _).df = false
    rw [df_add]; show (X86.step zI0 u).flags.df = false; rw [s0']; exact hu.df
  case rip =>
    show (X86.step zI0 u).rip + _ = _
    rw [s0']; show u.rip + _ + _ = _; rw [hu.rip, pcOf_next, pcOf_next]
  case rsp =>
    show ((X86.step zI0 u).regs.set .rdx _).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), g0 _ (by decide)]; exact hu.rsp
  case rbx =>
    show ((X86.step zI0 u).regs.set .rdx _).get .rbx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), g0 _ (by decide)]; exact hu.rbx
  case r12 =>
    show ((X86.step zI0 u).regs.set .rdx _).get .r12 = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), g0 _ (by decide)]; exact hu.r12
  case r13 =>
    show ((X86.step zI0 u).regs.set .rdx _).get .r13 = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), g0 _ (by decide)]; exact hu.r13
  case r14 =>
    show ((X86.step zI0 u).regs.set .rdx _).get .r14 = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), g0 _ (by decide)]; exact hu.r14
  case rbp =>
    show ((X86.step zI0 u).regs.set .rdx _).get .rbp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), g0 _ (by decide)]; exact hu.rbp
  case rdi =>
    show ((X86.step zI0 u).regs.set .rdx _).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), g0 _ (by decide)]; exact hu.rdi
  case rdx =>
    show ((X86.step zI0 u).regs.set .rdx _).get .rdx = _
    rw [Regs.get_set_same, rdx0, g0 .r14 (by decide), hu.r14, nv_nv, Nat.add_comm]
  case mm =>
    show Mm e m a 0 X' (X86.step zI0 u).mem
    rw [s0']; exact hu.mm.mono hX' hw
  case zf =>
    show ZF u.mem s0 s0 (X86.step zI0 u).mem
    rw [s0']; exact ZF.refl _ s0

theorem zfill_start {X : Address → Prop} {s0 sz : Nat} {u : Cpu} (hu : ZE e m a X s0 sz u)
    (hfit : a.value + sz < 2 ^ 64) {X' : Address → Prop} (hX' : ∀ p, X p → X' p) (hw : ∀ p, X' p → writable m a p) :
    ∃ tr w, SPiece e m a u w tr 2 ∧ ZL e m a X' u.mem s0 (a.value + sz) 0x1a1 s0 s0 w := by
  obtain ⟨tr, w, run, out, _⟩ := h.zfillStartObserved hu hfit hX' hw
  exact ⟨tr, w, run, out⟩

/-- The whole zero fill, from 0x199 to 0x1c7: the bytes `[s0, r14 + sz)` become zero. -/
theorem zfillObserved (hb : Big m a) {X : Address → Prop} {s0 sz : Nat} {u : Cpu} (hu : ZE e m a X s0 sz u)
    (hfit : a.value + sz < 2 ^ 64) (hs0 : s0 ≤ a.value + sz) {X' : Address → Prop} (hX' : ∀ p, X p → X' p)
    (hw : ∀ p, X' p → writable m a p) (hfill : ∀ p : Val, s0 ≤ p.toNat → p.toNat < a.value + sz → X' p)
    (hnc : ∀ p : Val, s0 ≤ p.toNat → p.toNat < a.value + sz → ¬CtxBytes a p) :
    ∃ tr w n, SPiece e m a u w tr n ∧ n ≤ 7 * (a.value + sz - s0) + 8 ∧
      ZL e m a X' u.mem s0 (a.value + sz) 0x1c7 (a.value + sz) (a.value + sz) w ∧
      n = 2 + (7 * ((a.value + sz - s0) / 8) + 4) +
        (5 * (a.value + sz - (s0 + 8 * ((a.value + sz - s0) / 8))) + 2) ∧
      FillObs e u tr ([⟨false, SP e + 0x30, 8⟩] ++
        zeroAccesses 8 s0 ((a.value + sz - s0) / 8) ++
        zeroAccesses 1 (s0 + 8 * ((a.value + sz - s0) / 8))
          (a.value + sz - (s0 + 8 * ((a.value + sz - s0) / 8)))) := by
  obtain ⟨tr1, w1, p1, hw1, o1⟩ := h.zfillStartObserved hu hfit hX' hw
  obtain ⟨tr2, w2, p2, hw2, o2⟩ := h.z1_loopObserved hb hfit hfill hnc (a.value + sz - s0) s0 w1 rfl hs0 (Nat.le_refl _) hw1
  obtain ⟨tr3, w3, p3, hw3, o3⟩ := h.z2_loopObserved hb hfit hfill hnc (a.value + sz - (s0 + 8 * ((a.value + sz - s0) / 8))) _ w2 rfl
    (by omega) (by omega) hw2
  exact ⟨_, _, _, (p1.append p2).append p3, by omega, hw3, rfl,
    FillObs.append (p1.append p2) p3 (FillObs.append p1 p2 o1 o2) o3⟩

theorem zfill (hb : Big m a) {X : Address → Prop} {s0 sz : Nat} {u : Cpu} (hu : ZE e m a X s0 sz u)
    (hfit : a.value + sz < 2 ^ 64) (hs0 : s0 ≤ a.value + sz) {X' : Address → Prop} (hX' : ∀ p, X p → X' p)
    (hw : ∀ p, X' p → writable m a p) (hfill : ∀ p : Val, s0 ≤ p.toNat → p.toNat < a.value + sz → X' p)
    (hnc : ∀ p : Val, s0 ≤ p.toNat → p.toNat < a.value + sz → ¬CtxBytes a p) :
    ∃ tr w n, SPiece e m a u w tr n ∧ n ≤ 7 * (a.value + sz - s0) + 8 ∧
      ZL e m a X' u.mem s0 (a.value + sz) 0x1c7 (a.value + sz) (a.value + sz) w := by
  obtain ⟨tr, w, n, run, bound, out, _, _⟩ := h.zfillObserved hb hu hfit hs0 hX' hw hfill hnc
  exact ⟨tr, w, n, run, bound, out⟩

end Setup

end Ssz.X86_64.ssz_deserialize
