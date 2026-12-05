import SszProofs.X86_64.ssz_deserialize.Site
import SszProofs.X86_64.ssz_decode_value.Steps
import SszProofs.X86_64.ssz_encode_value.Steps
import SszProofs.X86_64.ssz_verify_merkle_proof.Steps
import SszProofs.X86_64.ssz_value_level.Steps
import SszProofs.X86_64.ssz_get_generalized_index.Steps
import SszProofs.X86_64.MerkleSteps
import SszProofs.X86_64.ssz_level_root.Code
import SszProofs.X86_64.ssz_deserialize.ZeroMem

/-! The zero fill of `ssz_deserialize` (offsets 0x199 to 0x1c7): the end `rdx = r14 + size`, the
loop of 8-byte zero stores while 8 or more bytes remain, then the loop of 1-byte zero stores.
`ZL` is the loop state: `rdi = q`, `rdx = hi`, the memory `ZF` (zero on `[s0, q)`, else the memory
before the fill) and `Mm` for the set `X` (which contains `[s0, hi)`). -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsz dsr jbI leaZ jcc8 jcc32 jmp8 jmp32 callI cmpRI cmpRR testRR movImmD zeroR15 subRR addRI8 preD ctxD topA fixChk argD fixB fixE fixT varB varE varT endB l_enter_s l_pre_s l_jb_s l_ctx_s l_top_s l_je_s l_chk_s l_jne5_s l_c28_s l_fixB_s l_fixCall_s l_fixE_s l_fixT_s l_varB_s l_varCall_s l_varE_s l_varT_s l_end_s l_zero_s l_ok_s l_leave_s l_ret_s size_s sizeChk zeroL wrB l_enter_r l_pre_r l_jb_r l_ctx_r l_top_r l_je_r l_chk_r l_jne5_r l_c28_r l_fixB_r l_fixCall_r l_fixE_r l_fixT_r l_varB_r l_varCall_r l_varE_r l_varT_r l_end_r l_zero_r l_sizeChk_r l_jb2_r l_zeroL_r l_wr_r l_top2_r l_je2_r l_chk2_r l_jne52_r l_c282_r l_fixB2_r l_fixCall2_r l_fixE2_r l_fixT2_r l_varB2_r l_varCall2_r l_varE2_r l_varT2_r l_end2_r l_zero2_r l_leave_r l_ret_r size_r ctx_plain arg_plain leaZ_step ctxN ctxM1 ctxF ctxM ctx_facts ctx_access ctx_rsp ctx_straight arg_facts arg_access arg_rsp arg_straight pre_plain pre_facts pre_access pre_rsp pre_straight topT topT_plain leaIdx1_step topS topC topM topT_facts topT_access topT_rsp topT_straight fixB_plain varB_plain fixM1 fixM varM fixB_facts varB_facts fixB_access varB_access fixB_rsp varB_rsp fixB_straight varB_straight )
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld stR movR leaI)
open Ssz.X86_64.ssz_hash_tree_root (addRR imulI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

def zI0 : Instr := ld .rdx .rsp 0x30 5
def zI1 : Instr := addRR .rdx .r14
def zI2 : Instr := movR .rax .rdx
def zI3 : Instr := subRR .rax .rdi
def zI4 : Instr := cmpRI .rax 8
def zI5 : Instr := jcc8 .b 0x0d
def zI6 : Instr := ⟨.mov .q (.mem {base := some .rdi}) (.imm 0), 7⟩
def zI7 : Instr := addRI8 .rdi 8
def zI8 : Instr := jmp8 0xffffffffffffffe7
def zI9 : Instr := cmpRR .rdi .rdx
def zI10 : Instr := jcc8 .ae 8
def zI11 : Instr := ⟨.mov .b (.mem {base := some .rdi}) (.imm 0), 3⟩
def zI12 : Instr := ⟨.un .inc .q (.reg .rdi), 3⟩
def zI13 : Instr := jmp8 0xfffffffffffffff3

theorem l_zI0 : listed dsr 0x199 [zI0] = true := by decide +kernel
theorem l_zI1 : listed dsr 0x19e [zI1] = true := by decide +kernel
theorem l_zI2 : listed dsr 0x1a1 [zI2] = true := by decide +kernel
theorem l_zI3 : listed dsr 0x1a4 [zI3] = true := by decide +kernel
theorem l_zI4 : listed dsr 0x1a7 [zI4] = true := by decide +kernel
theorem l_zI5 : listed dsr 0x1ab [zI5] = true := by decide +kernel
theorem l_zI6 : listed dsr 0x1ad [zI6] = true := by decide +kernel
theorem l_zI7 : listed dsr 0x1b4 [zI7] = true := by decide +kernel
theorem l_zI8 : listed dsr 0x1b8 [zI8] = true := by decide +kernel
theorem l_zI9 : listed dsr 0x1ba [zI9] = true := by decide +kernel
theorem l_zI10 : listed dsr 0x1bd [zI10] = true := by decide +kernel
theorem l_zI11 : listed dsr 0x1bf [zI11] = true := by decide +kernel
theorem l_zI12 : listed dsr 0x1c2 [zI12] = true := by decide +kernel
theorem l_zI13 : listed dsr 0x1c5 [zI13] = true := by decide +kernel

theorem z_t5 (link : Link) : pcOf dsr link 0x1ab + BitVec.ofNat 64 2 + 0x0d = pcOf dsr link 0x1ba :=
  pcOf_jump dsr link 0x1ab 2 0x1ba 0x0d (by decide +kernel)
theorem z_t8 (link : Link) : pcOf dsr link 0x1b8 + BitVec.ofNat 64 2 + 0xffffffffffffffe7 = pcOf dsr link 0x1a1 :=
  pcOf_jump dsr link 0x1b8 2 0x1a1 0xffffffffffffffe7 (by decide +kernel)
theorem z_t10 (link : Link) : pcOf dsr link 0x1bd + BitVec.ofNat 64 2 + 8 = pcOf dsr link 0x1c7 :=
  pcOf_jump dsr link 0x1bd 2 0x1c7 8 (by decide +kernel)
theorem z_t13 (link : Link) : pcOf dsr link 0x1c5 + BitVec.ofNat 64 2 + 0xfffffffffffffff3 = pcOf dsr link 0x1ba :=
  pcOf_jump dsr link 0x1c5 2 0x1ba 0xfffffffffffffff3 (by decide +kernel)

theorem toNat_add_nat (q j : Nat) (h : q + j < 2 ^ 64) :
    (BitVec.ofNat 64 q + BitVec.ofNat 64 j).toNat = q + j := by
  rw [← BitVec.ofNat_add]; exact toNat_ofNat_lt h

theorem nv_sub (q hi : Nat) (h : q ≤ hi) (hh : hi < 2 ^ 64) : nv hi - nv q = nv (hi - q) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh,
    Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hi - q < 2 ^ 64)]
  rw [show 2 ^ 64 - q + hi = (hi - q) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The zero-fill state at offset `j`: `rdi = q`, `rdx = hi`. -/
structure ZL (e : Env) (m : Bytes) (a : Args) (X : Address → Prop) (M0 : Mem) (s0 hi j q z : Nat) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcOf dsr e.link j
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  r12 : u.regs.get .r12 = nv (rootAddr m a)
  r13 : u.regs.get .r13 = nv a.serialized
  r14 : u.regs.get .r14 = nv a.value
  rbp : u.regs.get .rbp = nv a.scratch
  rdi : u.regs.get .rdi = nv q
  rdx : u.regs.get .rdx = nv hi
  mm : Mm e m a 0 X u.mem
  zf : ZF M0 s0 z u.mem

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem mm_wq (hb : Big m a) {wr : Nat} {X : Address → Prop} {M : Mem} (hM : Mm e m a wr X M) (A : Nat)
    (hA : A + 8 ≤ 2 ^ 64) (hX : ∀ p : Val, A ≤ p.toNat → p.toNat < A + 8 → X p)
    (hnc : ∀ p : Val, A ≤ p.toNat → p.toNat < A + 8 → ¬CtxBytes a p) :
    Mm e m a wr X (M.writeSize .q (BitVec.ofNat 64 A) 0) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  have out (p : Val) : ¬(A ≤ p.toNat ∧ p.toNat < A + 8) → p.toNat < A ∨ A + 8 ≤ p.toNat := fun c => by omega
  refine ⟨hM.xw, hM.hX, fun p ns nx => ?_, fun p lo hi => ?_, ?_⟩
  · rw [store_nat_outside M A hA 0 p (by
      by_contra c
      exact nx (hX p (by omega) (by omega)))]
    exact hM.keep p ns nx
  · have st := h.stack_frame p (by omega) hi
    rw [store_nat_outside M A hA 0 p (by
      by_contra c
      exact h.writable_not_stack (hM.xw p (hX p (by omega) (by omega))) st)]
    exact hM.saved p lo hi
  · apply hM.ctx.transfer (by omega)
    intro p cb
    exact store_nat_outside M A hA 0 p (by
      by_contra c
      exact hnc p (by omega) (by omega) cb)

theorem mm_wb (hb : Big m a) {wr : Nat} {X : Address → Prop} {M : Mem} (hM : Mm e m a wr X M) (A : Nat)
    (hA : A < 2 ^ 64) (hX : ∀ p : Val, p.toNat = A → X p) (hnc : ∀ p : Val, p.toNat = A → ¬CtxBytes a p) :
    Mm e m a wr X (M.writeSize .b (BitVec.ofNat 64 A) 0) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  refine ⟨hM.xw, hM.hX, fun p ns nx => ?_, fun p lo hi => ?_, ?_⟩
  · rw [wb0_out M A hA p (fun c => nx (hX p c))]
    exact hM.keep p ns nx
  · have st := h.stack_frame p (by omega) hi
    rw [wb0_out M A hA p (fun c => h.writable_not_stack (hM.xw p (hX p c)) st)]
    exact hM.saved p lo hi
  · apply hM.ctx.transfer (by omega)
    intro p cb
    exact wb0_out M A hA p (fun c => hnc p c cb)


theorem zone {X : Address → Prop} {M0 : Mem} {s0 hi j q z : Nat} {u : Cpu} (hu : ZL e m a X M0 s0 hi j q z u)
    (i : Instr) (hl : listed dsr j [i] = true) (hr : Crypto.X86_64.isReturn i = false) (hc : isCall i = false)
    (hs : SafeAcc e (Allowed e m a) (accessOf i u)) :
    SPiece e m a u (X86.step i u) [(u.rip, i)] 1 :=
  one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines]) j i hl u hu.rip hu.live
    (h.mm_text hu.mm) hr hc hs (by rw [hu.rsp]; exact h.dsp)

end Setup

/-- Setting `rax` and the flags (the instruction is `len` bytes long). -/
theorem ZL.rax {e : Env} {m : Bytes} {a : Args} {X : Address → Prop} {M0 : Mem} {s0 hi j q z : Nat} {u : Cpu}
    (hu : ZL e m a X M0 s0 hi j q z u) (v : Val) (f : Flags) (hf : f.df = false) (len : Nat) :
    ZL e m a X M0 s0 hi (j + len) q z {u with regs := u.regs.set .rax v, rip := u.rip + BitVec.ofNat 64 len, flags := f} :=
  ⟨hu.live, hf, by show u.rip + _ = _; rw [hu.rip, pcOf_next],
    by show (u.regs.set .rax v).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rsp,
    by show (u.regs.set .rax v).get .rbx = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rbx,
    by show (u.regs.set .rax v).get .r12 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r12,
    by show (u.regs.set .rax v).get .r13 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r13,
    by show (u.regs.set .rax v).get .r14 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r14,
    by show (u.regs.set .rax v).get .rbp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rbp,
    by show (u.regs.set .rax v).get .rdi = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rdi,
    by show (u.regs.set .rax v).get .rdx = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rdx,
    hu.mm, hu.zf⟩

/-- Only the flags change. -/
theorem ZL.flags {e : Env} {m : Bytes} {a : Args} {X : Address → Prop} {M0 : Mem} {s0 hi j q z : Nat} {u : Cpu}
    (hu : ZL e m a X M0 s0 hi j q z u) (f : Flags) (hf : f.df = false) (len : Nat) :
    ZL e m a X M0 s0 hi (j + len) q z {u with rip := u.rip + BitVec.ofNat 64 len, flags := f} :=
  ⟨hu.live, hf, by show u.rip + _ = _; rw [hu.rip, pcOf_next], hu.rsp, hu.rbx, hu.r12, hu.r13, hu.r14, hu.rbp,
    hu.rdi, hu.rdx, hu.mm, hu.zf⟩

/-- A jump (the flags and the registers stay). -/
theorem ZL.jump {e : Env} {m : Bytes} {a : Args} {X : Address → Prop} {M0 : Mem} {s0 hi j q z : Nat} {u : Cpu}
    (hu : ZL e m a X M0 s0 hi j q z u) (j' : Nat) :
    ZL e m a X M0 s0 hi j' q z {u with rip := pcOf dsr e.link j'} :=
  ⟨hu.live, hu.df, rfl, hu.rsp, hu.rbx, hu.r12, hu.r13, hu.r14, hu.rbp, hu.rdi, hu.rdx, hu.mm, hu.zf⟩


/-- `rdi := rdi + 8` (the loop of 8-byte stores). -/
theorem ZL.rdi8 {e : Env} {m : Bytes} {a : Args} {X : Address → Prop} {M0 : Mem} {s0 hi j q z : Nat} {u : Cpu}
    (hu : ZL e m a X M0 s0 hi j q z u) (f : Flags) (hf : f.df = false) (len : Nat) :
    ZL e m a X M0 s0 hi (j + len) (q + 8) z
      {u with regs := u.regs.set .rdi (u.regs.get .rdi + 8), rip := u.rip + BitVec.ofNat 64 len, flags := f} :=
  ⟨hu.live, hf, by show u.rip + _ = _; rw [hu.rip, pcOf_next],
    by show (u.regs.set .rdi _).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rsp,
    by show (u.regs.set .rdi _).get .rbx = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rbx,
    by show (u.regs.set .rdi _).get .r12 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r12,
    by show (u.regs.set .rdi _).get .r13 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r13,
    by show (u.regs.set .rdi _).get .r14 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r14,
    by show (u.regs.set .rdi _).get .rbp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rbp,
    by show (u.regs.set .rdi _).get .rdi = _; rw [Regs.get_set_same, hu.rdi, ofNat_add_lit],
    by show (u.regs.set .rdi _).get .rdx = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rdx,
    hu.mm, hu.zf⟩

/-- `rdi := rdi + 1` (the loop of 1-byte stores). -/
theorem ZL.rdi1 {e : Env} {m : Bytes} {a : Args} {X : Address → Prop} {M0 : Mem} {s0 hi j q z : Nat} {u : Cpu}
    (hu : ZL e m a X M0 s0 hi j q z u) (f : Flags) (hf : f.df = false) (len : Nat) :
    ZL e m a X M0 s0 hi (j + len) (q + 1) z
      {u with regs := u.regs.set .rdi (u.regs.get .rdi + 1#64), rip := u.rip + BitVec.ofNat 64 len, flags := f} :=
  ⟨hu.live, hf, by show u.rip + _ = _; rw [hu.rip, pcOf_next],
    by show (u.regs.set .rdi _).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rsp,
    by show (u.regs.set .rdi _).get .rbx = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rbx,
    by show (u.regs.set .rdi _).get .r12 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r12,
    by show (u.regs.set .rdi _).get .r13 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r13,
    by show (u.regs.set .rdi _).get .r14 = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.r14,
    by show (u.regs.set .rdi _).get .rbp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rbp,
    by show (u.regs.set .rdi _).get .rdi = _; rw [Regs.get_set_same, hu.rdi]; exact (BitVec.ofNat_add q 1).symm,
    by show (u.regs.set .rdi _).get .rdx = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rdx,
    hu.mm, hu.zf⟩

theorem zcan {e : Env} (h : e.link.Valid) (t : Nat) (ht : t < dsr.bytes.size) : canonical (pcOf dsr e.link t) = true :=
  pcOf_canonical dsr (by simp [routines]) e.link h t ht

end Ssz.X86_64.ssz_deserialize
