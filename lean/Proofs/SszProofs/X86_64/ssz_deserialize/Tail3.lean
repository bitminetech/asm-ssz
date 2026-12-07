import SszProofs.X86_64.ssz_deserialize.Tail2

/-! The tail, part 2: frame stores, register moves, and the two exits (`err_exit`: `test; jne` to
LEAVE with a non-zero status; `ok_exit`: the size store and the zero status). -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsr jcc8 jcc32 jmp8 jmp32 cmpRI cmpRR testRR movImmD subRR fixChk
  l_end_r l_fixE_r l_fixT_r l_varE_r l_varT_r l_zero_r size_r
  curN read_of_holds MVerdict)
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld stR zeroD retI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {wr : Nat} {X : Address → Prop}

theorem safe_frame (k : Nat) (hk : k + 8 ≤ 128) (w : Cpu) (hrsp : w.regs.get .rsp = SP e) (wd : Bool) :
    SafeAcc e (Allowed e m a) [⟨wd, w.regs.get .rsp + BitVec.ofNat 64 k, 8⟩] := by
  have rm := h.room
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  intro acc hacc j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
  subst hacc
  simp only at hj ⊢
  rw [hrsp, spv]
  simp only [ofNat_add_lit, nv_nv]
  left
  exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)

/-- `mov %src, 0x30(%rsp)`. -/
theorem ps_st48 (hb : Big m a) {j : Nat} {w : Cpu} (hu : PS e m a wr X j w) (src : GPR) (len : Nat)
    (l : listed dsr j [stR .rsp src 0x30 len] = true) :
    ∃ tr s1, SPiece e m a w s1 tr 1 ∧ PS e m a wr X (j + len) s1 ∧ s1.regs = w.regs ∧
      s1.mem = w.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x30)) (w.regs.get src) ∧
      tr.map Prod.snd = [stR .rsp src 0x30 len] := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  have p := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines]) j (stR .rsp src 0x30 len) l w
    hu.rip hu.live (h.ps_text hu) (by simp [stR, Crypto.X86_64.isReturn]) (by simp [stR, isCall])
    (by rw [stR, accessOf_store]
        exact h.safe_frame 0x30 (by omega) w hu.rsp true)
    (by rw [hu.rsp]; exact h.dsp)
  rw [show X86.step (stR .rsp src 0x30 len) w = _ from movStore_step w hu.live src .rsp 0x30 len] at p
  have addr : w.regs.get .rsp + 0x30 = nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x30) := by
    rw [hu.rsp, spv, ofNat_add_lit]
  rw [addr] at p
  have so := h.scr_off (a.scratch + 120) (by omega) (by omega)
  refine ⟨_, _, p, ⟨hu.live, hu.df, ?_, hu.rsp, hu.rbx, hu.r12, hu.r14, hu.r15, h.mm_store48 hb hu.mm _, ?_, hu.r13, hu.rbp⟩, rfl, rfl, rfl⟩
  · show w.rip + _ = _; rw [hu.rip, pcOf_next]
  · show (w.mem.writeSize .q _ _).readSize .q _ = _
    rw [rd_over _ _ _ _ (by omega) (by omega) (by omega)]; exact hu.fin

theorem ps_movd {j : Nat} {w : Cpu} (hu : PS e m a wr X j w) (v : Val) (l : listed dsr j [movImmD v] = true) :
    ∃ tr s1, SPiece e m a w s1 tr 1 ∧ PS e m a wr X (j + 5) s1 ∧
      s1.regs.get .rax = (v &&& Size.d.mask &&& Size.d.mask) ∧ s1.mem = w.mem ∧
        (∀ g, g ≠ .rax → s1.regs.get g = w.regs.get g) ∧ tr.map Prod.snd = [movImmD v] := by
  have p := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines]) j (movImmD v) l w
    hu.rip hu.live (h.ps_text hu) (by simp [movImmD, Crypto.X86_64.isReturn]) (by simp [movImmD, isCall])
    (by simp [movImmD, accessOf_movImmD, safeAcc_nil]) (by rw [hu.rsp]; exact h.dsp)
  rw [show X86.step (movImmD v) w = {w with regs := w.regs.set .rax (v &&& Size.d.mask &&& Size.d.mask), rip := w.rip + BitVec.ofNat 64 5} from ssz_get_generalized_index.movImmD_step w hu.live .rax v 5] at p
  have ne : ∀ g, g ≠ .rax → ({w with regs := w.regs.set .rax (v &&& Size.d.mask &&& Size.d.mask), rip := w.rip + BitVec.ofNat 64 5} : Cpu).regs.get g = w.regs.get g := fun g hg => by
    show (w.regs.set .rax _).get g = _; rw [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  refine ⟨_, _, p, ⟨hu.live, hu.df, ?_, ?_, ?_, ?_, ?_, ?_, hu.mm, hu.fin, by rw [ne _ (by decide)]; exact hu.r13, by rw [ne _ (by decide)]; exact hu.rbp⟩, ?_⟩
  · show w.rip + _ = _; rw [hu.rip, pcOf_next]
  · rw [ne _ (by decide)]; exact hu.rsp
  · rw [ne _ (by decide)]; exact hu.rbx
  · rw [ne _ (by decide)]; exact hu.r12
  · rw [ne _ (by decide)]; exact hu.r14
  · rw [ne _ (by decide)]; exact hu.r15
  · exact ⟨by show (w.regs.set .rax _).get .rax = _; rw [Regs.get_set_same], rfl, ne, rfl⟩

theorem ps_zero {j : Nat} {w : Cpu} (hu : PS e m a wr X j w) (l : listed dsr j [zeroD] = true) :
    ∃ tr s1, SPiece e m a w s1 tr 1 ∧ PS e m a wr X (j + 2) s1 ∧ s1.regs.get .rax = 0 ∧ s1.mem = w.mem ∧ (∀ g, g ≠ .rax → s1.regs.get g = w.regs.get g) ∧
      tr.map Prod.snd = [zeroD] := by
  have p := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines]) j zeroD l w
    hu.rip hu.live (h.ps_text hu) (by simp [zeroD, Crypto.X86_64.isReturn]) (by simp [zeroD, isCall])
    (by simp [zeroD, accessOf_binRegReg, safeAcc_nil]) (by rw [hu.rsp]; exact h.dsp)
  rw [show X86.step zeroD w = _ from zeroEax_step w hu.live 2] at p
  have ne : ∀ g, g ≠ .rax → ({w with regs := w.regs.set .rax 0, rip := w.rip + BitVec.ofNat 64 2, flags := Flags.logic .d 0 (w.oracle.bits w.oracle.cursor) w.flags, oracle := w.oracle.draw.2} : Cpu).regs.get g =
      w.regs.get g := fun g hg => by
    show (w.regs.set .rax _).get g = _; rw [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  refine ⟨_, _, p, ⟨hu.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu.mm, hu.fin, by rw [ne _ (by decide)]; exact hu.r13, by rw [ne _ (by decide)]; exact hu.rbp⟩, ?_⟩
  · show (Flags.logic .d _ _ _).df = false; rw [Ssz.X86_64.df_logic]; exact hu.df
  · show w.rip + _ = _; rw [hu.rip, pcOf_next]
  · rw [ne _ (by decide)]; exact hu.rsp
  · rw [ne _ (by decide)]; exact hu.rbx
  · rw [ne _ (by decide)]; exact hu.r12
  · rw [ne _ (by decide)]; exact hu.r14
  · rw [ne _ (by decide)]; exact hu.r15
  · exact ⟨by show (w.regs.set .rax _).get .rax = _; rw [Regs.get_set_same], rfl, ne, rfl⟩

theorem ps_jmp {j : Nat} {w : Cpu} (hu : PS e m a wr X j w) (d : Val) (len T : Nat) (hT : T < dsr.bytes.size)
    (l : listed dsr j [⟨.jmp (.rel d), len⟩] = true)
    (tgt : BitVec.ofNat 64 (dsr.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (dsr.offset + T)) :
    ∃ tr s1, SPiece e m a w s1 tr 1 ∧ PS e m a wr X T s1 ∧ s1.regs = w.regs ∧ s1.mem = w.mem ∧ tr.map Prod.snd = [⟨.jmp (.rel d), len⟩] := by
  have p := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines]) j ⟨.jmp (.rel d), len⟩ l w
    hu.rip hu.live (h.ps_text hu) (by simp [Crypto.X86_64.isReturn]) (by simp [isCall])
    (by simp [accessOf_jmp, safeAcc_nil]) (by rw [hu.rsp]; exact h.dsp)
  have cn : canonical (w.rip + BitVec.ofNat 64 len + d) = true := by
    rw [hu.rip, pcOf_jump dsr e.link j len T d tgt]
    exact pcOf_canonical dsr (by simp [routines]) e.link h.adm.valid T hT
  rw [jmp_step w hu.live d len cn] at p
  refine ⟨_, _, p, ⟨hu.live, hu.df, ?_, hu.rsp, hu.rbx, hu.r12, hu.r14, hu.r15, hu.mm, hu.fin, hu.r13, hu.rbp⟩, rfl, rfl, rfl⟩
  show w.rip + _ + _ = _
  rw [hu.rip, pcOf_jump dsr e.link j len T d tgt]

end Setup

end Ssz.X86_64.ssz_deserialize
