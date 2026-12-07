import SszProofs.X86_64.ssz_deserialize.Chk2

/-! The pieces of the tail of DE_TOP: `test %rax, %rax; jne` (`testjne`), single loads and stores
of the frame, and the memory facts of the stores to the frame word `SP + 0x30`. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsr jcc8 jcc32 jmp8 jmp32 cmpRI cmpRR testRR movImmD subRR fixChk
  l_end_r l_fixE_r l_fixT_r l_varE_r l_varT_r l_zero_r size_r)
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld stR zeroD retI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

theorem ne_logic (v : Val) (af : Bool) (f : Flags) : Cc.ne.eval (Flags.logic .q v af f) = decide (v ≠ 0) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, and_mask_q]
  rw [Bool.eq_iff_iff]; simp

/-- `test %rax, %rax` and `jne`: two instructions; registers and memory kept. -/
theorem testjneLen {r : Routine} {e : Env} {m : Bytes} {a : Args} (hm : r ∈ routines) (valid : e.link.Valid) (j : Nat)
    (d : Val) (len T : Nat) (hT : T < r.bytes.size) (l1 : listed r j [testRR .rax] = true)
    (l2 : listed r (j + 3) [⟨.jcc .ne d, len⟩] = true)
    (tgt : BitVec.ofNat 64 (r.offset + (j + 3)) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (r.offset + T))
    {f : Cpu} (live : f.ms = none) (text : TextLoaded e.link f.mem) (rip : f.rip = pcOf r e.link j)
    (dsp : (e.cpu.regs.get .rsp + 8 - f.regs.get .rsp).toNat ≤ 4000) :
    ∃ tr g, SPiece e m a f g tr 2 ∧ g.ms = none ∧ g.mem = f.mem ∧ g.regs = f.regs ∧ g.flags.df = f.flags.df ∧
      (f.regs.get .rax = 0 → g.rip = pcOf r e.link (j + 3 + len)) ∧ (f.regs.get .rax ≠ 0 → g.rip = pcOf r e.link T) ∧
      tr.map Prod.snd = [testRR .rax, ⟨.jcc .ne d, len⟩] := by
  have p1 := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) r hm j (testRR .rax) l1 f rip live text rfl rfl
    (by simp [testRR, accessOf_binRegReg, safeAcc_nil]) dsp
  rw [show X86.step (testRR .rax) f = _ from ssz_get_generalized_index.testRR_step f live .rax 3] at p1
  generalize ht : ({f with rip := f.rip + BitVec.ofNat 64 3, flags := Flags.logic .q (f.regs.get .rax) (f.oracle.bits f.oracle.cursor) f.flags, oracle := f.oracle.draw.2} : Cpu) = t at p1
  have tl : t.ms = none := by rw [← ht]; exact live
  have tm : t.mem = f.mem := by rw [← ht]
  have tr : t.regs = f.regs := by rw [← ht]
  have td : t.flags.df = f.flags.df := by rw [← ht]; show (Flags.logic .q _ _ _).df = _; rw [Ssz.X86_64.df_logic]
  have tp : t.rip = pcOf r e.link (j + 3) := by rw [← ht]; show f.rip + _ = _; rw [rip, pcOf_next]
  have p2 := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) r hm (j + 3) (⟨.jcc .ne d, len⟩) l2 t tp tl
    (by rw [tm]; exact text) rfl rfl (by simp [accessOf_jcc, safeAcc_nil]) (by rw [tr]; exact dsp)
  have ev : Cc.ne.eval t.flags = decide (f.regs.get .rax ≠ 0) := by
    rw [← ht]; exact ne_logic _ _ _
  have cn : canonical (t.rip + BitVec.ofNat 64 len + d) = true := by
    rw [tp, pcOf_jump r e.link (j + 3) len T d tgt]; exact pcOf_canonical r hm e.link valid T hT
  have st : X86.step (⟨.jcc .ne d, len⟩) t = {t with rip := (X86.step (⟨.jcc .ne d, len⟩) t).rip} := by
    by_cases hc : f.regs.get .rax = 0
    · rw [jcc_not t tl .ne d len (by rw [ev]; exact decide_eq_false (not_not.mpr hc))]
    · rw [jcc_taken t tl .ne d len (by rw [ev]; exact decide_eq_true hc) cn]
  refine ⟨_, _, p1.append p2, ?_, ?_, ?_, ?_, fun hz => ?_, fun hnz => ?_, rfl⟩
  · rw [st]; exact tl
  · rw [st]; exact tm
  · rw [st]; exact tr
  · rw [st]; exact td
  · rw [jcc_not t tl .ne d len (by rw [ev]; exact decide_eq_false (not_not.mpr hz))]
    show t.rip + _ = _
    rw [tp, pcOf_next]
  · rw [jcc_taken t tl .ne d len (by rw [ev]; exact decide_eq_true hnz) cn]
    show t.rip + _ + _ = _
    rw [tp, pcOf_jump r e.link (j + 3) len T d tgt]

theorem testjne {r : Routine} {e : Env} {m : Bytes} {a : Args} (hm : r ∈ routines) (valid : e.link.Valid) (j : Nat)
    (d : Val) (T : Nat) (hT : T < r.bytes.size) (l1 : listed r j [testRR .rax] = true)
    (l2 : listed r (j + 3) [jcc8 .ne d] = true)
    (tgt : BitVec.ofNat 64 (r.offset + (j + 3)) + BitVec.ofNat 64 2 + d = BitVec.ofNat 64 (r.offset + T))
    {f : Cpu} (live : f.ms = none) (text : TextLoaded e.link f.mem) (rip : f.rip = pcOf r e.link j)
    (dsp : (e.cpu.regs.get .rsp + 8 - f.regs.get .rsp).toNat ≤ 4000) :
    ∃ tr g, SPiece e m a f g tr 2 ∧ g.ms = none ∧ g.mem = f.mem ∧ g.regs = f.regs ∧ g.flags.df = f.flags.df ∧
      (f.regs.get .rax = 0 → g.rip = pcOf r e.link (j + 5)) ∧ (f.regs.get .rax ≠ 0 → g.rip = pcOf r e.link T) ∧
      tr.map Prod.snd = [testRR .rax, jcc8 .ne d] := by
  exact testjneLen hm valid j d 2 T hT l1 l2 tgt live text rip dsp

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {r : Routine} {wr : Nat} {X : Address → Prop}

/-- A store of a word at `SP + 0x30` keeps the walk's memory facts. -/
theorem mm_store48 (hb : Big m a) {M : Mem} (hm : Mm e m a wr X M) (x : Val) :
    Mm e m a wr X (M.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x30)) x) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  refine ⟨hm.xw, hm.hX, fun p ns nx => ?_, fun p lo hi => ?_, ?_⟩
  · have o := (h.stack_iff p).not.mp ns
    rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
    exact hm.keep p ns nx
  · rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
    exact hm.saved p lo hi
  · apply hm.ctx.transfer (by omega)
    intro p cb
    have ns : ¬stack e p := fun st => h.writable_not_stack (h.ctx_w hb p cb) st
    have o := (h.stack_iff p).not.mp ns
    rw [store_nat_outside _ _ (by omega) _ _ (by omega)]

/-- A word of the frame at `SP + k` (`k` apart from `0x30..0x38`) after a store at `SP + 0x30`. -/
theorem rd_store48 (M : Mem) (x : Val) (k : Nat) (hk : k + 8 ≤ 0x30 ∨ 0x38 ≤ k) (hk2 : k + 8 ≤ 128) :
    (M.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x30)) x).readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + k)) =
      M.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + k)) := by
  have rm := h.room
  exact rd_over _ _ _ _ (by omega) (by omega) (by omega)

end Setup

end Ssz.X86_64.ssz_deserialize
