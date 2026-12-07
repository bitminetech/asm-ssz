import SszProofs.X86_64.ssz_serialize_size.CallRun

/-! After the measuring call (offset 0xc4): `test %rax, %rax` and `jne` to LEAVE 48 (`chk`:
2 instructions, to offset 0xc4 when the status is 0, else to LEAVE 48 with the status kept);
for `ssz_serialize_size` then the size word `24 + cursor.out` stored at `size`,
`xor %eax, %eax` and `jmp` to label 90 (offset 217). -/
namespace Ssz.X86_64.SerTop
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved ld stR zeroD rip_add)
open Ssz.X86_64.ssz_hash_tree_root (jmpI)

theorem tail_plain : ∀ i ∈ sizeTail, Crypto.X86_64.isReturn i = false ∧ isCall i = false := by
  simp [sizeTail, Crypto.X86_64.isReturn, isCall, ld, stR]

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem tail_facts :
    (runBlock sizeTail s).ms = none ∧ (runBlock sizeTail s).rip = s.rip + BitVec.ofNat 64 12 ∧
    (runBlock sizeTail s).mem = s.mem.writeSize .q (s.regs.get .r15) (s.mem.readSize .q (s.regs.get .rsp + 0x20) + 0x18) ∧
    (runBlock sizeTail s).flags.df = s.flags.df ∧
    (∀ g, g ≠ .rax → (runBlock sizeTail s).regs.get g = s.regs.get g) := by
  simp only [runBlock, sizeTail, List.foldl, ld, stR]
  simp only [movLoad_step, addRI_step, movStore_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, by simp [Ssz.X86_64.df_add], ?_⟩
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · intro g hg
    simp (config := {decide := true}) [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]

theorem tail_access :
    accessList (observe s sizeTail) = [⟨false, s.regs.get .rsp + 0x20, 8⟩, ⟨true, s.regs.get .r15, 8⟩] := by
  simp only [observe, sizeTail, ld, stR, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movLoad_step, addRI_step, live]
  simp (config := {decide := true}) [accessOf_load, accessOf_store, accessOf_binRegImm, Regs.get_set_ne]

theorem tail_rsp : ∀ x ∈ observe s sizeTail, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, sizeTail, ld, stR]
  simp (config := {decide := true}) [movLoad_step, addRI_step, movStore_step, live, Regs.get_set_ne]

theorem tail_straight (link : Link) (text : TextLoaded link s.mem) (ta : TextApart link (s.regs.get .r15)) :
    Straight link sizeTail s := by
  simp only [Straight, sizeTail, ld, stR]
  simp only [movLoad_step, addRI_step, movStore_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store ta]

end

theorem read_of_holds (M : Mem) (x v : Nat) (hv : HoldsU64 (fun p => M.read p) x v) :
    M.readSize .q (nv x) = nv v := by
  rw [u64_read_local M.read M x (fun _ _ => rfl)]; exact congrArg nv hv.2

theorem ne_logic (v : Val) (af : Bool) (f : Flags) : Cc.ne.eval (Flags.logic .q v af f) = decide (v ≠ 0) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, and_mask_q]
  rw [Bool.eq_iff_iff]; simp

namespace Setup
variable {r : Routine} {e : Env} {m : Bytes} {a : Args} {R : Address → Prop} (h : Setup r e m a R)
include h

/-- `test %rax, %rax` and `jne`: 2 instructions from the state after the measuring call (offset
0xbf) to offset 0xc4 when the status is 0, else to LEAVE 48 (`jE + 5`). Registers and memory
are kept. -/
theorem chk (C : TopCode r) {f : Cpu} (live : f.ms = none) (text : TextLoaded e.link f.mem)
    (df : f.flags.df = false) (rip : f.rip = pcOf r e.link 0xbf) (rsp : f.regs.get .rsp = SP e) :
    ∃ tr g, SPiece e m a R f g tr 2 ∧ g.ms = none ∧ g.mem = f.mem ∧ g.regs = f.regs ∧ g.flags.df = false ∧
      (f.regs.get .rax = 0 → g.rip = pcOf r e.link 0xc4) ∧
      (f.regs.get .rax ≠ 0 → g.rip = pcOf r e.link (C.jE + 5)) := by
  have dsp := h.dsp
  have p1 := one_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) r C.member 0xbf testI C.l_test f rip live text
    rfl rfl (by simp [testI, accessOf_binRegReg, safeAcc_nil]) (by rw [rsp]; exact dsp)
  rw [show X86.step testI f = _ from testRR_step f live .rax 3] at p1
  generalize ht : ({f with rip := f.rip + BitVec.ofNat 64 3, flags := Flags.logic .q (f.regs.get .rax) (f.oracle.bits f.oracle.cursor) f.flags, oracle := f.oracle.draw.2} : Cpu) = t at p1
  have tl : t.ms = none := by rw [← ht]; exact live
  have tm : t.mem = f.mem := by rw [← ht]
  have tr : t.regs = f.regs := by rw [← ht]
  have td : t.flags.df = false := by rw [← ht]; show (Flags.logic .q _ _ _).df = false; rw [Ssz.X86_64.df_logic, df]
  have tp : t.rip = pcOf r e.link 0xc2 := by rw [← ht]; show f.rip + _ = _; rw [rip, pcOf_next]
  have p2 := one_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) r C.member 0xc2 (jneI C.dn) C.l_jne t tp tl
    (by rw [tm]; exact text) rfl rfl (by simp [jneI, accessOf_jcc, safeAcc_nil]) (by rw [tr, rsp]; exact dsp)
  have ev : Cc.ne.eval t.flags = decide (f.regs.get .rax ≠ 0) := by
    rw [← ht]; exact ne_logic _ _ _
  have jE_lt : C.jE + 5 < r.bytes.size := by rw [C.size]; omega
  have cn : canonical (t.rip + BitVec.ofNat 64 2 + C.dn) = true := by
    rw [tp, jne_target]; exact pcOf_canonical r C.member e.link h.adm.valid (C.jE + 5) jE_lt
  have st : X86.step (jneI C.dn) t = {t with rip := (X86.step (jneI C.dn) t).rip} := by
    unfold jneI
    by_cases hc : f.regs.get .rax = 0
    · rw [jcc_not t tl .ne C.dn 2 (by rw [ev]; exact decide_eq_false (not_not.mpr hc))]
    · rw [jcc_taken t tl .ne C.dn 2 (by rw [ev]; exact decide_eq_true hc) cn]
  refine ⟨_, _, p1.append p2, ?_, ?_, ?_, ?_, fun hz => ?_, fun hnz => ?_⟩
  · rw [st]; exact tl
  · rw [st]; exact tm
  · rw [st]; exact tr
  · rw [st]; exact td
  · unfold jneI
    rw [jcc_not t tl .ne C.dn 2 (by rw [ev]; exact decide_eq_false (not_not.mpr hz))]
    show t.rip + _ = _
    rw [tp, pcOf_next]
  · unfold jneI
    rw [jcc_taken t tl .ne C.dn 2 (by rw [ev]; exact decide_eq_true hnz) cn]
    show t.rip + _ + _ = _
    rw [tp, jne_target]

end Setup

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {R : Address → Prop} (h : Setup serialize_size e m a R)
include h

/-- The size word, `xor` and `jmp`: 5 instructions from 0xc4 to label 90 (217). -/
theorem size_tail {f : Cpu} (n : Nat) (hn : n + 24 < 2 ^ 64) (live : f.ms = none) (text : TextLoaded e.link f.mem)
    (df : f.flags.df = false) (rip : f.rip = pcOf serialize_size e.link 0xc4) (rsp : f.regs.get .rsp = SP e)
    (r15 : f.regs.get .r15 = nv a.out) (cur : HoldsU64 (fun p => f.mem.read p) (curN e) n) (sv : Saved e f.mem) :
    ∃ tr g, SPiece e m a R f g tr 5 ∧ Exit serialize_size e (212 + 5) g ∧ g.regs.get .rax = 0 ∧
      g.mem = f.mem.writeSize .q (nv a.out) (nv (n + 24)) := by
  have rm := h.room
  have dsp := h.dsp
  have oF := h.outFit
  have o8 := h.outN8
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 104) := rfl
  have ta : TextApart e.link (f.regs.get .r15) := by
    rw [r15]
    exact h.textApart_writable _ (by omega) (fun k hk => Or.inl (within_nv oF (by omega)))
  obtain ⟨tr1, p1⟩ := block_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) serialize_size sizeCode.member
    0xc4 sizeTail l_sizeTail f rip (tail_straight f live e.link text ta) tail_plain (by
      rw [tail_access f live, rsp, r15, spv, ofNat_add_lit]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stack_sp 32 j (by omega)
      · right; right; simp only [Allowed, if_true]
        rw [nv_add, toNat_ofNat_lt (show j < 2 ^ 64 by omega)]
        exact Or.inl (within_nv oF (by omega)))
    (fun x hx => by rw [tail_rsp f live x hx, rsp]; exact dsp)
  obtain ⟨l1, rip1, mem1, df1, g1⟩ := tail_facts f live
  generalize hs1 : runBlock sizeTail f = s1 at p1 l1 rip1 mem1 df1 g1
  have rd : f.mem.readSize .q (f.regs.get .rsp + 0x20) = nv n := by
    rw [rsp, spv, ofNat_add_lit, show (e.cpu.regs.get .rsp).toNat - 104 + 0x20 = curN e by unfold curN; omega]
    exact read_of_holds _ _ _ cur
  have mem1' : s1.mem = f.mem.writeSize .q (nv a.out) (nv (n + 24)) := by
    rw [mem1, rd, r15, ofNat_add_lit]
  have text1 : TextLoaded e.link s1.mem := by
    rw [mem1', textLoaded_store (by rw [r15] at ta; exact ta)]; exact text
  have sp1 : s1.regs.get .rsp = SP e := by rw [g1 .rsp (by decide), rsp]
  have pc1 : s1.rip = pcOf serialize_size e.link 0xd0 := by rw [rip1, rip, pcOf_next]
  have p2 := one_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) serialize_size sizeCode.member 0xd0 zeroD
    l_sizeZero s1 pc1 l1 text1 rfl rfl (by simp [zeroD, accessOf_binRegReg, safeAcc_nil]) (by rw [sp1]; exact dsp)
  have st := zeroEax_step s1 l1 2
  rw [show X86.step zeroD s1 = _ from st] at p2
  generalize hz : ({s1 with regs := s1.regs.set .rax 0, rip := s1.rip + BitVec.ofNat 64 2, flags := Flags.logic .d 0 (s1.oracle.bits s1.oracle.cursor) s1.flags, oracle := s1.oracle.draw.2} : Cpu) = z at p2
  have zl : z.ms = none := by rw [← hz]; exact l1
  have zp : z.rip = pcOf serialize_size e.link 0xd2 := by rw [← hz]; show s1.rip + _ = _; rw [pc1, pcOf_next]
  have zm : z.mem = s1.mem := by rw [← hz]
  have zs : z.regs.get .rsp = SP e := by
    rw [← hz]; show (s1.regs.set .rax 0).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact sp1
  have za : z.regs.get .rax = 0 := by rw [← hz]; show (s1.regs.set .rax 0).get .rax = _; rw [Regs.get_set_same]
  have zd : z.flags.df = false := by
    rw [← hz]; show (Flags.logic .d 0 _ s1.flags).df = false; rw [Ssz.X86_64.df_logic, df1, df]
  have p3 := one_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) serialize_size sizeCode.member 0xd2 jmpI
    l_sizeJmp z zp zl (by rw [zm]; exact text1) rfl rfl (by simp [jmpI, accessOf_jmp, safeAcc_nil])
    (by rw [zs]; exact dsp)
  have cn : canonical (z.rip + BitVec.ofNat 64 2 + 5) = true := by
    rw [zp, sizeJmp_target]; exact pcOf_canonical serialize_size sizeCode.member e.link h.adm.valid 0xd9 (by decide +kernel)
  rw [show X86.step jmpI z = {z with rip := z.rip + BitVec.ofNat 64 2 + 5} from jmp_step z zl 5 2 cn] at p3
  have svz : Saved e z.mem := by
    rw [zm, mem1']
    intro p lo hi
    rw [store_nat_outside _ _ (by omega) _ _ (by
      have ns : ¬Within a.out a.outN p := fun q => h.writable_not_stack (Or.inl q) (h.stack_frame p (by omega) hi)
      unfold Within at ns; omega)]
    exact sv p lo hi
  refine ⟨_, _, (p1.append p2).append p3, ⟨zl, by rw [zm]; exact text1, zd,
    by show z.rip + _ + _ = _; rw [zp, sizeJmp_target], zs, svz⟩, za, by rw [zm, mem1']⟩

end Setup

end Ssz.X86_64.SerTop
