import SszProofs.X86_64.ssz_deserialize_size.Tail3

/-! The tail, part 3: `err_exit` (0x173 to LEAVE) and `ok_exit` (0x171 to LEAVE with the size
store). -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.DeserializeSize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld stR zeroD retI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same movE)

theorem l_test173 : listed dsz 0x173 [testRR .rax] = true ∧ listed dsz (0x173 + 3) [jcc8 .ne 0x11] = true := by
  obtain ⟨-, h1⟩ := listed_cons2 l_zero_s (j' := 0x173) (by show _ + 2 = _; omega)
  obtain ⟨a1, h2⟩ := listed_cons2 h1 (j' := 0x173 + 3) (by show _ + 3 = _; omega)
  exact ⟨a1, h2⟩

theorem leave_lt : 0x189 < dsz.bytes.size := by rw [size_s]; decide

def errInstr : List Instr := [testRR .rax, jcc8 .ne 0x11]

def okInstr : List Instr :=
  [zeroD] ++ errInstr ++ [ld .rcx .rsp 0x30 5, stR .r14 .rcx 0 3, zeroD, jmp8 5]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {wr : Nat} {X : Address → Prop}

theorem ps_of_eq {j j' : Nat} {w g : Cpu} (hu : PS e m a wr X j w) (hl : g.ms = none) (hm : g.mem = w.mem)
    (hr : g.regs = w.regs) (hd : g.flags.df = w.flags.df) (hrip : g.rip = pcOf dsz e.link j') : PS e m a wr X j' g :=
  ⟨hl, by rw [hd]; exact hu.df, hrip, by rw [hr]; exact hu.rsp, by rw [hr]; exact hu.rbx, by rw [hr]; exact hu.r12,
    by rw [hr]; exact hu.r14, by rw [hr]; exact hu.r15, by rw [hm]; exact hu.mm, by rw [hm]; exact hu.fin⟩

/-- From the error label (0x173) with a non-zero status to LEAVE. -/
theorem err_exit {w : Cpu} {code : Nat} (hu : ErrSt dsz e m a wr X 0x173 code w) (hc0 : code ≠ 0) (hc : code < 2 ^ 64) :
    ∃ tr g, SPiece e m a w g tr 2 ∧ DExit e m a g code 0 ∧ tr.map Prod.snd = errInstr := by
  obtain ⟨l1, l2⟩ := l_test173
  obtain ⟨tr, g, p, gl, gm, gr, gd, gz, gnz, it⟩ := testjne (m := m) (a := a) (by simp [routines]) h.adm.valid 0x173 0x11 0x189
    leave_lt l1 l2 (by decide) hu.live (h.mm_text hu.mm) hu.rip (by rw [hu.rsp]; exact h.dsp)
  have nz : w.regs.get .rax ≠ 0 := by rw [hu.rax]; exact fun q => hc0 ((nv_eq_zero code hc).mp q)
  refine ⟨tr, g, p, ⟨gl, by rw [gd]; exact hu.df, by rw [gm]; exact h.mm_text hu.mm, gnz nz, by rw [gr]; exact hu.rsp,
    by rw [gr]; exact hu.rax, by rw [gm]; exact hu.mm.saved, fun q ns nw => ?_, fun h0 => absurd h0 hc0⟩, it⟩
  rw [gm]; exact hu.mm.keep q ns (fun x => nw (hu.mm.xw q x))

/-- From 0x171 (`xor %eax, %eax; test; jne` not taken, the size store) to LEAVE: 7 instructions. -/
theorem ok_exit (hb : Big m a) {w : Cpu} (hu : PS e m a wr X 0x171 w) (sz : Nat) (hsz : sz < 2 ^ 64)
    (szW : w.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x30)) = nv sz) :
    ∃ tr g, SPiece e m a w g tr 7 ∧ DExit e m a g 0 sz ∧ tr.map Prod.snd = okInstr := by
  have rm := h.room
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  obtain ⟨l1, l2⟩ := l_test173
  obtain ⟨tr1, s1, p1, u1, ax1, m1, _, i1⟩ := h.ps_zero hu (by
    obtain ⟨a1, -⟩ := listed_cons2 l_zero_s (j' := 0x173) (by show _ + 2 = _; omega); exact a1)
  obtain ⟨tr2, g, p2, gl, gm, gr, gd, gz, gnz, i2⟩ := testjne (m := m) (a := a) (by simp [routines]) h.adm.valid 0x173 0x11 0x189
    leave_lt l1 l2 (by decide) u1.live (h.ps_text u1) u1.rip (by rw [u1.rsp]; exact h.dsp)
  have u2 : PS e m a wr X (0x173 + 5) g := h.ps_of_eq u1 gl gm gr gd (gz (by rw [ax1]))
  have l_ok : listed dsz 0x178 [ld .rcx .rsp 0x30 5, stR .r14 .rcx 0 3, zeroD, jmp8 5, movE] = true := l_ok_s
  obtain ⟨a1, h1⟩ := listed_cons2 l_ok (j' := 0x17d) (by show _ + 5 = _; omega)
  obtain ⟨a2, h2⟩ := listed_cons2 h1 (j' := 0x180) (by show _ + 3 = _; omega)
  obtain ⟨a3, h3⟩ := listed_cons2 h2 (j' := 0x182) (by show _ + 2 = _; omega)
  obtain ⟨a4, -⟩ := listed_cons2 h3 (j' := 0x184) (by show _ + 2 = _; omega)
  obtain ⟨tr3, s3, p3, u3, rcx3, m3, _, i3⟩ := h.ps_ld u2 .rcx .rsp 0x30 5 (Or.inr rfl) a1
    (h.safe_frame 0x30 (by omega) g u2.rsp false)
  have sz3 : s3.regs.get .rcx = nv sz := by
    rw [rcx3, u2.rsp, spv, ofNat_add_lit, gm, m1]; exact szW
  have fit := h.entry.2.2.2.2.1
  have fit8 : a.size + 8 ≤ 2 ^ 64 := fit
  have ta : TextApart e.link (nv a.size) :=
    h.textApart_writable a.size fit8 (fun k hk => Or.inl (within_nv fit8 hk))
  have addZero (x : Val) : x + (0 : Val) = x := BitVec.add_zero x
  have p4 := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsz (by simp [routines]) (0x17d + 0) (stR .r14 .rcx 0 3) a2 s3
    (by rw [u3.rip]) u3.live (h.ps_text u3) (by simp [stR, Crypto.X86_64.isReturn]) (by simp [stR, isCall])
    (by
      rw [stR, accessOf_store, u3.r14, addZero]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      have hk8 : k < 8 := hk
      simp only
      right; right
      simp only [Allowed, if_true]
      rw [nv_add, toNat_ofNat_lt (show k < 2 ^ 64 by omega)]
      exact Or.inl (within_nv fit8 hk8))
    (by rw [u3.rsp]; exact h.dsp)
  rw [show X86.step (stR .r14 .rcx 0 3) s3 = _ from movStore_step s3 u3.live .rcx .r14 0 3, u3.r14, addZero, sz3] at p4
  generalize hs4 : ({s3 with mem := s3.mem.writeSize .q (nv a.size) (nv sz), rip := s3.rip + BitVec.ofNat 64 3} : Cpu) = s4 at p4
  have l4 : s4.ms = none := by rw [← hs4]; exact u3.live
  have m4 : s4.mem = s3.mem.writeSize .q (nv a.size) (nv sz) := by rw [← hs4]
  have r4 : s4.regs = s3.regs := by rw [← hs4]
  have f4 : s4.flags = s3.flags := by rw [← hs4]
  have pc4 : s4.rip = pcOf dsz e.link 0x180 := by
    rw [← hs4]; show s3.rip + _ = _; rw [u3.rip, pcOf_next]
  have t4 : TextLoaded e.link s4.mem := by rw [m4, textLoaded_store ta]; exact h.ps_text u3
  have sp4 : s4.regs.get .rsp = SP e := by rw [r4]; exact u3.rsp
  have p5 := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsz (by simp [routines]) 0x180 zeroD a3 s4 pc4 l4 t4
    (by simp [zeroD, Crypto.X86_64.isReturn]) (by simp [zeroD, isCall]) (by simp [zeroD, accessOf_binRegReg, safeAcc_nil])
    (by rw [sp4]; exact h.dsp)
  rw [show X86.step zeroD s4 = _ from zeroEax_step s4 l4 2] at p5
  generalize hs5 : ({s4 with regs := s4.regs.set .rax 0, rip := s4.rip + BitVec.ofNat 64 2, flags := Flags.logic .d 0 (s4.oracle.bits s4.oracle.cursor) s4.flags, oracle := s4.oracle.draw.2} : Cpu) = s5 at p5
  have l5 : s5.ms = none := by rw [← hs5]; exact l4
  have m5 : s5.mem = s4.mem := by rw [← hs5]
  have d5 : s5.flags.df = false := by
    rw [← hs5]; show (Flags.logic .d _ _ _).df = false; rw [Ssz.X86_64.df_logic, f4]; exact u3.df
  have pc5 : s5.rip = pcOf dsz e.link 0x182 := by
    rw [← hs5]; show s4.rip + _ = _; rw [pc4, pcOf_next]
  have sp5 : s5.regs.get .rsp = SP e := by
    rw [← hs5]; show (s4.regs.set .rax 0).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact sp4
  have ax5 : s5.regs.get .rax = nv 0 := by
    rw [← hs5]; show (s4.regs.set .rax 0).get .rax = _; rw [Regs.get_set_same]; rfl
  have t5 : TextLoaded e.link s5.mem := by rw [m5]; exact t4
  have p6 := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsz (by simp [routines]) 0x182 (jmp8 5) a4 s5 pc5 l5 t5
    (by simp [jmp8, Crypto.X86_64.isReturn]) (by simp [jmp8, isCall]) (by simp [jmp8, accessOf_jmp, safeAcc_nil])
    (by rw [sp5]; exact h.dsp)
  have cn : canonical (s5.rip + BitVec.ofNat 64 2 + 5) = true := by
    rw [pc5, pcOf_jump dsz e.link 0x182 2 0x189 5 (by decide)]
    exact pcOf_canonical dsz (by simp [routines]) e.link h.adm.valid _ leave_lt
  rw [show X86.step (jmp8 5) s5 = {s5 with rip := s5.rip + BitVec.ofNat 64 2 + 5} from jmp_step s5 l5 5 2 cn] at p6
  have piece := ((((p1.append p2).append p3).append p4).append p5).append p6
  refine ⟨_, _, piece.congr rfl rfl, ⟨l5, d5, t5, ?_, sp5, ax5, ?_, fun q ns nw => ?_, fun _ => ⟨hsz, ?_⟩⟩, ?_⟩
  · show s5.rip + _ + _ = _
    rw [pc5, pcOf_jump dsz e.link 0x182 2 0x189 5 (by decide)]
  · show Saved e s5.mem
    rw [m5, m4]
    intro q lo hi
    have ns : ¬Within a.size 8 q := fun c => h.writable_not_stack (Or.inl c) (h.stack_frame q (by omega) hi)
    unfold Within at ns
    rw [store_nat_outside _ _ fit8 _ _ (by omega)]
    exact u3.mm.saved q lo hi
  · have ns' : ¬Within a.size 8 q := fun c => nw (Or.inl c)
    unfold Within at ns'
    show s5.mem.read q = m q
    rw [m5, m4, store_nat_outside _ _ fit8 _ _ (by omega)]
    exact u3.mm.keep q ns (fun x => nw (u3.mm.xw q x))
  · exact u64_of_read _ _ _ fit8 hsz (by rw [m5, m4]; exact load_store _ _ _)
  · simp [okInstr, errInstr, i1, i2, i3]

end Setup

end Ssz.X86_64.DeSer
