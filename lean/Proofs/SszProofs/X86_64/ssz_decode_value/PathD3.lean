import SszProofs.X86_64.ssz_decode_value.PathD2

/-! Group (d) on x86-64: the call setup of label 30, offsets 392 to 435 (10 steps).

392 `mov 0x8(%r13), %r8` (`c` = the cursor's `next`), 396 `mov %r8, 0x48(%rsp)`, 401, 405 the
child slot's `p` and `b`, 410 `movq $1, 0x10(%rsp)` (nested), 419 `mov %rbp, 0x18(%rsp)` (the
scope), 424 to 433 the four arguments. `Setup.d_setup`: `CallAt` at 436 for the `contPart`
child, the local 0x48 = `c`, R14 and R15 kept. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
/-- 392 to 435: the child slot and the arguments of the `contPart` call. -/
theorem d_setup_observed (rs : RegionOffStack e m a) {u : Cpu} (hc : Core e m a u) (pc : u.rip = pcOf dv e.link 398)
    (cur : CurAt e m a u (st0 m a)) (rbp : u.regs.get .rbp = nv (scope m a))
    (top : TopCall m a (nodeIndex m a) ⟨next m a, next m a, formNested⟩ (scope m a) (st0 m a)) :
    ∃ tr v, DPiece e m a u v tr 10 ∧
      CallAt e m a v 442 (nodeIndex m a) ⟨next m a, next m a, formNested⟩ (scope m a) (st0 m a) ∧
      v.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv (next m a) ∧
      v.regs.get .r14 = u.regs.get .r14 ∧ v.regs.get .r15 = u.regs.get .r15 ∧
      tr.map Prod.snd = [i398, i402, i407, i411, i416, i425, i430, i433, i436, i439] ∧
      accessList (observe u (tr.map Prod.snd)) =
        [⟨false, nv a.cursor + 0x8#64, 8⟩,
         ⟨true, SP e + 0x48#64, 8⟩,
         ⟨true, SP e + 0x0#64, 8⟩,
         ⟨true, SP e + 0x8#64, 8⟩,
         ⟨true, SP e + 0x10#64, 8⟩,
         ⟨true, SP e + 0x18#64, 8⟩] := by
  have ds := h.dsp
  have he := h.entry
  have cf := h.cursor_fits
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have hc' := hc
  obtain ⟨⟨live, text, df, rsp, r13, _, _, _⟩, rbx, r12, _, _, _⟩ := hc'
  have hn64 : next m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hs64 : scope m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  -- 392: r8 := [cursor + 8]
  have st1 := movLoad_step u live .r8 .r13 0x8#64 4
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 398 i398 i398_l u pc
    live text rfl rfl (by
      rw [show accessOf i398 u = _ from accessOf_load u 4 .r8 .r13 0x8#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      exact allowed_rd (Or.inl (by rw [r13]; exact h.cursor_readable _ (h.cursor_byte 8 j (Or.inr rfl) hj))))
    (by rw [rsp]; exact ds)
  generalize hs1 : X86.step i398 u = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact live
  have rp1 : s1.rip = pcOf dv e.link 402 := by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next]
  have m1 : s1.mem = u.mem := by rw [st1]
  have g1 : ∀ g, g ≠ .r8 → s1.regs.get g = u.regs.get g := by
    intro g hg; rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have x1 : s1.regs.get .r8 = nv (next m a) := by
    have : s1.regs.get .r8 = nv (st0 m a).next := by
      rw [st1]; simp only [Regs.get_set_same, r13]
      rw [h.cur8']
      exact cur.nextWord
    exact this
  have sp1 : s1.regs.get .rsp = SP e := by rw [g1 _ (by decide)]; exact rsp
  -- 396: [SP + 0x48] := r8
  have st2 := movStore_step s1 l1 .r8 .rsp 0x48#64 5
  have p2 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 402 i402 i402_l s1 rp1
    l1 (by rw [m1]; exact text) rfl rfl (by
      rw [show accessOf i402 s1 = _ from accessOf_store s1 5 .rsp .r8 0x48#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp1]; exact h.stack_local 0x48 (by omega) j hj)
    (by rw [sp1]; exact ds)
  generalize hs2 : X86.step i402 s1 = s2 at p2 st2
  have l2 : s2.ms = none := by rw [st2]; exact l1
  have rp2 : s2.rip = pcOf dv e.link 407 := by rw [st2]; show s1.rip + _ = _; rw [rp1, pcOf_next]
  have g2 : ∀ g, s2.regs.get g = s1.regs.get g := by intro g; rw [st2]
  have m2 : s2.mem = s1.mem.writeSize .q (nv (rE e - 168 + 0x48)) (nv (next m a)) := by
    rw [st2]; show s1.mem.writeSize .q (s1.regs.get .rsp + 0x48#64) (s1.regs.get .r8) = _
    rw [sp1, x1, h.sp_add]
  have F2 := h.frame_store 0x48 (Or.inr ⟨by omega, by omega⟩) _ m2
  have sp2 : s2.regs.get .rsp = SP e := by rw [g2]; exact sp1
  -- 401: [SP] := r8
  have st3 := movStore_step s2 l2 .r8 .rsp 0x0#64 4
  have p3 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 407 i407 i407_l s2 rp2
    l2 (by rw [m2]; exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr (by rw [m1]; exact text))
    rfl rfl (by
      rw [show accessOf i407 s2 = _ from accessOf_store s2 4 .rsp .r8 0x0#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp2]; exact h.stack_local 0x0 (by omega) j hj)
    (by rw [sp2]; exact ds)
  generalize hs3 : X86.step i407 s2 = s3 at p3 st3
  have l3 : s3.ms = none := by rw [st3]; exact l2
  have rp3 : s3.rip = pcOf dv e.link 411 := by rw [st3]; show s2.rip + _ = _; rw [rp2, pcOf_next]
  have g3 : ∀ g, s3.regs.get g = s2.regs.get g := by intro g; rw [st3]
  have m3 : s3.mem = s2.mem.writeSize .q (nv (rE e - 168 + 0x0)) (nv (next m a)) := by
    rw [st3]; show s2.mem.writeSize .q (s2.regs.get .rsp + 0x0#64) (s2.regs.get .r8) = _
    rw [sp2, g2, x1, h.sp_add]
  have F3 := h.frame_store 0x0 (Or.inl (by omega)) _ m3
  have sp3 : s3.regs.get .rsp = SP e := by rw [g3]; exact sp2
  have t3 : TextLoaded e.link s3.mem := by
    rw [m3]; refine (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr ?_
    rw [m2]; exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr (by rw [m1]; exact text)
  -- 405: [SP + 8] := r8
  have st4 := movStore_step s3 l3 .r8 .rsp 0x8#64 5
  have p4 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 411 i411 i411_l s3 rp3
    l3 t3 rfl rfl (by
      rw [show accessOf i411 s3 = _ from accessOf_store s3 5 .rsp .r8 0x8#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp3]; exact h.stack_local 0x8 (by omega) j hj)
    (by rw [sp3]; exact ds)
  generalize hs4 : X86.step i411 s3 = s4 at p4 st4
  have l4 : s4.ms = none := by rw [st4]; exact l3
  have rp4 : s4.rip = pcOf dv e.link 416 := by rw [st4]; show s3.rip + _ = _; rw [rp3, pcOf_next]
  have g4 : ∀ g, s4.regs.get g = s3.regs.get g := by intro g; rw [st4]
  have m4 : s4.mem = s3.mem.writeSize .q (nv (rE e - 168 + 0x8)) (nv (next m a)) := by
    rw [st4]; show s3.mem.writeSize .q (s3.regs.get .rsp + 0x8#64) (s3.regs.get .r8) = _
    rw [sp3, g3, g2, x1, h.sp_add]
  have F4 := h.frame_store 0x8 (Or.inl (by omega)) _ m4
  have sp4 : s4.regs.get .rsp = SP e := by rw [g4]; exact sp3
  have t4 : TextLoaded e.link s4.mem := by
    rw [m4]; exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr t3
  -- 410: [SP + 0x10] := 1
  have st5 := stImm_step s4 l4 .rsp 0x10#64 0x1#64 9
  have p5 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 416 i416 i416_l s4 rp4
    l4 t4 rfl rfl (by
      rw [show accessOf i416 s4 = _ from accessOf_stImm s4 9 .rsp 0x10#64 0x1#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp4]; exact h.stack_local 0x10 (by omega) j hj)
    (by rw [sp4]; exact ds)
  generalize hs5 : X86.step i416 s4 = s5 at p5 st5
  have l5 : s5.ms = none := by rw [st5]; exact l4
  have rp5 : s5.rip = pcOf dv e.link 425 := by rw [st5]; show s4.rip + _ = _; rw [rp4, pcOf_next]
  have g5 : ∀ g, s5.regs.get g = s4.regs.get g := by intro g; rw [st5]
  have m5 : s5.mem = s4.mem.writeSize .q (nv (rE e - 168 + 0x10)) (nv 1) := by
    rw [st5]; show s4.mem.writeSize .q (s4.regs.get .rsp + 0x10#64) 0x1#64 = _
    rw [sp4, h.sp_add]
  have F5 := h.frame_store 0x10 (Or.inl (by omega)) _ m5
  have sp5 : s5.regs.get .rsp = SP e := by rw [g5]; exact sp4
  have t5 : TextLoaded e.link s5.mem := by
    rw [m5]; exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr t4
  -- 419: [SP + 0x18] := rbp
  have st6 := movStore_step s5 l5 .rbp .rsp 0x18#64 5
  have p6 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 425 i425 i425_l s5 rp5
    l5 t5 rfl rfl (by
      rw [show accessOf i425 s5 = _ from accessOf_store s5 5 .rsp .rbp 0x18#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp5]; exact h.stack_local 0x18 (by omega) j hj)
    (by rw [sp5]; exact ds)
  generalize hs6 : X86.step i425 s5 = s6 at p6 st6
  have l6 : s6.ms = none := by rw [st6]; exact l5
  have rp6 : s6.rip = pcOf dv e.link 430 := by rw [st6]; show s5.rip + _ = _; rw [rp5, pcOf_next]
  have g6 : ∀ g, s6.regs.get g = s5.regs.get g := by intro g; rw [st6]
  have G5 : ∀ g, g ≠ .r8 → s5.regs.get g = u.regs.get g := by
    intro g hg; rw [g5, g4, g3, g2, g1 g hg]
  have m6 : s6.mem = s5.mem.writeSize .q (nv (rE e - 168 + 0x18)) (nv (scope m a)) := by
    rw [st6]; show s5.mem.writeSize .q (s5.regs.get .rsp + 0x18#64) (s5.regs.get .rbp) = _
    rw [sp5, G5 _ (by decide), rbp, h.sp_add]
  have F6 := h.frame_store 0x18 (Or.inl (by omega)) _ m6
  have sp6 : s6.regs.get .rsp = SP e := by rw [g6]; exact sp5
  have t6 : TextLoaded e.link s6.mem := by
    rw [m6]; exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr t5
  -- 424 to 433: the arguments
  have st7 := movReg_step s6 l6 .rsi .r12 3
  have p7 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 430 i430 i430_l s6 rp6
    l6 t6 rfl rfl (by rw [show accessOf i430 s6 = _ from accessOf_movReg s6 3 .rsi .r12]; exact safeAcc_nil _ _)
    (by rw [sp6]; exact ds)
  generalize hs7 : X86.step i430 s6 = s7 at p7 st7
  have l7 : s7.ms = none := by rw [st7]; exact l6
  have rp7 : s7.rip = pcOf dv e.link 433 := by rw [st7]; show s6.rip + _ = _; rw [rp6, pcOf_next]
  have mm7 : s7.mem = s6.mem := by rw [st7]
  have g7 : ∀ g, g ≠ .rsi → s7.regs.get g = s6.regs.get g := by
    intro g hg; rw [st7]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have x7 : s7.regs.get .rsi = s6.regs.get .r12 := by rw [st7]; simp
  have sp7 : s7.regs.get .rsp = SP e := by rw [g7 _ (by decide)]; exact sp6
  have st8 := movReg_step s7 l7 .rdi .rbx 3
  have p8 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 433 i433 i433_l s7 rp7
    l7 (by rw [mm7]; exact t6) rfl rfl
    (by rw [show accessOf i433 s7 = _ from accessOf_movReg s7 3 .rdi .rbx]; exact safeAcc_nil _ _)
    (by rw [sp7]; exact ds)
  generalize hs8 : X86.step i433 s7 = s8 at p8 st8
  have l8 : s8.ms = none := by rw [st8]; exact l7
  have rp8 : s8.rip = pcOf dv e.link 436 := by rw [st8]; show s7.rip + _ = _; rw [rp7, pcOf_next]
  have mm8 : s8.mem = s6.mem := by rw [st8]; exact mm7
  have g8 : ∀ g, g ≠ .rdi → s8.regs.get g = s7.regs.get g := by
    intro g hg; rw [st8]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have x8 : s8.regs.get .rdi = s7.regs.get .rbx := by rw [st8]; simp
  have sp8 : s8.regs.get .rsp = SP e := by rw [g8 _ (by decide)]; exact sp7
  have st9 := movReg_step s8 l8 .rdx .rsp 3
  have p9 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 436 i436 i436_l s8 rp8
    l8 (by rw [mm8]; exact t6) rfl rfl
    (by rw [show accessOf i436 s8 = _ from accessOf_movReg s8 3 .rdx .rsp]; exact safeAcc_nil _ _)
    (by rw [sp8]; exact ds)
  generalize hs9 : X86.step i436 s8 = s9 at p9 st9
  have l9 : s9.ms = none := by rw [st9]; exact l8
  have rp9 : s9.rip = pcOf dv e.link 439 := by rw [st9]; show s8.rip + _ = _; rw [rp8, pcOf_next]
  have mm9 : s9.mem = s6.mem := by rw [st9]; exact mm8
  have g9 : ∀ g, g ≠ .rdx → s9.regs.get g = s8.regs.get g := by
    intro g hg; rw [st9]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have x9 : s9.regs.get .rdx = s8.regs.get .rsp := by rw [st9]; simp
  have sp9 : s9.regs.get .rsp = SP e := by rw [g9 _ (by decide)]; exact sp8
  have st10 := movReg_step s9 l9 .rcx .r13 3
  have p10 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 439 i439 i439_l s9 rp9
    l9 (by rw [mm9]; exact t6) rfl rfl
    (by rw [show accessOf i439 s9 = _ from accessOf_movReg s9 3 .rcx .r13]; exact safeAcc_nil _ _)
    (by rw [sp9]; exact ds)
  generalize hs10 : X86.step i439 s9 = v at p10 st10
  have rp10 : v.rip = pcOf dv e.link 442 := by rw [st10]; show s9.rip + _ = _; rw [rp9, pcOf_next]
  have mm10 : v.mem = s6.mem := by rw [st10]; exact mm9
  have g10 : ∀ g, g ≠ .rcx → v.regs.get g = s9.regs.get g := by
    intro g hg; rw [st10]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have x10 : v.regs.get .rcx = s9.regs.get .r13 := by rw [st10]; simp
  have P := (((((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8).append p9).append p10)
  -- the registers of `v`
  have G : ∀ g, g ≠ .r8 → g ≠ .rsi → g ≠ .rdi → g ≠ .rdx → g ≠ .rcx → v.regs.get g = u.regs.get g := by
    intro g h8 h1 h2 h3 h4
    rw [g10 g h4, g9 g h3, g8 g h2, g7 g h1, g6, G5 g h8]
  -- the memory of `v`
  have off : ∀ q, ¬stack e q → v.mem.read q = u.mem.read q := by
    intro q ns; rw [mm10, F6.1 q ns, F5.1 q ns, F4.1 q ns, F3.1 q ns, F2.1 q ns, m1]
  have hi : ∀ q : Address, rE e - 48 ≤ q.toNat → q.toNat < rE e + 8 → v.mem.read q = u.mem.read q := by
    intro q hq _; rw [mm10, F6.2.2.2 q hq, F5.2.2.2 q hq, F4.2.2.2 q hq, F3.2.2.2 q hq, F2.2.2.2 q hq, m1]
  have rd : ∀ c, c + 8 ≤ 176 → 0x20 ≤ c → c + 8 ≤ 0x48 →
      v.mem.readSize .q (nv (rE e - 168 + c)) = u.mem.readSize .q (nv (rE e - 168 + c)) := by
    intro c hc1 hc2 hc3
    rw [mm10, F6.2.1 c hc1 (by omega), F5.2.1 c hc1 (by omega), F4.2.1 c hc1 (by omega),
      F3.2.1 c hc1 (by omega), F2.2.1 c hc1 (by omega), m1]
  have df10 : v.flags.df = false := by rw [P.run.df]; exact df
  have core : Core e m a v :=
    h.core_keep hc (by rw [st10]; exact l9) df10 (by rw [G _ (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by rw [G _ (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by rw [G _ (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by rw [G _ (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by rw [mm10]; exact t6) (fun c hc => by rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact rd _ (by omega) (by omega) (by omega)) hi
  -- the slot words
  have w0 : v.mem.readSize .q (nv (rE e - 168 + 0x0)) = nv (next m a) := by
    rw [mm10, F6.2.1 0x0 (by omega) (by omega), F5.2.1 0x0 (by omega) (by omega), F4.2.1 0x0 (by omega) (by omega),
      F3.2.2.1]
  have w8 : v.mem.readSize .q (nv (rE e - 168 + 0x8)) = nv (next m a) := by
    rw [mm10, F6.2.1 0x8 (by omega) (by omega), F5.2.1 0x8 (by omega) (by omega), F4.2.2.1]
  have w16 : v.mem.readSize .q (nv (rE e - 168 + 0x10)) = nv 1 := by
    rw [mm10, F6.2.1 0x10 (by omega) (by omega), F5.2.2.1]
  have w24 : v.mem.readSize .q (nv (rE e - 168 + 0x18)) = nv (scope m a) := by
    rw [mm10, F6.2.2.1]
  have w48 : v.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv (next m a) := by
    rw [mm10, F6.2.1 0x48 (by omega) (by omega), F5.2.1 0x48 (by omega) (by omega), F4.2.1 0x48 (by omega) (by omega),
      F3.2.1 0x48 (by omega) (by omega), F2.2.2.1]
  have o1 : accessList (observe u [i398]) = [⟨false, nv a.cursor + 0x8#64, 8⟩] := by
    change accessOf i398 u ++ [] = _
    rw [show accessOf i398 u = _ from accessOf_load u 4 .r8 .r13 0x8#64, r13] <;> rfl
  have o2 : accessList (observe s1 [i402]) = [⟨true, SP e + 0x48#64, 8⟩] := by
    change accessOf i402 s1 ++ [] = _
    rw [show accessOf i402 s1 = _ from accessOf_store s1 5 .rsp .r8 0x48#64, sp1] <;> rfl
  have o3 : accessList (observe s2 [i407]) = [⟨true, SP e + 0x0#64, 8⟩] := by
    change accessOf i407 s2 ++ [] = _
    rw [show accessOf i407 s2 = _ from accessOf_store s2 4 .rsp .r8 0x0#64, sp2] <;> rfl
  have o4 : accessList (observe s3 [i411]) = [⟨true, SP e + 0x8#64, 8⟩] := by
    change accessOf i411 s3 ++ [] = _
    rw [show accessOf i411 s3 = _ from accessOf_store s3 5 .rsp .r8 0x8#64, sp3] <;> rfl
  have o5 : accessList (observe s4 [i416]) = [⟨true, SP e + 0x10#64, 8⟩] := by
    change accessOf i416 s4 ++ [] = _
    rw [show accessOf i416 s4 = _ from accessOf_stImm s4 9 .rsp 0x10#64 0x1#64, sp4] <;> rfl
  have o6 : accessList (observe s5 [i425]) = [⟨true, SP e + 0x18#64, 8⟩] := by
    change accessOf i425 s5 ++ [] = _
    rw [show accessOf i425 s5 = _ from accessOf_store s5 5 .rsp .rbp 0x18#64, sp5] <;> rfl
  have o7 : accessList (observe s6 [i430]) = [] := by
    change accessOf i430 s6 ++ [] = _
    rw [show accessOf i430 s6 = _ from accessOf_movReg s6 3 .rsi .r12] <;> rfl
  have o8 : accessList (observe s7 [i433]) = [] := by
    change accessOf i433 s7 ++ [] = _
    rw [show accessOf i433 s7 = _ from accessOf_movReg s7 3 .rdi .rbx] <;> rfl
  have o9 : accessList (observe s8 [i436]) = [] := by
    change accessOf i436 s8 ++ [] = _
    rw [show accessOf i436 s8 = _ from accessOf_movReg s8 3 .rdx .rsp] <;> rfl
  have o10 : accessList (observe s9 [i439]) = [] := by
    change accessOf i439 s9 ++ [] = _
    rw [show accessOf i439 s9 = _ from accessOf_movReg s9 3 .rcx .r13] <;> rfl
  have prefix2 := p1.append p2
  have obs2 := piece_access_append p1 p2 o1 o2
  have obs3 := piece_access_append prefix2 p3 obs2 o3
  have prefix3 := prefix2.append p3
  have obs4 := piece_access_append prefix3 p4 obs3 o4
  have prefix4 := prefix3.append p4
  have obs5 := piece_access_append prefix4 p5 obs4 o5
  have prefix5 := prefix4.append p5
  have obs6 := piece_access_append prefix5 p6 obs5 o6
  have prefix6 := prefix5.append p6
  have obs7 := piece_access_append prefix6 p7 obs6 o7
  have prefix7 := prefix6.append p7
  have obs8 := piece_access_append prefix7 p8 obs7 o8
  have prefix8 := prefix7.append p8
  have obs9 := piece_access_append prefix8 p9 obs8 o9
  have prefix9 := prefix8.append p9
  have obs10 := piece_access_append prefix9 p10 obs9 o10
  refine ⟨_, v, P, ⟨core, h.curAt_stack rs cur off, rp10, top, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, w48,
    G _ (by decide) (by decide) (by decide) (by decide) (by decide),
    G _ (by decide) (by decide) (by decide) (by decide) (by decide), rfl, obs10⟩
  · rw [g10 _ (by decide), g9 _ (by decide), x8, g7 _ (by decide), g6, G5 _ (by decide)]; exact rbx
  · rw [g10 _ (by decide), g9 _ (by decide), g8 _ (by decide), x7, g6, G5 _ (by decide), r12, node_self he]
  · rw [g10 _ (by decide), x9, g8 _ (by decide), g7 _ (by decide), g6, sp5]
  · rw [x10, g9 _ (by decide), g8 _ (by decide), g7 _ (by decide), g6, G5 _ (by decide)]; exact r13
  · have e0 : SP e = nv (rE e - 168 + 0x0) := by rw [Nat.add_zero]; rfl
    rw [e0]; exact w0
  · rw [show SP e + (8 : Val) = nv (rE e - 168 + 0x8) from h.sp_add 8]; exact w8
  · rw [show SP e + (0x10 : Val) = nv (rE e - 168 + 0x10) from h.sp_add 0x10]; exact w16
  · rw [show SP e + (0x18 : Val) = nv (rE e - 168 + 0x18) from h.sp_add 0x18]; exact w24
  · exact ⟨hn64, by show formNested < 2 ^ 64; decide, hs64⟩

theorem d_setup (rs : RegionOffStack e m a) {u : Cpu} (hc : Core e m a u) (pc : u.rip = pcOf dv e.link 398)
    (cur : CurAt e m a u (st0 m a)) (rbp : u.regs.get .rbp = nv (scope m a))
    (top : TopCall m a (nodeIndex m a) ⟨next m a, next m a, formNested⟩ (scope m a) (st0 m a)) :
    ∃ tr v, DPiece e m a u v tr 10 ∧
      CallAt e m a v 442 (nodeIndex m a) ⟨next m a, next m a, formNested⟩ (scope m a) (st0 m a) ∧
      v.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv (next m a) ∧
      v.regs.get .r14 = u.regs.get .r14 ∧ v.regs.get .r15 = u.regs.get .r15 := by
  obtain ⟨tr, v, P, call, local48, dest, base, _, _⟩ := h.d_setup_observed rs hc pc cur rbp top
  exact ⟨tr, v, P, call, local48, dest, base⟩

end Setup

end Ssz.X86_64.ssz_decode_value
