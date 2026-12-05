import SszProofs.X86_64.ssz_decode_value.PathG2

/-! Group (g): label 288 (offsets 1967 to 1999), proved: `path_g : PathG SB` for every `SB`.

1967 `cmp $1, 0x38(%rsp)` (slot.form = nested?), 1973 `jne 1997`; 1975 `cmp $0, 0x10(%rbx)`
(ctx.write), 1980 `je 1997`; 1982..1994 the size store `next − p` at `p`; 1997 label 289. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore finish_ok)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_sub)
open Crypto.ARM64.Imported (DataAccess)

theorem form_lt (m : Bytes) (a : Args) : (slotRef m a).form < 2 ^ 64 := by
  show slotForm m a.slot < 2 ^ 64; unfold slotForm; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

theorem nv_eq_lit {x k : Nat} (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) : nv x = nv k ↔ x = k := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hk] at this
  · intro h; rw [h]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- 1982 to 1997 in write mode: the size store. -/
theorem store_run {s : Cpu} {st : DState} (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (rsp : s.regs.get .rsp = SP e) (r13 : s.regs.get .r13 = nv a.cursor)
    (slotP : s.mem.readSize .q (SP e + 0x30) = nv (slotRef m a).p)
    (nx : u64At s.mem.read (a.cursor + 8) = st.next)
    (pc : s.rip = pcOf dv e.link 2009) (hp8 : (slotRef m a).p + 8 ≤ st.next) (hn : st.next < 2 ^ 64)
    (wr : ∀ j < 8, writableW m a (nv (slotRef m a).p + BitVec.ofNat 64 j)) :
    ∃ tr t, DPiece e m a s t tr 4 ∧ t.ms = none ∧ t.rip = pcOf dv e.link 2024 ∧
      t.regs.get .rsp = SP e ∧
      t.mem = s.mem.writeSize .q (nv (slotRef m a).p) (nv (st.next - (slotRef m a).p)) := by
  have ds := h.dsp
  have cf := h.cursor_fits
  generalize hP : (slotRef m a).p = p at slotP hp8 wr
  -- 1982: rax := [SP + 0x30]
  have st1 := movLoad_step s live .rax .rsp 0x30 5
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2009 i2009 i2009_l s pc
    live text rfl rfl (by
      rw [show accessOf i2009 s = _ from accessOf_load s 5 .rax .rsp 0x30]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [rsp]; exact h.stack_local 0x30 (by omega) j hj)
    (by rw [rsp]; exact ds)
  generalize hs1 : X86.step i2009 s = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact live
  have r1 : s1.rip = pcOf dv e.link 2014 := by rw [st1]; show s.rip + _ = _; rw [pc, pcOf_next]
  have m1 : s1.mem = s.mem := by rw [st1]
  have sp1 : s1.regs.get .rsp = SP e := by rw [st1]; simp [Regs.get_set_ne, rsp]
  have c1 : s1.regs.get .r13 = nv a.cursor := by rw [st1]; simp [Regs.get_set_ne, r13]
  have a1 : s1.regs.get .rax = nv p := by rw [st1]; simp only [Regs.get_set_same, rsp]; exact slotP
  -- 1987: rcx := [cursor + 8]
  have st2 := movLoad_step s1 l1 .rcx .r13 0x8 4
  have p2 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2014 i2014 i2014_l s1 r1
    l1 (by rw [m1]; exact text) rfl rfl (by
      rw [show accessOf i2014 s1 = _ from accessOf_load s1 4 .rcx .r13 0x8]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      show readableW m a _ ∨ writableW m a _
      left; left; rw [c1]; exact h.cursor_readable _ (h.cursor_byte 8 j (Or.inr rfl) hj))
    (by rw [sp1]; exact ds)
  generalize hs2 : X86.step i2014 s1 = s2 at p2 st2
  have l2 : s2.ms = none := by rw [st2]; exact l1
  have r2 : s2.rip = pcOf dv e.link 2018 := by rw [st2]; show s1.rip + _ = _; rw [r1, pcOf_next]
  have m2 : s2.mem = s.mem := by rw [st2]; exact m1
  have sp2 : s2.regs.get .rsp = SP e := by rw [st2]; simp [Regs.get_set_ne, sp1]
  have a2 : s2.regs.get .rax = nv p := by rw [st2]; simp [Regs.get_set_ne, a1]
  have x2 : s2.regs.get .rcx = nv st.next := by
    rw [st2]; simp only [Regs.get_set_same, c1, m1]
    rw [h.cur8, u64_read s.mem.read s.mem (fun _ => rfl), nx]
  -- 1991: rcx := rcx - rax
  have st3 := subRR_step s2 l2 .rcx .rax 3
  have p3 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2018 i2018 i2018_l s2 r2
    l2 (by rw [m2]; exact text) rfl rfl (by
      rw [show accessOf i2018 s2 = _ from accessOf_binRegReg s2 3 .sub .q .rcx .rax]; exact safeAcc_nil _ _)
    (by rw [sp2]; exact ds)
  generalize hs3 : X86.step i2018 s2 = s3 at p3 st3
  have l3 : s3.ms = none := by rw [st3]; exact l2
  have r3 : s3.rip = pcOf dv e.link 2021 := by rw [st3]; show s2.rip + _ = _; rw [r2, pcOf_next]
  have m3 : s3.mem = s.mem := by rw [st3]; exact m2
  have sp3 : s3.regs.get .rsp = SP e := by rw [st3]; simp [Regs.get_set_ne, sp2]
  have a3 : s3.regs.get .rax = nv p := by rw [st3]; simp [Regs.get_set_ne, a2]
  have x3 : s3.regs.get .rcx = nv (st.next - p) := by
    rw [st3]; simp only [Regs.get_set_same, x2, a2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), Nat.mod_eq_of_lt (by omega : st.next - p < 2 ^ 64)]
    omega
  -- 1994: [rax] := rcx
  have st4 := movStore_step s3 l3 .rcx .rax 0x0 3
  have p4 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2021 i2021 i2021_l s3 r3
    l3 (by rw [m3]; exact text) rfl rfl (by
      rw [show accessOf i2021 s3 = _ from accessOf_store s3 3 .rax .rcx 0x0]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      show writableW m a _
      have hA : ∀ y : Val, y.toNat = 0 → writableW m a (s3.regs.get .rax + y + BitVec.ofNat 64 j) := by
        intro y hy
        have e0 : s3.regs.get .rax + y = nv p := by rw [a3]; bv_omega
        rw [e0]; exact wr j hj
      exact hA _ rfl)
    (by rw [sp3]; exact ds)
  generalize hs4 : X86.step i2021 s3 = t at p4 st4
  refine ⟨_, t, ((p1.append p2).append p3).append p4, by rw [st4]; exact l3,
    by rw [st4]; show s3.rip + _ = _; rw [r3, pcOf_next], by rw [st4]; exact sp3, ?_⟩
  rw [st4]; simp only [a3, x3, m3]
  congr 1; bv_omega

end Setup

/-- **Group (g).** Label 288, for every step bound. -/
theorem path_g {SB : Bytes → Args → Nat} : PathG SB := by
  intro e m a h u n st hr hn hc pc hstep cur
  have ds := h.dsp
  have valid : e.link.Valid := h.adm.valid
  have he := h.entry
  obtain ⟨tr0, P0⟩ := hr
  obtain ⟨⟨live, text, df, rsp, r13, sv, _, _⟩, rbx, _, slotP, slotForm, _⟩ := hc
  have hf64 := form_lt m a
  -- 1967: cmp $1, 0x38(%rsp)
  have st1 := Ssz.X86_64.ssz_get_generalized_index.cmpMI_step u live .rsp 0x38 1 6
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 1994 i1994 i1994_l u pc
    live text rfl rfl (by
      rw [show accessOf i1994 u = _ from accessOf_cmpMI .rsp 0x38 1 6 u]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [rsp]; exact h.stack_local 0x38 (by omega) j hj)
    (by rw [rsp]; exact ds)
  generalize hs1 : X86.step i1994 u = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact live
  have r1 : s1.rip = pcOf dv e.link 2000 := by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next]
  have m1 : s1.mem = u.mem := by rw [st1]
  have sp1 : s1.regs.get .rsp = SP e := by rw [st1]; exact rsp
  have x1 : s1.regs.get .rbx = nv a.ctx := by rw [st1]; exact rbx
  have c1 : s1.regs.get .r13 = nv a.cursor := by rw [st1]; exact r13
  have f1 : Cc.ne.eval s1.flags = !decide (nv (slotRef m a).form = nv 1) := by
    rw [st1]; show Cc.ne.eval (Flags.sub .q (u.mem.readSize .q (u.regs.get .rsp + 0x38)) 1 u.flags) = _
    rw [ne_sub, rsp, slotForm]; rfl
  have t1 : TextLoaded e.link s1.mem := by rw [m1]; exact text
  have sv1 : Saved e s1.mem := by rw [m1]; exact sv
  by_cases hN : (slotRef m a).form = formNested
  · -- nested: fall to 1975
    have hold : Cc.ne.eval s1.flags = false := by
      rw [f1, (nv_eq_lit hf64 (by decide)).mpr hN]; rfl
    have pf := jcc_fall_piece (m := m) (a := a) 2000 .ne 0x16#64 2 i2000_l s1 r1 l1 t1 hold (by rw [sp1]; exact ds)
    generalize hs2 : ({s1 with rip := pcOf dv e.link (2000 + 2)} : Cpu) = s2 at pf
    have r2 : s2.rip = pcOf dv e.link 2002 := by rw [← hs2]
    have l2 : s2.ms = none := by rw [← hs2]; exact l1
    have m2 : s2.mem = u.mem := by rw [← hs2]; exact m1
    have sp2 : s2.regs.get .rsp = SP e := by rw [← hs2]; exact sp1
    have x2 : s2.regs.get .rbx = nv a.ctx := by rw [← hs2]; exact x1
    have c2 : s2.regs.get .r13 = nv a.cursor := by rw [← hs2]; exact c1
    -- 1975: cmp $0, 0x10(%rbx)
    obtain ⟨⟨_, _, hcf, _⟩, _⟩ := he
    have st3 := Ssz.X86_64.ssz_get_generalized_index.cmpMI_step s2 l2 .rbx 0x10 0 5
    have p3 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2002 i2002 i2002_l s2 r2
      l2 (by rw [m2]; exact text) rfl rfl (by
        rw [show accessOf i2002 s2 = _ from accessOf_cmpMI .rbx 0x10 0 5 s2]
        intro acc hacc j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        subst hacc
        right; right
        show readableW m a _ ∨ writableW m a _
        left; left; left; right; left
        simp only [x2]
        simp only at hj
        have hc64 : a.ctx + 64 ≤ 2 ^ 64 := hcf
        rw [show nv a.ctx + 0x10 + BitVec.ofNat 64 j = BitVec.ofNat 64 (a.ctx + 16 + j) by
          rw [BitVec.ofNat_add, BitVec.ofNat_add]; rfl]
        unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
      (by rw [sp2]; exact ds)
    generalize hs3 : X86.step i2002 s2 = s3 at p3 st3
    have l3 : s3.ms = none := by rw [st3]; exact l2
    have r3 : s3.rip = pcOf dv e.link 2007 := by rw [st3]; show s2.rip + _ = _; rw [r2, pcOf_next]
    have m3 : s3.mem = u.mem := by rw [st3]; exact m2
    have sp3 : s3.regs.get .rsp = SP e := by rw [st3]; exact sp2
    have c3 : s3.regs.get .r13 = nv a.cursor := by rw [st3]; exact c2
    have f3 : Cc.e.eval s3.flags = decide (nv (ctxWrite m a.ctx) = nv 0) := by
      rw [st3]; show Cc.e.eval (Flags.sub .q (s2.mem.readSize .q (s2.regs.get .rbx + 0x10)) 0 s2.flags) = _
      rw [e_sub, x2, m2, h.ctx_write_word cur]; rfl
    have t3 : TextLoaded e.link s3.mem := by rw [m3]; exact text
    have hpl : (slotRef m a).form ≠ formPlace := by rw [hN]; decide
    obtain ⟨_, _, hp8, hn64, hfin⟩ :=
      Ssz.Proofs.Reference.DecodeRequests.size_store_288 m a h.entry hpl st hstep
    have hwk : walk m a = .ok (st.store ((slotRef m a).p, u64Bytes (st.next - (slotRef m a).p))) := by
      rw [walk_step, hstep]; exact hfin hN
    have hc64 : ctxWrite m a.ctx < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
    rcases h.write_cases with w0 | w1
    · -- measure mode: to 1997
      have hold3 : Cc.e.eval s3.flags = true := by rw [f3, w0]; rfl
      have pj := jcc_taken_piece (m := m) (a := a) 2007 .e 0xf#64 2 i2007_l 2024 (by decide)
        (by rw [offset_eq]; rfl) s3 r3 l3 t3 hold3 (by rw [sp3]; exact ds) valid
      have P := (((P0.append p1).append pf).append p3).append pj
      obtain ⟨trT, t, pT, ex, ax, mt⟩ := h.tail1997 (v := {s3 with rip := pcOf dv e.link 2024}) l3 t3
        (by have := P.run.df; rw [h.adm.direction] at this; exact this) sp3 (by rw [m3]; exact sv) rfl
      have hw0 : writes m a = false := by
        cases hw : writes m a
        · rfl
        · rw [(writes_iff m a).mp hw] at w0; exact absurd w0 (by decide)
      refine ⟨_, t, _, P.append pT, ex, h.out_keep cur hwk rfl rfl
        (fun hw => by rw [hw0] at hw; exact absurd hw (by decide)) (by rw [mt]; exact m3) ax, by omega⟩
    · -- write mode: fall to 1982, the size store
      have hw1 : writes m a = true := (writes_iff m a).mpr w1
      have hold3 : Cc.e.eval s3.flags = false := by rw [f3, w1]; rfl
      have pf2 := jcc_fall_piece (m := m) (a := a) 2007 .e 0xf#64 2 i2007_l s3 r3 l3 t3 hold3
        (by rw [sp3]; exact ds)
      have wr : ∀ j < 8, writableW m a (nv (slotRef m a).p + BitVec.ofNat 64 j) := by
        intro j hj
        right
        refine ⟨hw1, _, hwk, _, List.mem_append_right _ List.mem_cons_self, ?_⟩
        rw [Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]
        unfold Within; rw [← BitVec.ofNat_add, toNat_ofNat_lt (by omega)]; omega
      obtain ⟨trS, s8, pS, l8, r8, sp8, m8⟩ := h.store_run (s := {s3 with rip := pcOf dv e.link (2007 + 2)})
        (st := st) l3 t3 sp3 c3 (by show s3.mem.readSize .q (SP e + 0x30) = _; rw [m3]; exact slotP)
        (by show u64At s3.mem.read (a.cursor + 8) = st.next; rw [m3]; exact cur.next_eq hn64) rfl hp8 hn64 wr
      have P := ((((P0.append p1).append pf).append p3).append pf2).append pS
      have pS_df := P.run.df
      rw [h.adm.direction] at pS_df
      have ns8 : ∀ q, stack e q → s8.mem.read q = u.mem.read q := by
        intro q hq
        rw [m8, show ({s3 with rip := pcOf dv e.link (2007 + 2)} : Cpu).mem = u.mem from m3]
        apply store_nat_outside u.mem _ (by omega) _ q
        by_contra c
        have hwq : writableW m a q := by
          have := wr (q.toNat - (slotRef m a).p) (by omega)
          rwa [← BitVec.ofNat_add, show (slotRef m a).p + (q.toNat - (slotRef m a).p) = q.toNat by omega,
            show BitVec.ofNat 64 q.toNat = q by simp] at this
        exact h.writable_not_stack hwq hq
      have t8 : TextLoaded e.link s8.mem := by
        rw [m8]
        refine (textLoaded_store (textApart_nat _ _ (by omega) (fun q lo hi c => ?_))).mpr ?_
        · have := wr (q.toNat - (slotRef m a).p) (by omega)
          rw [← BitVec.ofNat_add, show (slotRef m a).p + (q.toNat - (slotRef m a).p) = q.toNat by omega,
            show BitVec.ofNat 64 q.toNat = q by simp] at this
          exact h.adm.dataApart q this c
        · exact t3
      have sv8 : Saved e s8.mem := by
        intro q lo hi
        rw [ns8 q (h.stack_frame q (by omega) hi)]
        exact sv q lo hi
      obtain ⟨trT, t, pT, ex, ax, mt⟩ := h.tail1997 (v := s8) l8 t8 pS_df sp8 sv8 r8
      exact ⟨_, t, _, P.append pT, ex, h.out_288 cur hw1 hpl hp8 hn64 hwk (by rw [mt, m8]; show s3.mem.writeSize _ _ _ = _; rw [m3]) ax,
        by omega⟩
  · -- not nested: to 1997
    have hold : Cc.ne.eval s1.flags = true := by
      rw [f1]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun c => hN ((nv_eq_lit hf64 (by decide)).mp c)
    have pj := jcc_taken_piece (m := m) (a := a) 2000 .ne 0x16#64 2 i2000_l 2024 (by decide)
      (by rw [offset_eq]; rfl) s1 r1 l1 t1 hold (by rw [sp1]; exact ds) valid
    have P := (P0.append p1).append pj
    obtain ⟨trT, t, pT, ex, ax, mt⟩ := h.tail1997 (v := {s1 with rip := pcOf dv e.link 2024}) l1 t1
      (by have := P.run.df; rw [h.adm.direction] at this; exact this) sp1 sv1 rfl
    have hwk : walk m a = .ok st := by rw [walk_step, hstep, finish_ok, if_neg hN]
    exact ⟨_, t, _, P.append pT, ex, h.out_keep cur hwk rfl rfl (fun _ => rfl) (by rw [mt]; exact m1) ax,
      by omega⟩

end Ssz.X86_64.ssz_decode_value
