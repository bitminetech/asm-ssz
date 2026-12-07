import SszProofs.X86_64.ssz_decode_value.PathC2
import SszProofs.Reference.DecodeRequests2

/-! Group (c) on x86-64, label 21 (offsets 285 to 345): one entry up to its `call`.

285 `cmpq $0, 0x50(%rsp)`, 291 `je 1967` (not taken: entries left), 297 to 343: the child
slot `(p + k·mem_size, b, place, ssz_size)` of entry `k` at `SP` and the four arguments.
`Setup.c_setup`: `CallAt` at 346 for the `vec` child. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Crypto.ARM64.Imported (DataAccess)

/-- The child slot of entry `k`. -/
abbrev tV (m : Bytes) (a : Args) (k : Nat) : SlotRef := ⟨(slotRef m a).p + k * (el m a).memSize, (slotRef m a).b, formPlace⟩

theorem top_vec {m : Bytes} {a : Args} (F : CFacts m a) (hsc : scope m a = (nd m a).sszSize) {k : Nat}
    (hk : k < (nd m a).length) {st : DState}
    (hpre : decFixedEntries (kid m a) (nd m a).element k (slotRef m a).p (el m a).memSize (slotRef m a).b
      (el m a).sszSize (st0 m a) = .ok st) :
    TopCall m a (nd m a).element (tV m a k) (el m a).sszSize st :=
  Ssz.Proofs.Reference.CallSite.DecodeRel.DecCall.vec F.hpl F.hs F.hk9 F.hk7 hsc k hk st hpre

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
/-- 285 to 345: entry `k` up to its `call`. -/
theorem c_setup_observed (rs : RegionOffStack e m a) (F : CFacts m a) (hsc : scope m a = (nd m a).sszSize) {u : Cpu}
    {k : Nat} {st : DState} (L : LoopC e m a u k st) (hk : k < (nd m a).length) :
    ∃ tr v, DPiece e m a u v tr 13 ∧ CallAt e m a v 352 (nd m a).element (tV m a k) (el m a).sszSize st ∧
      (∀ c, c = 0x48 ∨ c = 0x50 ∨ c = 0x58 →
        v.mem.readSize .q (nv (rE e - 168 + c)) = u.mem.readSize .q (nv (rE e - 168 + c))) ∧
      v.regs.get .r15 = u.regs.get .r15 ∧
      tr.map Prod.snd = [i291, i297, i303, i308, i312, i317, i321, i326, i335, i340, i343, i346, i349] ∧
      accessList (observe u (tr.map Prod.snd)) =
        [⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x48, 8⟩,
          ⟨false, nv ((D m a).nodeAddr (nd m a).element) + 24, 8⟩, ⟨false, SP e + 0x58, 8⟩,
          ⟨true, SP e + 0, 8⟩, ⟨true, SP e + 8, 8⟩, ⟨true, SP e + 16, 8⟩, ⟨true, SP e + 24, 8⟩] := by
  have ds := h.dsp
  have he := h.entry
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have hc := L.core
  obtain ⟨⟨live, text, df, rsp, r13, _, _, _⟩, rbx, r12, _, _, _⟩ := L.core
  have top := top_vec F hsc hk L.pre
  obtain ⟨⟨tb64, tf64, ts64⟩, _, _⟩ := Ssz.Proofs.Reference.DecodeRequests2.top_fit m a he top
  have hlen64 : (nd m a).length < 2 ^ 64 := by have := F.lenlt; omega
  -- 285: cmp $0, 0x50(%rsp)
  have st1 := Ssz.X86_64.ssz_get_generalized_index.cmpMI_step u live .rsp 0x50#64 0x0#64 6
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 291 i291 i291_l u L.rip
    live text rfl rfl (by
      rw [show accessOf i291 u = _ from Ssz.X86_64.ssz_decode_value.accessOf_cmpMI .rsp 0x50#64 0x0#64 6 u]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [rsp]; exact h.stack_local 0x50 (by omega) j hj)
    (by rw [rsp]; exact ds)
  generalize hs1 : X86.step i291 u = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact live
  have rp1 : s1.rip = pcOf dv e.link 297 := by rw [st1]; show u.rip + _ = _; rw [L.rip, pcOf_next]
  have hold : Cc.e.eval s1.flags = false := by
    rw [st1]
    show Cc.e.eval (Flags.sub .q (u.mem.readSize .q (u.regs.get .rsp + 0x50#64)) 0x0#64 u.flags) = _
    rw [e_sub, rsp, h.sp_add, L.l50]
    simp only [decide_eq_false_iff_not]
    intro c
    have := (nv_eq_lit (show (nd m a).length - k < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)).mp c
    omega
  have pf := jcc_fall_piece (m := m) (a := a) 297 .e 0x69b#64 6 i297_l s1 rp1 l1 (by rw [st1]; exact text) hold
    (by rw [st1]; show (_ + 8 - u.regs.get .rsp).toNat ≤ _; rw [rsp]; exact ds)
  generalize hs2 : ({s1 with rip := pcOf dv e.link (297 + 6)} : Cpu) = s2 at pf
  have l2 : s2.ms = none := by rw [← hs2]; exact l1
  have rp2 : s2.rip = pcOf dv e.link 303 := by rw [← hs2]
  have m2 : s2.mem = u.mem := by rw [← hs2, st1]
  have g2 : ∀ g, s2.regs.get g = u.regs.get g := by intro g; rw [← hs2, st1]
  have sp2 : s2.regs.get .rsp = SP e := by rw [g2]; exact rsp
  -- 297: rsi := [SP + 0x48]
  have st3 := movLoad_step s2 l2 .rsi .rsp 0x48#64 5
  have p3 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 303 i303 i303_l s2 rp2
    l2 (by rw [m2]; exact text) rfl rfl (by
      rw [show accessOf i303 s2 = _ from accessOf_load s2 5 .rsi .rsp 0x48#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp2]; exact h.stack_local 0x48 (by omega) j hj)
    (by rw [sp2]; exact ds)
  generalize hs3 : X86.step i303 s2 = s3 at p3 st3
  have l3 : s3.ms = none := by rw [st3]; exact l2
  have rp3 : s3.rip = pcOf dv e.link 308 := by rw [st3]; show s2.rip + _ = _; rw [rp2, pcOf_next]
  have m3 : s3.mem = u.mem := by rw [st3]; exact m2
  have g3 : ∀ g, g ≠ .rsi → s3.regs.get g = u.regs.get g := by
    intro g hg; rw [st3]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]; exact g2 g
  have x3 : s3.regs.get .rsi = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [st3]; simp only [Regs.get_set_same]; rw [sp2, h.sp_add, m2]; exact L.l48
  have sp3 : s3.regs.get .rsp = SP e := by rw [g3 .rsp (by decide)]; exact rsp
  -- 302: r9 := element.ssz_size
  have st4 := movLoad_step s3 l3 .r9 .rsi 0x18#64 4
  have p4 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 308 i308 i308_l s3 rp3
    l3 (by rw [m3]; exact text) rfl rfl (by
      rw [show accessOf i308 s3 = _ from accessOf_load s3 4 .r9 .rsi 0x18#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      apply allowed_rd; left
      rw [x3, ← BitVec.ofNat_add]
      exact h.node_safe F.hel 24 (by omega) j hj)
    (by rw [sp3]; exact ds)
  generalize hs4 : X86.step i308 s3 = s4 at p4 st4
  have l4 : s4.ms = none := by rw [st4]; exact l3
  have rp4 : s4.rip = pcOf dv e.link 312 := by rw [st4]; show s3.rip + _ = _; rw [rp3, pcOf_next]
  have m4 : s4.mem = u.mem := by rw [st4]; exact m3
  have g4 : ∀ g, g ≠ .r9 → s4.regs.get g = s3.regs.get g := by
    intro g hg; rw [st4]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have x4 : s4.regs.get .r9 = nv (el m a).sszSize := by
    rw [st4]; simp only [Regs.get_set_same]; rw [x3, ← BitVec.ofNat_add, m3]
    exact h.node_word L.cur F.hel 24 (by omega)
  have sp4 : s4.regs.get .rsp = SP e := by rw [g4 .rsp (by decide)]; exact sp3
  -- 306: r8 := [SP + 0x58]
  have st5 := movLoad_step s4 l4 .r8 .rsp 0x58#64 5
  have p5 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 312 i312 i312_l s4 rp4
    l4 (by rw [m4]; exact text) rfl rfl (by
      rw [show accessOf i312 s4 = _ from accessOf_load s4 5 .r8 .rsp 0x58#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp4]; exact h.stack_local 0x58 (by omega) j hj)
    (by rw [sp4]; exact ds)
  generalize hs5 : X86.step i312 s4 = s5 at p5 st5
  have l5 : s5.ms = none := by rw [st5]; exact l4
  have rp5 : s5.rip = pcOf dv e.link 317 := by rw [st5]; show s4.rip + _ = _; rw [rp4, pcOf_next]
  have m5 : s5.mem = u.mem := by rw [st5]; exact m4
  have g5 : ∀ g, g ≠ .r8 → s5.regs.get g = s4.regs.get g := by
    intro g hg; rw [st5]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have x5 : s5.regs.get .r8 = nv (tV m a k).p := by
    rw [st5]; simp only [Regs.get_set_same]; rw [sp4, h.sp_add, m4]; exact L.l58
  have sp5 : s5.regs.get .rsp = SP e := by rw [g5 .rsp (by decide)]; exact sp4
  have G5 : ∀ g, g ≠ .rsi → g ≠ .r9 → g ≠ .r8 → s5.regs.get g = u.regs.get g := by
    intro g h1 h2 h3; rw [g5 g h3, g4 g h2, g3 g h1]
  -- 311: [SP] := r8
  have st6 := movStore_step s5 l5 .r8 .rsp 0x0#64 4
  have p6 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 317 i317 i317_l s5 rp5
    l5 (by rw [m5]; exact text) rfl rfl (by
      rw [show accessOf i317 s5 = _ from accessOf_store s5 4 .rsp .r8 0x0#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp5]; exact h.stack_local 0x0 (by omega) j hj)
    (by rw [sp5]; exact ds)
  generalize hs6 : X86.step i317 s5 = s6 at p6 st6
  have l6 : s6.ms = none := by rw [st6]; exact l5
  have rp6 : s6.rip = pcOf dv e.link 321 := by rw [st6]; show s5.rip + _ = _; rw [rp5, pcOf_next]
  have g6 : ∀ g, s6.regs.get g = s5.regs.get g := by intro g; rw [st6]
  have m6 : s6.mem = u.mem.writeSize .q (nv (rE e - 168 + 0x0)) (nv (tV m a k).p) := by
    rw [st6]; show s5.mem.writeSize .q (s5.regs.get .rsp + 0x0#64) (s5.regs.get .r8) = _
    rw [sp5, x5, m5, h.sp_add]
  have F6 := h.frame_store 0x0 (Or.inl (by omega)) _ m6
  have t6 : TextLoaded e.link s6.mem := by
    rw [m6]; exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr text
  have sp6 : s6.regs.get .rsp = SP e := by rw [g6]; exact sp5
  -- 315: [SP + 8] := r15
  have st7 := movStore_step s6 l6 .r15 .rsp 0x8#64 5
  have p7 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 321 i321 i321_l s6 rp6
    l6 t6 rfl rfl (by
      rw [show accessOf i321 s6 = _ from accessOf_store s6 5 .rsp .r15 0x8#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp6]; exact h.stack_local 0x8 (by omega) j hj)
    (by rw [sp6]; exact ds)
  generalize hs7 : X86.step i321 s6 = s7 at p7 st7
  have l7 : s7.ms = none := by rw [st7]; exact l6
  have rp7 : s7.rip = pcOf dv e.link 326 := by rw [st7]; show s6.rip + _ = _; rw [rp6, pcOf_next]
  have g7 : ∀ g, s7.regs.get g = s6.regs.get g := by intro g; rw [st7]
  have m7 : s7.mem = s6.mem.writeSize .q (nv (rE e - 168 + 0x8)) (nv (tV m a k).b) := by
    rw [st7]; show s6.mem.writeSize .q (s6.regs.get .rsp + 0x8#64) (s6.regs.get .r15) = _
    rw [sp6, g6, G5 .r15 (by decide) (by decide) (by decide), L.r15, h.sp_add]
  have F7 := h.frame_store 0x8 (Or.inl (by omega)) _ m7
  have t7 : TextLoaded e.link s7.mem := by
    rw [m7]; exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr t6
  have sp7 : s7.regs.get .rsp = SP e := by rw [g7]; exact sp6
  -- 320: [SP + 0x10] := 0 (place)
  have st8 := stImm_step s7 l7 .rsp 0x10#64 0x0#64 9
  have p8 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 326 i326 i326_l s7 rp7
    l7 t7 rfl rfl (by
      rw [show accessOf i326 s7 = _ from accessOf_stImm s7 9 .rsp 0x10#64 0x0#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp7]; exact h.stack_local 0x10 (by omega) j hj)
    (by rw [sp7]; exact ds)
  generalize hs8 : X86.step i326 s7 = s8 at p8 st8
  have l8 : s8.ms = none := by rw [st8]; exact l7
  have rp8 : s8.rip = pcOf dv e.link 335 := by rw [st8]; show s7.rip + _ = _; rw [rp7, pcOf_next]
  have g8 : ∀ g, s8.regs.get g = s7.regs.get g := by intro g; rw [st8]
  have m8 : s8.mem = s7.mem.writeSize .q (nv (rE e - 168 + 0x10)) (nv (tV m a k).form) := by
    rw [st8]; show s7.mem.writeSize .q (s7.regs.get .rsp + 0x10#64) 0x0#64 = _
    rw [sp7, h.sp_add]; rfl
  have F8 := h.frame_store 0x10 (Or.inl (by omega)) _ m8
  have t8 : TextLoaded e.link s8.mem := by
    rw [m8]; exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr t7
  have sp8 : s8.regs.get .rsp = SP e := by rw [g8]; exact sp7
  -- 329: [SP + 0x18] := r9
  have st9 := movStore_step s8 l8 .r9 .rsp 0x18#64 5
  have p9 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 335 i335 i335_l s8 rp8
    l8 t8 rfl rfl (by
      rw [show accessOf i335 s8 = _ from accessOf_store s8 5 .rsp .r9 0x18#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp8]; exact h.stack_local 0x18 (by omega) j hj)
    (by rw [sp8]; exact ds)
  generalize hs9 : X86.step i335 s8 = s9 at p9 st9
  have l9 : s9.ms = none := by rw [st9]; exact l8
  have rp9 : s9.rip = pcOf dv e.link 340 := by rw [st9]; show s8.rip + _ = _; rw [rp8, pcOf_next]
  have g9 : ∀ g, s9.regs.get g = s5.regs.get g := by intro g; rw [st9]; show s8.regs.get g = _; rw [g8, g7, g6]
  have m9 : s9.mem = s8.mem.writeSize .q (nv (rE e - 168 + 0x18)) (nv (el m a).sszSize) := by
    rw [st9]; show s8.mem.writeSize .q (s8.regs.get .rsp + 0x18#64) (s8.regs.get .r9) = _
    rw [sp8, g8, g7, g6, g5 .r9 (by decide), x4, h.sp_add]
  have F9 := h.frame_store 0x18 (Or.inl (by omega)) _ m9
  have t9 : TextLoaded e.link s9.mem := by
    rw [m9]; exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr t8
  have sp9 : s9.regs.get .rsp = SP e := by rw [g9]; exact sp5
  -- 334 to 343: the arguments
  have st10 := movReg_step s9 l9 .rsi .rsi 3
  have p10 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 340 i340 i340_l s9 rp9
    l9 t9 rfl rfl (by rw [show accessOf i340 s9 = _ from accessOf_movReg s9 3 .rsi .rsi]; exact safeAcc_nil _ _)
    (by rw [sp9]; exact ds)
  generalize hs10 : X86.step i340 s9 = s10 at p10 st10
  have l10 : s10.ms = none := by rw [st10]; exact l9
  have rp10 : s10.rip = pcOf dv e.link 343 := by rw [st10]; show s9.rip + _ = _; rw [rp9, pcOf_next]
  have mm10 : s10.mem = s9.mem := by rw [st10]
  have g10 : ∀ g, s10.regs.get g = s9.regs.get g := by
    intro g; rw [st10]
    by_cases hg : g = .rsi
    · subst hg; simp
    · simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have sp10 : s10.regs.get .rsp = SP e := by rw [g10]; exact sp9
  have st11 := movReg_step s10 l10 .rdi .rbx 3
  have p11 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 343 i343 i343_l s10 rp10
    l10 (by rw [mm10]; exact t9) rfl rfl
    (by rw [show accessOf i343 s10 = _ from accessOf_movReg s10 3 .rdi .rbx]; exact safeAcc_nil _ _)
    (by rw [sp10]; exact ds)
  generalize hs11 : X86.step i343 s10 = s11 at p11 st11
  have l11 : s11.ms = none := by rw [st11]; exact l10
  have rp11 : s11.rip = pcOf dv e.link 346 := by rw [st11]; show s10.rip + _ = _; rw [rp10, pcOf_next]
  have mm11 : s11.mem = s9.mem := by rw [st11]; exact mm10
  have g11 : ∀ g, g ≠ .rdi → s11.regs.get g = s10.regs.get g := by
    intro g hg; rw [st11]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have x11 : s11.regs.get .rdi = s10.regs.get .rbx := by rw [st11]; simp
  have sp11 : s11.regs.get .rsp = SP e := by rw [g11 .rsp (by decide)]; exact sp10
  have st12 := movReg_step s11 l11 .rdx .rsp 3
  have p12 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 346 i346 i346_l s11 rp11
    l11 (by rw [mm11]; exact t9) rfl rfl
    (by rw [show accessOf i346 s11 = _ from accessOf_movReg s11 3 .rdx .rsp]; exact safeAcc_nil _ _)
    (by rw [sp11]; exact ds)
  generalize hs12 : X86.step i346 s11 = s12 at p12 st12
  have l12 : s12.ms = none := by rw [st12]; exact l11
  have rp12 : s12.rip = pcOf dv e.link 349 := by rw [st12]; show s11.rip + _ = _; rw [rp11, pcOf_next]
  have mm12 : s12.mem = s9.mem := by rw [st12]; exact mm11
  have g12 : ∀ g, g ≠ .rdx → s12.regs.get g = s11.regs.get g := by
    intro g hg; rw [st12]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have x12 : s12.regs.get .rdx = s11.regs.get .rsp := by rw [st12]; simp
  have sp12 : s12.regs.get .rsp = SP e := by rw [g12 .rsp (by decide)]; exact sp11
  have st13 := movReg_step s12 l12 .rcx .r13 3
  have p13 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 349 i349 i349_l s12 rp12
    l12 (by rw [mm12]; exact t9) rfl rfl
    (by rw [show accessOf i349 s12 = _ from accessOf_movReg s12 3 .rcx .r13]; exact safeAcc_nil _ _)
    (by rw [sp12]; exact ds)
  generalize hs13 : X86.step i349 s12 = v at p13 st13
  have rp13 : v.rip = pcOf dv e.link 352 := by rw [st13]; show s12.rip + _ = _; rw [rp12, pcOf_next]
  have mm13 : v.mem = s9.mem := by rw [st13]; exact mm12
  have g13 : ∀ g, g ≠ .rcx → v.regs.get g = s12.regs.get g := by
    intro g hg; rw [st13]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have x13 : v.regs.get .rcx = s12.regs.get .r13 := by rw [st13]; simp
  have P := (((((((((((((p1.append pf).append p3).append p4).append p5).append p6).append p7).append p8).append p9).append
    p10).append p11).append p12).append p13))
  -- registers of `v` from `s9`
  have G : ∀ g, g ≠ .rdi → g ≠ .rdx → g ≠ .rcx → v.regs.get g = s5.regs.get g := by
    intro g h1 h2 h3; rw [g13 g h3, g12 g h2, g11 g h1, g10, g9]
  have GU : ∀ g, g ≠ .rdi → g ≠ .rdx → g ≠ .rcx → g ≠ .rsi → g ≠ .r9 → g ≠ .r8 → v.regs.get g = u.regs.get g := by
    intro g h1 h2 h3 h4 h5 h6; rw [G g h1 h2 h3, G5 g h4 h5 h6]
  -- memory of `v`
  have off : ∀ q, ¬stack e q → v.mem.read q = u.mem.read q := by
    intro q ns; rw [mm13, F9.1 q ns, F8.1 q ns, F7.1 q ns, F6.1 q ns]
  have rd : ∀ c, c + 8 ≤ 176 → 0x20 ≤ c →
      v.mem.readSize .q (nv (rE e - 168 + c)) = u.mem.readSize .q (nv (rE e - 168 + c)) := by
    intro c hc1 hc2
    rw [mm13, F9.2.1 c hc1 (by omega), F8.2.1 c hc1 (by omega), F7.2.1 c hc1 (by omega), F6.2.1 c hc1 (by omega)]
  have hi : ∀ q : Address, rE e - 48 ≤ q.toNat → q.toNat < rE e + 8 → v.mem.read q = u.mem.read q := by
    intro q hq _; rw [mm13, F9.2.2.2 q hq, F8.2.2.2 q hq, F7.2.2.2 q hq, F6.2.2.2 q hq]
  have core : Core e m a v :=
    h.core_keep hc (by rw [st13]; exact l12) (by rw [P.run.df]; exact df)
      (by rw [GU _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by rw [GU _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by rw [GU _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by rw [GU _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by rw [mm13]; exact t9) (fun c hc' => by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> exact rd _ (by omega) (by omega)) hi
  -- the slot words
  have w0 : v.mem.readSize .q (nv (rE e - 168 + 0x0)) = nv (tV m a k).p := by
    rw [mm13, F9.2.1 0x0 (by omega) (by omega), F8.2.1 0x0 (by omega) (by omega), F7.2.1 0x0 (by omega) (by omega),
      F6.2.2.1]
  have w8 : v.mem.readSize .q (nv (rE e - 168 + 0x8)) = nv (tV m a k).b := by
    rw [mm13, F9.2.1 0x8 (by omega) (by omega), F8.2.1 0x8 (by omega) (by omega), F7.2.2.1]
  have w16 : v.mem.readSize .q (nv (rE e - 168 + 0x10)) = nv (tV m a k).form := by
    rw [mm13, F9.2.1 0x10 (by omega) (by omega), F8.2.2.1]
  have w24 : v.mem.readSize .q (nv (rE e - 168 + 0x18)) = nv (el m a).sszSize := by
    rw [mm13, F9.2.2.1]
  have o1 : accessList (observe u [i291]) = [⟨false, SP e + 0x50, 8⟩] := by
    change accessOf i291 u = _
    rw [show accessOf i291 u = _ from accessOf_cmpMI .rsp 0x50 0 6 u, rsp]
  have o2 : accessList (observe s1 [i297]) = [] := by
    simp [observe, accessList, accessOf_jcc]
  have o3 : accessList (observe s2 [i303]) = [⟨false, SP e + 0x48, 8⟩] := by
    simp [observe, accessList, accessOf_load, sp2]
  have o4 : accessList (observe s3 [i308]) = [⟨false, nv ((D m a).nodeAddr (nd m a).element) + 24, 8⟩] := by
    simp [observe, accessList, accessOf_load, x3]
  have o5 : accessList (observe s4 [i312]) = [⟨false, SP e + 0x58, 8⟩] := by
    simp [observe, accessList, accessOf_load, sp4]
  have o6 : accessList (observe s5 [i317]) = [⟨true, SP e + 0, 8⟩] := by
    simp [observe, accessList, accessOf_store, sp5]
  have o7 : accessList (observe s6 [i321]) = [⟨true, SP e + 8, 8⟩] := by
    simp [observe, accessList, accessOf_store, sp6]
  have o8 : accessList (observe s7 [i326]) = [⟨true, SP e + 16, 8⟩] := by
    change accessOf i326 s7 = _
    rw [show accessOf i326 s7 = _ from accessOf_stImm s7 9 .rsp 0x10 0, sp7]
  have o9 : accessList (observe s8 [i335]) = [⟨true, SP e + 24, 8⟩] := by
    simp [observe, accessList, accessOf_store, sp8]
  have o10 : accessList (observe s9 [i340]) = [] := by
    simp [observe, accessList, accessOf_movReg]
  have o11 : accessList (observe s10 [i343]) = [] := by
    simp [observe, accessList, accessOf_movReg]
  have o12 : accessList (observe s11 [i346]) = [] := by
    simp [observe, accessList, accessOf_movReg]
  have o13 : accessList (observe s12 [i349]) = [] := by
    simp [observe, accessList, accessOf_movReg]
  have obs2 := piece_access_append p1 pf o1 o2
  have prefix2 := p1.append pf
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
  have prefix10 := prefix9.append p10
  have obs11 := piece_access_append prefix10 p11 obs10 o11
  have prefix11 := prefix10.append p11
  have obs12 := piece_access_append prefix11 p12 obs11 o12
  have prefix12 := prefix11.append p12
  have obs13 := piece_access_append prefix12 p13 obs12 o13
  refine ⟨_, v, P, ⟨core, h.curAt_stack rs L.cur off, rp13, top, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨tb64, tf64, ts64⟩⟩, fun c hc' => rd c (by rcases hc' with rfl | rfl | rfl <;> omega)
      (by rcases hc' with rfl | rfl | rfl <;> omega),
    GU _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), rfl, obs13⟩
  · rw [g13 .rdi (by decide), g12 .rdi (by decide), x11, g10, g9, G5 .rbx (by decide) (by decide) (by decide)]; exact rbx
  · rw [g13 .rsi (by decide), g12 .rsi (by decide), g11 .rsi (by decide), g10, g9, g5 .rsi (by decide),
      g4 .rsi (by decide), x3]
  · rw [g13 .rdx (by decide), x12]; exact sp11
  · rw [x13, g12 .r13 (by decide), g11 .r13 (by decide), g10, g9, G5 .r13 (by decide) (by decide) (by decide)]
    exact r13
  · have e0 : SP e = nv (rE e - 168 + 0x0) := by rw [Nat.add_zero]; rfl
    rw [e0]; exact w0
  · rw [show SP e + (8 : Val) = nv (rE e - 168 + 0x8) from h.sp_add 8]; exact w8
  · rw [show SP e + (0x10 : Val) = nv (rE e - 168 + 0x10) from h.sp_add 0x10]; exact w16
  · rw [show SP e + (0x18 : Val) = nv (rE e - 168 + 0x18) from h.sp_add 0x18]; exact w24

theorem c_setup (rs : RegionOffStack e m a) (F : CFacts m a) (hsc : scope m a = (nd m a).sszSize) {u : Cpu}
    {k : Nat} {st : DState} (L : LoopC e m a u k st) (hk : k < (nd m a).length) :
    ∃ tr v, DPiece e m a u v tr 13 ∧ CallAt e m a v 352 (nd m a).element (tV m a k) (el m a).sszSize st ∧
      (∀ c, c = 0x48 ∨ c = 0x50 ∨ c = 0x58 →
        v.mem.readSize .q (nv (rE e - 168 + c)) = u.mem.readSize .q (nv (rE e - 168 + c))) ∧
      v.regs.get .r15 = u.regs.get .r15 := by
  obtain ⟨tr, v, p, C, frame, r15, _, _⟩ := h.c_setup_observed rs F hsc L hk
  exact ⟨tr, v, p, C, frame, r15⟩

end Setup

end Ssz.X86_64.ssz_decode_value
