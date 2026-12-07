import SszProofs.X86_64.ssz_decode_value.PathEN1

/-! Group (e) on x86-64, the nested loop at label 68 (offsets 1888 to 1992), the pieces.

- `Setup.n_head`: 1888 to 1926 for an entry `k < count`: RAX = the start offset of the entry, R9 =
  the stop offset (`nestedStop`: the next offset, or the scope for the last entry).
- `Setup.n_exit`: 1888, 1893, 1898 with no entry left: the continuation `J1967`.
- `Setup.n_setup`: 1926 to the `call` at 1973: the child slot `⟨next, next, NESTED⟩` and the scope
  `stop - start`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_sub a_sub ae_sub ne_logic e_logic imulRI_step testRR_step
  addRR_step cmpMI_step stImm_step zeroD_step movImmD_step imul_eq)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall varTable nestedStep nestedStart nestedStop)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)

set_option maxRecDepth 100000

theorem en_stop_lt (m : Bytes) (a : Args) (t count k : Nat) : nestedStop m t (scope m a) count k < 2 ^ 64 := by
  unfold nestedStop
  split
  · exact Nat.lt_trans (en_u32_lt m _) (by decide)
  · exact sc_lt m a

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
theorem n_head {u : Cpu} {n r b : Nat} {stp stk : DState} {count k : Nat} (F : NestF m a r b stp count)
    (I : NestI e m a u n r b stp count k stk) (hk : k < count) :
    ∃ s k', k' ≤ 10 ∧ Gd e m a s (n + k') 1926 stk ∧ s.regs.get .rax = nv (u32At m (pos m a + 4 * k)) ∧
      s.regs.get .r9 = nv (nestedStop m (pos m a) (scope m a) count k) ∧ s.regs.get .rsi = nv (pos m a) ∧
      s.regs.get .rbp = nv (scope m a) ∧ s.mem = u.mem := by
  have g0 := I.gd
  have co0 := g0.core
  have l0 := co0.fr.live
  have hsc := sc_lt m a
  have hend := (enc_fit h.entry).2
  have hc64 : count < 2 ^ 64 := by have := F.fsc; omega
  -- 1888: rcx := [SP + 0x60]
  obtain ⟨sf1, v1⟩ := h.rdS co0 0x60 (by omega)
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g0 i1888_l rfl rfl
    (by rw [accessOf_load u 5 .rcx .rsp 0x60#64]; exact sf1)
    (movLoad_step u l0 .rcx .rsp 0x60#64 5) (keepR .rcx (by decide) _ _) rfl
  have l1 := g1.core.fr.live
  have co1 := g1.core
  have x1 : s1.regs.get .rcx = nv k := by rw [rg1, Regs.get_set_same, v1]; exact I.l60
  -- 1893: cmp rcx, [SP + 0x50]
  obtain ⟨sf2, v2⟩ := h.rdS co1 0x50 (by omega)
  have l50' : lw e s1 0x50 = nv count := by show s1.mem.readSize .q _ = _; rw [mm1]; exact I.l50
  obtain ⟨s2, g2, rg2, mm2, ff2⟩ := h.adv g1 i1893_l rfl rfl
    (by rw [Acc2.cmpRM s1 5 .rcx .rsp 0x50#64]; exact sf2)
    (cmpRMq_step s1 l1 .rcx .rsp 0x50#64 5) (keepR0 _) (df_sub _ _ _ _)
  have fz : Cc.ae.eval s2.flags = false := by
    rw [ff2, ae_sub, x1, v2, l50', toNat_ofNat_lt hc64, toNat_ofNat_lt (by omega)]
    exact decide_eq_false (by omega)
  -- 1898: jae 1994, not taken
  have g3 := h.jf g2 i1898_l fz
  generalize hs3 : ({s2 with rip := pcOf dv e.link (1898 + 2)} : Cpu) = s3 at g3
  have l3 := g3.core.fr.live
  have co3 := g3.core
  have rs3 : ∀ x, s3.regs.get x = s1.regs.get x := by intro x; rw [← hs3]; show s2.regs.get x = _; rw [rg2]
  have ms3 : s3.mem = u.mem := by rw [← hs3]; show s2.mem = _; rw [mm2, mm1]
  -- 1900: rsi := [SP + 0x58]
  obtain ⟨sf4, v4⟩ := h.rdS co3 0x58 (by omega)
  obtain ⟨s4, g4, rg4, mm4, ff4⟩ := h.adv g3 i1900_l rfl rfl
    (by rw [accessOf_load s3 5 .rsi .rsp 0x58#64]; exact sf4)
    (movLoad_step s3 l3 .rsi .rsp 0x58#64 5) (keepR .rsi (by decide) _ _) rfl
  have l4 := g4.core.fr.live
  have ms4 : s4.mem = u.mem := by rw [mm4, ms3]
  have x4 : s4.regs.get .rsi = nv (pos m a) := by
    rw [rg4, Regs.get_set_same, v4]; show s3.mem.readSize .q _ = _; rw [ms3]; exact I.l58
  have x4c : s4.regs.get .rcx = nv k := by rw [rg4, Regs.get_set_ne _ _ _ _ (by decide), rs3]; exact x1
  -- 1905: eax := [rsi + 4 * rcx]
  have hx1 : pos m a ≤ pos m a + 4 * k ∧ pos m a + 4 * k + 4 ≤ endAddr m a :=
    ⟨by omega, by have := F.fit; omega⟩
  obtain ⟨hr1, al1⟩ := h.en_enc32 g4.cur hx1
  obtain ⟨s5, g5, rg5, mm5, ff5⟩ := h.adv g4 i1905_l rfl rfl
    (by rw [show accessOf i1905 s4 = _ from Acc2.ld32x s4 3 .rax .rsi .rcx, x4, x4c, en_reg4]
        exact h.sf1 (fun i hi => Or.inr (Or.inr (al1 i hi))))
    (ld32x_step s4 l4 .rax .rsi .rcx 3) (keepR .rax (by decide) _ _) rfl
  have l5 := g5.core.fr.live
  have ms5 : s5.mem = u.mem := by rw [mm5, ms4]
  have x5 : s5.regs.get .rax = nv (u32At m (pos m a + 4 * k)) := by
    rw [rg5, Regs.get_set_same, x4, x4c, en_reg4, hr1, en_and32 _ (en_u32_lt _ _)]
  have x5s : s5.regs.get .rsi = nv (pos m a) := by rw [rg5, Regs.get_set_ne _ _ _ _ (by decide)]; exact x4
  have x5c : s5.regs.get .rcx = nv k := by rw [rg5, Regs.get_set_ne _ _ _ _ (by decide)]; exact x4c
  have x5b : s5.regs.get .rbp = nv (scope m a) := by
    rw [rg5, Regs.get_set_ne _ _ _ _ (by decide), rg4, Regs.get_set_ne _ _ _ _ (by decide), rs3, rg1,
      Regs.get_set_ne _ _ _ _ (by decide)]; exact I.rbp
  -- 1908: rdx := rcx + 1
  obtain ⟨s6, g6, rg6, mm6, ff6⟩ := h.adv g5 i1908_l rfl rfl
    (by rw [accessOf_lea s5 4 .rdx {base := some .rcx, disp := 1#64}]; exact safeAcc_nil _ _)
    (lea_step s5 l5 .rdx .rcx 1#64 4) (keepR .rdx (by decide) _ _) rfl
  have l6 := g6.core.fr.live
  have ms6 : s6.mem = u.mem := by rw [mm6, ms5]
  have x6 : s6.regs.get .rdx = nv (k + 1) := by
    rw [rg6, Regs.get_set_same, x5c, ← BitVec.ofNat_add]
  have x6a : s6.regs.get .rax = nv (u32At m (pos m a + 4 * k)) := by
    rw [rg6, Regs.get_set_ne _ _ _ _ (by decide)]; exact x5
  have x6s : s6.regs.get .rsi = nv (pos m a) := by rw [rg6, Regs.get_set_ne _ _ _ _ (by decide)]; exact x5s
  have x6b : s6.regs.get .rbp = nv (scope m a) := by rw [rg6, Regs.get_set_ne _ _ _ _ (by decide)]; exact x5b
  -- 1912: r9 := rbp
  obtain ⟨s7, g7, rg7, mm7, ff7⟩ := h.adv g6 i1912_l rfl rfl
    (by rw [accessOf_movReg s6 3 .r9 .rbp]; exact safeAcc_nil _ _)
    (movReg_step s6 l6 .r9 .rbp 3) (keepR .r9 (by decide) _ _) rfl
  have l7 := g7.core.fr.live
  have co7 := g7.core
  have ms7 : s7.mem = u.mem := by rw [mm7, ms6]
  have x7 : s7.regs.get .r9 = nv (scope m a) := by rw [rg7, Regs.get_set_same]; exact x6b
  have x7a : s7.regs.get .rax = nv (u32At m (pos m a + 4 * k)) := by
    rw [rg7, Regs.get_set_ne _ _ _ _ (by decide)]; exact x6a
  have x7s : s7.regs.get .rsi = nv (pos m a) := by rw [rg7, Regs.get_set_ne _ _ _ _ (by decide)]; exact x6s
  have x7d : s7.regs.get .rdx = nv (k + 1) := by rw [rg7, Regs.get_set_ne _ _ _ _ (by decide)]; exact x6
  have x7b : s7.regs.get .rbp = nv (scope m a) := by rw [rg7, Regs.get_set_ne _ _ _ _ (by decide)]; exact x6b
  -- 1915: cmp rdx, [SP + 0x50]
  obtain ⟨sf8, v8⟩ := h.rdS co7 0x50 (by omega)
  have l50'' : lw e s7 0x50 = nv count := by show s7.mem.readSize .q _ = _; rw [ms7]; exact I.l50
  obtain ⟨s8, g8, rg8, mm8, ff8⟩ := h.adv g7 i1915_l rfl rfl
    (by rw [Acc2.cmpRM s7 5 .rdx .rsp 0x50#64]; exact sf8)
    (cmpRMq_step s7 l7 .rdx .rsp 0x50#64 5) (keepR0 _) (df_sub _ _ _ _)
  have l8 := g8.core.fr.live
  have ms8 : s8.mem = u.mem := by rw [mm8, ms7]
  have hae : Cc.ae.eval s8.flags = decide (count ≤ k + 1) := by
    rw [ff8, ae_sub, x7d, v8, l50'', toNat_ofNat_lt hc64, toNat_ofNat_lt (by omega)]
  by_cases hlast : count ≤ k + 1
  · -- 1920: jae 1926, taken
    have g9 := h.jt g8 i1920_l 1926 (by decide) (by rw [offset_eq]; rfl) (by rw [hae]; exact decide_eq_true hlast)
    have hstop : nestedStop m (pos m a) (scope m a) count k = scope m a := by
      unfold nestedStop; rw [if_neg (by omega)]
    refine ⟨_, 9, by omega, g9, ?_, ?_, ?_, ?_, ?_⟩
    · show s8.regs.get .rax = _; rw [rg8]; exact x7a
    · show s8.regs.get .r9 = _; rw [rg8, hstop]; exact x7
    · show s8.regs.get .rsi = _; rw [rg8]; exact x7s
    · show s8.regs.get .rbp = _; rw [rg8]; exact x7b
    · show s8.mem = _; rw [ms8]
  · -- 1920: jae 1926, not taken; 1922: r9d := [rsi + 4 * rdx]
    have g9 := h.jf g8 i1920_l (by rw [hae]; exact decide_eq_false hlast)
    generalize hs9 : ({s8 with rip := pcOf dv e.link (1920 + 2)} : Cpu) = s9 at g9
    have l9 := g9.core.fr.live
    have rs9 : ∀ x, s9.regs.get x = s8.regs.get x := by intro x; rw [← hs9]
    have ms9 : s9.mem = u.mem := by rw [← hs9]; show s8.mem = _; exact ms8
    have hx2 : pos m a ≤ pos m a + 4 * (k + 1) ∧ pos m a + 4 * (k + 1) + 4 ≤ endAddr m a :=
      ⟨by omega, by have := F.fit; omega⟩
    obtain ⟨hr2, al2⟩ := h.en_enc32 g9.cur hx2
    have x9s : s9.regs.get .rsi = nv (pos m a) := by rw [rs9, rg8]; exact x7s
    have x9d : s9.regs.get .rdx = nv (k + 1) := by rw [rs9, rg8]; exact x7d
    obtain ⟨s10, g10, rg10, mm10, ff10⟩ := h.adv g9 i1922_l rfl rfl
      (by rw [show accessOf i1922 s9 = _ from Acc2.ld32x s9 4 .r9 .rsi .rdx, x9s, x9d, en_reg4]
          exact h.sf1 (fun i hi => Or.inr (Or.inr (al2 i hi))))
      (ld32x_step s9 l9 .r9 .rsi .rdx 4) (keepR .r9 (by decide) _ _) rfl
    have hstop : nestedStop m (pos m a) (scope m a) count k = u32At m (pos m a + 4 * (k + 1)) := by
      unfold nestedStop; rw [if_pos (by omega)]
    refine ⟨_, 10, by omega, g10, ?_, ?_, ?_, ?_, ?_⟩
    · show s10.regs.get .rax = _
      rw [rg10, Regs.get_set_ne _ _ _ _ (by decide), rs9, rg8]; exact x7a
    · show s10.regs.get .r9 = _
      rw [rg10, Regs.get_set_same, x9s, x9d, en_reg4, hr2, hstop, en_and32 _ (en_u32_lt _ _)]
    · show s10.regs.get .rsi = _
      rw [rg10, Regs.get_set_ne _ _ _ _ (by decide), rs9, rg8]; exact x7s
    · show s10.regs.get .rbp = _
      rw [rg10, Regs.get_set_ne _ _ _ _ (by decide), rs9, rg8]; exact x7b
    · show s10.mem = _; rw [mm10, ms9]

set_option maxHeartbeats 4000000 in
/-- The loop at 1888 with no entry left: label 288. -/
theorem n_exit {SB : Bytes → Args → Nat} (j1967 : J1967 SB e m a) {u : Cpu} {n r b : Nat} {stp stk : DState}
    {count : Nat} (F : NestF m a r b stp count) (I : NestI e m a u n r b stp count count stk)
    (hn : n + 3 + 32 ≤ SB m a) : Fin SB e m a := by
  have g0 := I.gd
  have co0 := g0.core
  have l0 := co0.fr.live
  have hc64 : count < 2 ^ 64 := by have := F.fsc; have := sc_lt m a; omega
  obtain ⟨sf1, v1⟩ := h.rdS co0 0x60 (by omega)
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g0 i1888_l rfl rfl
    (by rw [accessOf_load u 5 .rcx .rsp 0x60#64]; exact sf1)
    (movLoad_step u l0 .rcx .rsp 0x60#64 5) (keepR .rcx (by decide) _ _) rfl
  have l1 := g1.core.fr.live
  have co1 := g1.core
  have x1 : s1.regs.get .rcx = nv count := by rw [rg1, Regs.get_set_same, v1]; exact I.l60
  obtain ⟨sf2, v2⟩ := h.rdS co1 0x50 (by omega)
  have l50' : lw e s1 0x50 = nv count := by show s1.mem.readSize .q _ = _; rw [mm1]; exact I.l50
  obtain ⟨s2, g2, rg2, mm2, ff2⟩ := h.adv g1 i1893_l rfl rfl
    (by rw [Acc2.cmpRM s1 5 .rcx .rsp 0x50#64]; exact sf2)
    (cmpRMq_step s1 l1 .rcx .rsp 0x50#64 5) (keepR0 _) (df_sub _ _ _ _)
  have fz : Cc.ae.eval s2.flags = true := by
    rw [ff2, ae_sub, x1, v2, l50', toNat_ofNat_lt hc64]
    exact decide_eq_true (le_refl _)
  have g3 := h.jt g2 i1898_l 1994 (by decide) (by rw [offset_eq]; rfl) fz
  have hpw := F.walk
  have hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok stk) := by
    rw [hpw, en_nested_eq F.part F.hes F.hne F.htab F.hchk, I.walk]
  exact j1967 _ _ stk g3.reach (by omega) g3.core rfl hstep g3.cur

set_option maxHeartbeats 8000000 in
/-- 1926 to the `call` at 1973. -/
theorem n_setup (rs : RegionOffStack e m a) {s : Cpu} {n r b : Nat} {stp stk : DState} {count k : Nat}
    (F : NestF m a r b stp count) (hk : k < count) (hel : (nd m a).element < (D m a).nodesCount)
    (top : TopCall m a (nd m a).element ⟨stk.next, stk.next, formNested⟩
      (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) stk)
    (g : Gd e m a s n 1926 stk) (hrax : s.regs.get .rax = nv (u32At m (pos m a + 4 * k)))
    (hr9 : s.regs.get .r9 = nv (nestedStop m (pos m a) (scope m a) count k))
    (hbp : s.regs.get .rbp = nv (scope m a))
    (l48 : lw e s 0x48 = nv ((D m a).nodeAddr (nd m a).element)) (l50 : lw e s 0x50 = nv count)
    (l58 : lw e s 0x58 = nv (pos m a)) (l60 : lw e s 0x60 = nv k) :
    ∃ v, Reach e m a v (n + 11) ∧
      CallAt e m a v 1973 (nd m a).element ⟨stk.next, stk.next, formNested⟩
        (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) stk ∧
      lw e v 0x48 = nv ((D m a).nodeAddr (nd m a).element) ∧ lw e v 0x50 = nv count ∧
      lw e v 0x58 = nv (pos m a) ∧ lw e v 0x60 = nv k ∧ v.regs.get .rbp = nv (scope m a) := by
  have co0 := g.core
  have l0 := co0.fr.live
  have hnx : stk.next < 2 ^ 64 :=
    ((Ssz.Proofs.Reference.DecodeRequests2.top_fit m a h.entry top).2.2 (Or.inr F.hes)).2
  have hss := en_chk_at F.hchk hk
  have hsl := en_stop_lt m a (pos m a) count k
  have hsub : nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k) < 2 ^ 64 := by omega
  have ⟨hs64, hm64⟩ := el_lt m a
  -- 1926: r9 := r9 - rax
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g i1926_l rfl rfl
    (by rw [accessOf_binRegReg s 3 .sub .q .r9 .rax]; exact safeAcc_nil _ _)
    (subRR_step s l0 .r9 .rax 3) (keepR .r9 (by decide) _ _) (df_sub _ _ _ _)
  have l1 := g1.core.fr.live
  have x1 : s1.regs.get .r9 = nv (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) := by
    rw [rg1, Regs.get_set_same, hr9, hrax, nv_sub hss hsl]
  have x1b : s1.regs.get .rbp = nv (scope m a) := by
    rw [rg1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hbp
  -- 1929: r8 := [r13 + 8]
  obtain ⟨sf2, v2⟩ := h.rdC8 g1
  obtain ⟨s2, g2, rg2, mm2, ff2⟩ := h.adv g1 i1929_l rfl rfl
    (by rw [accessOf_load s1 4 .r8 .r13 0x8#64]; exact sf2)
    (movLoad_step s1 l1 .r8 .r13 0x8#64 4) (keepR .r8 (by decide) _ _) rfl
  have l2 := g2.core.fr.live
  have co2 := g2.core
  have x2 : s2.regs.get .r8 = nv stk.next := by rw [rg2, Regs.get_set_same]; exact v2
  have x2r9 : s2.regs.get .r9 = nv (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) := by
    rw [rg2, Regs.get_set_ne _ _ _ _ (by decide)]; exact x1
  -- 1933: rsi := [SP + 0x48]
  obtain ⟨sf3, v3⟩ := h.rdS co2 0x48 (by omega)
  have lm2 : ∀ c, lw e s2 c = lw e s c := by
    intro c; show s2.mem.readSize .q _ = s.mem.readSize .q _; rw [mm2, mm1]
  obtain ⟨s3, g3, rg3, mm3, ff3⟩ := h.adv g2 i1933_l rfl rfl
    (by rw [accessOf_load s2 5 .rsi .rsp 0x48#64]; exact sf3)
    (movLoad_step s2 l2 .rsi .rsp 0x48#64 5) (keepR .rsi (by decide) _ _) rfl
  have l3 := g3.core.fr.live
  have x3 : s3.regs.get .rsi = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [rg3, Regs.get_set_same, v3, lm2]; exact l48
  have co3 := g3.core
  -- 1938: [SP] := r8
  obtain ⟨s4, g4, rg4, ff4, w4, fr4⟩ := h.advS g3 rs i1938_l rfl rfl 0x0 (Or.inl (by omega))
    (h.rsp_add co3 0x0) (by rw [accessOf_store s3 4 .rsp .r8 0x0#64]; simp)
    (movStore_step s3 l3 .r8 .rsp 0x0#64 4) rfl
  have l4 := g4.core.fr.live
  have co4 := g4.core
  -- 1942: [SP + 8] := r8
  obtain ⟨s5, g5, rg5, ff5, w5, fr5⟩ := h.advS g4 rs i1942_l rfl rfl 0x8 (Or.inl (by omega))
    (h.rsp_add co4 0x8) (by rw [accessOf_store s4 5 .rsp .r8 0x8#64]; simp)
    (movStore_step s4 l4 .r8 .rsp 0x8#64 5) rfl
  have l5 := g5.core.fr.live
  have co5 := g5.core
  -- 1947: [SP + 0x10] := 1
  obtain ⟨s6, g6, rg6, ff6, w6, fr6⟩ := h.advS g5 rs i1947_l rfl rfl 0x10 (Or.inl (by omega))
    (h.rsp_add co5 0x10) (by rw [accessOf_stImm s5 9 .rsp 0x10#64 0x1#64]; simp)
    (stImm_step s5 l5 .rsp 0x10#64 0x1#64 9) rfl
  have l6 := g6.core.fr.live
  have co6 := g6.core
  -- 1956: [SP + 0x18] := r9
  obtain ⟨s7, g7, rg7, ff7, w7, fr7⟩ := h.advS g6 rs i1956_l rfl rfl 0x18 (Or.inl (by omega))
    (h.rsp_add co6 0x18) (by rw [accessOf_store s6 5 .rsp .r9 0x18#64]; simp)
    (movStore_step s6 l6 .r9 .rsp 0x18#64 5) rfl
  have l7 := g7.core.fr.live
  -- the register moves
  obtain ⟨s8, g8, rg8, mm8, ff8⟩ := h.adv g7 i1961_l rfl rfl
    (by rw [accessOf_movReg s7 3 .rsi .rsi]; exact safeAcc_nil _ _)
    (movReg_step s7 l7 .rsi .rsi 3) (keepR .rsi (by decide) _ _) rfl
  have l8 := g8.core.fr.live
  obtain ⟨s9, g9, rg9, mm9, ff9⟩ := h.adv g8 i1964_l rfl rfl
    (by rw [accessOf_movReg s8 3 .rdi .rbx]; exact safeAcc_nil _ _)
    (movReg_step s8 l8 .rdi .rbx 3) (keepR .rdi (by decide) _ _) rfl
  have l9 := g9.core.fr.live
  obtain ⟨s10, g10, rg10, mm10, ff10⟩ := h.adv g9 i1967_l rfl rfl
    (by rw [accessOf_movReg s9 3 .rdx .rsp]; exact safeAcc_nil _ _)
    (movReg_step s9 l9 .rdx .rsp 3) (keepR .rdx (by decide) _ _) rfl
  have l10 := g10.core.fr.live
  obtain ⟨s11, g11, rg11, mm11, ff11⟩ := h.adv g10 i1970_l rfl rfl
    (by rw [accessOf_movReg s10 3 .rcx .r13]; exact safeAcc_nil _ _)
    (movReg_step s10 l10 .rcx .r13 3) (keepR .rcx (by decide) _ _) rfl
  -- the facts of the state at 1973
  have MM : s11.mem = s7.mem := by rw [mm11, mm10, mm9, mm8]
  have G7 : ∀ x, x ≠ .rsi → x ≠ .rdi → x ≠ .rdx → x ≠ .rcx → s11.regs.get x = s7.regs.get x := by
    intro x h1 h2 h3 h4
    rw [rg11, Regs.get_set_ne _ _ _ _ (Ne.symm h4), rg10, Regs.get_set_ne _ _ _ _ (Ne.symm h3), rg9,
      Regs.get_set_ne _ _ _ _ (Ne.symm h2), rg8, Regs.get_set_ne _ _ _ _ (Ne.symm h1)]
  have lm7 : ∀ c, c + 8 ≤ 176 → (c + 8 ≤ 0x0 ∨ 0x0 + 8 ≤ c) → (c + 8 ≤ 0x8 ∨ 0x8 + 8 ≤ c) →
      (c + 8 ≤ 0x10 ∨ 0x10 + 8 ≤ c) → (c + 8 ≤ 0x18 ∨ 0x18 + 8 ≤ c) → lw e s7 c = lw e s3 c := by
    intro c hc a1 a2 a3 a4
    rw [fr7 c hc a4, fr6 c hc a3, fr5 c hc a2, fr4 c hc a1]
  have lm3 : ∀ c, lw e s3 c = lw e s c := by
    intro c; show s3.mem.readSize .q _ = s.mem.readSize .q _; rw [mm3, mm2, mm1]
  have W0 : lw e s7 0x0 = nv stk.next := by
    rw [fr7 0x0 (by omega) (Or.inl (by omega)), fr6 0x0 (by omega) (Or.inl (by omega)),
      fr5 0x0 (by omega) (Or.inl (by omega)), w4, rg3, Regs.get_set_ne _ _ _ _ (by decide)]
    exact x2
  have W8 : lw e s7 0x8 = nv stk.next := by
    rw [fr7 0x8 (by omega) (Or.inl (by omega)), fr6 0x8 (by omega) (Or.inl (by omega)), w5, rg4, rg3,
      Regs.get_set_ne _ _ _ _ (by decide)]
    exact x2
  have W16 : lw e s7 0x10 = nv formNested := by
    rw [fr7 0x10 (by omega) (Or.inl (by omega)), w6]; rfl
  have W24 : lw e s7 0x18 = nv (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) := by
    rw [w7, rg6, rg5, rg4, rg3, Regs.get_set_ne _ _ _ _ (by decide)]; exact x2r9
  have W48 : lw e s7 0x48 = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [lm7 0x48 (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
      lm3]; exact l48
  have W50 : lw e s7 0x50 = nv count := by
    rw [lm7 0x50 (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
      lm3]; exact l50
  have W58 : lw e s7 0x58 = nv (pos m a) := by
    rw [lm7 0x58 (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
      lm3]; exact l58
  have W60 : lw e s7 0x60 = nv k := by
    rw [lm7 0x60 (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
      lm3]; exact l60
  have LW11 : ∀ c, lw e s11 c = lw e s7 c := by
    intro c; show s11.mem.readSize .q _ = s7.mem.readSize .q _; rw [MM]
  have g10c := g10.core
  have g9c := g9.core
  have e0 : SP e = nv (rE e - 168 + 0x0) := by rw [Nat.add_zero]; rfl
  refine ⟨s11, g11.reach.cast (by omega), ⟨g11.core, g11.cur, g11.rip, top, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [rg11, Regs.get_set_ne _ _ _ _ (by decide), rg10, Regs.get_set_ne _ _ _ _ (by decide), rg9,
      Regs.get_set_same]; exact g8.core.rbx
  · rw [rg11, Regs.get_set_ne _ _ _ _ (by decide), rg10, Regs.get_set_ne _ _ _ _ (by decide), rg9,
      Regs.get_set_ne _ _ _ _ (by decide), rg8, Regs.get_set_same, rg7, rg6, rg5, rg4]; exact x3
  · rw [rg11, Regs.get_set_ne _ _ _ _ (by decide), rg10, Regs.get_set_same]; exact g9c.fr.rsp
  · rw [rg11, Regs.get_set_same]; exact g10c.fr.r13
  · rw [e0]; show lw e s11 0x0 = _; rw [LW11]; exact W0
  · rw [show SP e + (8 : Val) = nv (rE e - 168 + 0x8) from h.sp_add 8]; show lw e s11 0x8 = _; rw [LW11]; exact W8
  · rw [show SP e + (0x10 : Val) = nv (rE e - 168 + 0x10) from h.sp_add 0x10]; show lw e s11 0x10 = _
    rw [LW11]; exact W16
  · rw [show SP e + (0x18 : Val) = nv (rE e - 168 + 0x18) from h.sp_add 0x18]; show lw e s11 0x18 = _
    rw [LW11]; exact W24
  · exact ⟨hnx, by show formNested < 2 ^ 64; decide, hsub⟩
  · rw [LW11]; exact W48
  · rw [LW11]; exact W50
  · rw [LW11]; exact W58
  · rw [LW11]; exact W60
  · rw [G7 .rbp (by decide) (by decide) (by decide) (by decide), rg7, rg6, rg5, rg4, rg3,
      Regs.get_set_ne _ _ _ _ (by decide), rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1,
      Regs.get_set_ne _ _ _ _ (by decide)]; exact hbp

end Setup

end Ssz.X86_64.ssz_decode_value
