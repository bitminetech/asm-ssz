import SszProofs.X86_64.ssz_decode_value.DecodePubSeqPoint

/-! Observational slot setup and successful iteration of the fixed-sequence decoder. -/
namespace Ssz.X86_64.ssz_decode_value

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_logic testRR_step cmpMI_step stImm_step)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
theorem fixed_setup_observed {s0 : Cpu} {r b : Nat} {stp : DState} {k : Nat} {st : DState}
    (L : DecodePub.FixedSeqLoop e m a s0 r b stp k st) (rs : RegionOffStack e m a) (hk : k < cnt m a)
    (hel : (nd m a).element < (D m a).nodesCount)
    (top : TopCall m a (nd m a).element (tE m a b stp k) (el m a).sszSize st)
    (hb64 : b < 2 ^ 64) :
    ∃ tr v, DPiece e m a s0 v tr 13 ∧ CallAt e m a v 1552 (nd m a).element (tE m a b stp k) (el m a).sszSize st ∧
      lw e v 0x48 = nv ((D m a).nodeAddr (nd m a).element) ∧ lw e v 0x50 = nv (cnt m a - k) ∧
      lw e v 0x58 = nv (stp.next + k * (el m a).memSize) ∧ v.regs.get .r15 = nv b ∧
      tr.map Prod.snd = [i1491, i1497, i1503, i1508, i1512, i1517, i1521, i1526, i1535, i1540, i1543, i1546, i1549] ∧
      accessList (observe s0 (tr.map Prod.snd)) =
        [⟨false, SP e + 0x50#64, 8⟩, ⟨false, SP e + 0x48#64, 8⟩,
          ⟨false, nv ((D m a).nodeAddr (nd m a).element) + 0x18#64, 8⟩, ⟨false, SP e + 0x58#64, 8⟩,
          ⟨true, SP e + 0#64, 8⟩, ⟨true, SP e + 8#64, 8⟩, ⟨true, SP e + 0x10#64, 8⟩,
          ⟨true, SP e + 0x18#64, 8⟩] := by
  have g0 : TracePoint e m a s0 1491 st := ⟨L.core, L.cursor, L.pc⟩
  have co0 := g0.core
  have l0 := co0.fr.live
  have hcnt : cnt m a < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (sc_lt m a)
  have ⟨hs64, hm64⟩ := el_lt m a
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  -- 1491: cmpq $0, 0x50(%rsp)
  obtain ⟨sf1, v1⟩ := h.rdS co0 0x50 (by omega)
  obtain ⟨s1, p1, g1, rg1, mm1, ff1⟩ := h.piece_adv g0 i1491_l rfl rfl
    (by rw [accessOf_cmpMI .rsp 0x50#64 0x0#64 6 s0]; exact sf1)
    (Ssz.X86_64.ssz_get_generalized_index.cmpMI_step s0 l0 .rsp 0x50#64 0x0#64 6) (keepR0 _) (df_sub _ _ _ _)
  have fz : Cc.e.eval s1.flags = false := by
    rw [ff1, e_sub, v1, L.l50]
    simp only [decide_eq_false_iff_not]
    intro c
    have := (nvz (show cnt m a - k < 2 ^ 64 by omega)).mp c
    omega
  obtain ⟨p2, g2⟩ := h.piece_jf g1 i1497_l fz
  generalize hs2 : ({s1 with rip := pcOf dv e.link (1497 + 6)} : Cpu) = s2 at g2 p2
  have l2 := g2.core.fr.live
  have co2 := g2.core
  have rs2 : ∀ x, s2.regs.get x = s0.regs.get x := by intro x; rw [← hs2]; show s1.regs.get x = _; rw [rg1]
  have ms2 : s2.mem = s0.mem := by rw [← hs2]; show s1.mem = _; rw [mm1]
  -- 1503: rsi := [SP + 0x48]
  obtain ⟨sf3, v3⟩ := h.rdS co2 0x48 (by omega)
  obtain ⟨s3, p3, g3, rg3, mm3, ff3⟩ := h.piece_adv g2 i1503_l rfl rfl
    (by rw [accessOf_load s2 5 .rsi .rsp 0x48#64]; exact sf3)
    (movLoad_step s2 l2 .rsi .rsp 0x48#64 5) (keepR .rsi (by decide) _ _) rfl
  have l3 := g3.core.fr.live
  have x3 : s3.regs.get .rsi = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [rg3, Regs.get_set_same, v3]; show s2.mem.readSize .q _ = _; rw [ms2]; exact L.l48
  -- 1508: r9 := [rsi + 0x18]
  obtain ⟨sf4, v4⟩ := h.piece_rdN g3 hel x3 24 (by omega)
  obtain ⟨s4, p4, g4, rg4, mm4, ff4⟩ := h.piece_adv g3 i1508_l rfl rfl
    (by rw [accessOf_load s3 4 .r9 .rsi 0x18#64]; exact sf4)
    (movLoad_step s3 l3 .r9 .rsi 0x18#64 4) (keepR .r9 (by decide) _ _) rfl
  have l4 := g4.core.fr.live
  have x4 : s4.regs.get .r9 = nv (el m a).sszSize := by rw [rg4, Regs.get_set_same]; exact v4
  have co4 := g4.core
  -- 1512: r8 := [SP + 0x58]
  obtain ⟨sf5, v5⟩ := h.rdS co4 0x58 (by omega)
  obtain ⟨s5, p5, g5, rg5, mm5, ff5⟩ := h.piece_adv g4 i1512_l rfl rfl
    (by rw [accessOf_load s4 5 .r8 .rsp 0x58#64]; exact sf5)
    (movLoad_step s4 l4 .r8 .rsp 0x58#64 5) (keepR .r8 (by decide) _ _) rfl
  have l5 := g5.core.fr.live
  have x5 : s5.regs.get .r8 = nv (stp.next + k * (el m a).memSize) := by
    rw [rg5, Regs.get_set_same, v5]; show s4.mem.readSize .q _ = _; rw [mm4, mm3, ms2]; exact L.l58
  have co5 := g5.core
  -- 1517: [SP] := r8
  obtain ⟨s6, p6, g6, rg6, ff6, w6, fr6⟩ := h.piece_advS g5 rs i1517_l rfl rfl 0x0 (Or.inl (by omega))
    (h.rsp_add co5 0x0) (by rw [accessOf_store s5 4 .rsp .r8 0x0#64]; simp)
    (movStore_step s5 l5 .r8 .rsp 0x0#64 4) rfl
  have l6 := g6.core.fr.live
  have co6 := g6.core
  -- 1521: [SP + 8] := r15
  obtain ⟨s7, p7, g7, rg7, ff7, w7, fr7⟩ := h.piece_advS g6 rs i1521_l rfl rfl 0x8 (Or.inl (by omega))
    (h.rsp_add co6 0x8) (by rw [accessOf_store s6 5 .rsp .r15 0x8#64]; simp)
    (movStore_step s6 l6 .r15 .rsp 0x8#64 5) rfl
  have l7 := g7.core.fr.live
  have co7 := g7.core
  -- 1526: [SP + 0x10] := 0
  obtain ⟨s8, p8, g8, rg8, ff8, w8, fr8⟩ := h.piece_advS g7 rs i1526_l rfl rfl 0x10 (Or.inl (by omega))
    (h.rsp_add co7 0x10) (by rw [accessOf_stImm s7 9 .rsp 0x10#64 0x0#64]; simp)
    (stImm_step s7 l7 .rsp 0x10#64 0x0#64 9) rfl
  have l8 := g8.core.fr.live
  have co8 := g8.core
  -- 1535: [SP + 0x18] := r9
  obtain ⟨s9, p9, g9, rg9, ff9, w9, fr9⟩ := h.piece_advS g8 rs i1535_l rfl rfl 0x18 (Or.inl (by omega))
    (h.rsp_add co8 0x18) (by rw [accessOf_store s8 5 .rsp .r9 0x18#64]; simp)
    (movStore_step s8 l8 .r9 .rsp 0x18#64 5) rfl
  have l9 := g9.core.fr.live
  -- the register moves
  obtain ⟨s10, p10, g10, rg10, mm10, ff10⟩ := h.piece_adv g9 i1540_l rfl rfl
    (by rw [accessOf_movReg s9 3 .rsi .rsi]; exact safeAcc_nil _ _)
    (movReg_step s9 l9 .rsi .rsi 3) (keepR .rsi (by decide) _ _) rfl
  have l10 := g10.core.fr.live
  obtain ⟨s11, p11, g11, rg11, mm11, ff11⟩ := h.piece_adv g10 i1543_l rfl rfl
    (by rw [accessOf_movReg s10 3 .rdi .rbx]; exact safeAcc_nil _ _)
    (movReg_step s10 l10 .rdi .rbx 3) (keepR .rdi (by decide) _ _) rfl
  have l11 := g11.core.fr.live
  obtain ⟨s12, p12, g12, rg12, mm12, ff12⟩ := h.piece_adv g11 i1546_l rfl rfl
    (by rw [accessOf_movReg s11 3 .rdx .rsp]; exact safeAcc_nil _ _)
    (movReg_step s11 l11 .rdx .rsp 3) (keepR .rdx (by decide) _ _) rfl
  have l12 := g12.core.fr.live
  obtain ⟨s13, p13, g13, rg13, mm13, ff13⟩ := h.piece_adv g12 i1549_l rfl rfl
    (by rw [accessOf_movReg s12 3 .rcx .r13]; exact safeAcc_nil _ _)
    (movReg_step s12 l12 .rcx .r13 3) (keepR .rcx (by decide) _ _) rfl
  -- the facts of the state at 1552
  have MM : s13.mem = s9.mem := by rw [mm13, mm12, mm11, mm10]
  have G9 : ∀ x, x ≠ .rsi → x ≠ .rdi → x ≠ .rdx → x ≠ .rcx → s13.regs.get x = s9.regs.get x := by
    intro x h1 h2 h3 h4
    rw [rg13, Regs.get_set_ne _ _ _ _ (Ne.symm h4), rg12, Regs.get_set_ne _ _ _ _ (Ne.symm h3), rg11,
      Regs.get_set_ne _ _ _ _ (Ne.symm h2), rg10, Regs.get_set_ne _ _ _ _ (Ne.symm h1)]
  have G0 : ∀ x, x ≠ .rsi → x ≠ .r9 → x ≠ .r8 → s9.regs.get x = s0.regs.get x := by
    intro x h1 h2 h3
    rw [rg9, rg8, rg7, rg6, rg5, Regs.get_set_ne _ _ _ _ (Ne.symm h3), rg4, Regs.get_set_ne _ _ _ _ (Ne.symm h2), rg3,
      Regs.get_set_ne _ _ _ _ (Ne.symm h1), rs2]
  have lw9 : ∀ c, c + 8 ≤ 176 → (c + 8 ≤ 0x0 ∨ 0x0 + 8 ≤ c) → (c + 8 ≤ 0x8 ∨ 0x8 + 8 ≤ c) →
      (c + 8 ≤ 0x10 ∨ 0x10 + 8 ≤ c) → (c + 8 ≤ 0x18 ∨ 0x18 + 8 ≤ c) → lw e s9 c = lw e s5 c := by
    intro c hc a1 a2 a3 a4
    rw [fr9 c hc a4, fr8 c hc a3, fr7 c hc a2, fr6 c hc a1]
  have lw5 : ∀ c, lw e s5 c = lw e s0 c := by
    intro c; show s5.mem.readSize .q _ = s0.mem.readSize .q _; rw [mm5, mm4, mm3, ms2]
  have W0 : lw e s9 0x0 = nv (stp.next + k * (el m a).memSize) := by
    rw [fr9 0x0 (by omega) (Or.inl (by omega)), fr8 0x0 (by omega) (Or.inl (by omega)),
      fr7 0x0 (by omega) (Or.inl (by omega)), w6]; exact x5
  have r15' : s6.regs.get .r15 = nv b := by
    rw [rg6, rg5, Regs.get_set_ne _ _ _ _ (by decide), rg4, Regs.get_set_ne _ _ _ _ (by decide), rg3,
      Regs.get_set_ne _ _ _ _ (by decide), rs2]; exact L.r15
  have W8 : lw e s9 0x8 = nv b := by
    rw [fr9 0x8 (by omega) (Or.inl (by omega)), fr8 0x8 (by omega) (Or.inl (by omega)), w7]
    exact r15'
  have W16 : lw e s9 0x10 = nv formPlace := by
    rw [fr9 0x10 (by omega) (Or.inl (by omega)), w8]; rfl
  have W24 : lw e s9 0x18 = nv (el m a).sszSize := by
    rw [w9, rg8, rg7, rg6, rg5, Regs.get_set_ne _ _ _ _ (by decide)]; exact x4
  have W48 : lw e s9 0x48 = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [lw9 0x48 (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)), lw5]
    exact L.l48
  have W50 : lw e s9 0x50 = nv (cnt m a - k) := by
    rw [lw9 0x50 (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)), lw5]
    exact L.l50
  have W58 : lw e s9 0x58 = nv (stp.next + k * (el m a).memSize) := by
    rw [lw9 0x58 (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)), lw5]
    exact L.l58
  have LW13 : ∀ c, lw e s13 c = lw e s9 c := by intro c; show s13.mem.readSize .q _ = s9.mem.readSize .q _; rw [MM]
  have x9si : s9.regs.get .rsi = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [rg9, rg8, rg7, rg6, rg5, Regs.get_set_ne _ _ _ _ (by decide), rg4, Regs.get_set_ne _ _ _ _ (by decide)]; exact x3
  have g11c := g11.core
  have g12c := g12.core
  have e0 : SP e = nv (rE e - 168 + 0x0) := by rw [Nat.add_zero]; rfl
  have A1 : accessList (observe s0 [i1491]) = [⟨false, SP e + 0x50#64, 8⟩] := by simp [observe, accessList, accessOf_cmpMI, co0.fr.rsp]
  have A2 : accessList (observe s1 [i1497]) = [] := by simp [observe, accessList, accessOf_jcc]
  have A3 : accessList (observe s2 [i1503]) = [⟨false, SP e + 0x48#64, 8⟩] := by simp [observe, accessList, accessOf_load, co2.fr.rsp]
  have A4 : accessList (observe s3 [i1508]) = [⟨false, nv ((D m a).nodeAddr (nd m a).element) + 0x18#64, 8⟩] := by simp [observe, accessList, accessOf_load, x3]
  have A5 : accessList (observe s4 [i1512]) = [⟨false, SP e + 0x58#64, 8⟩] := by simp [observe, accessList, accessOf_load, co4.fr.rsp]
  have A6 : accessList (observe s5 [i1517]) = [⟨true, SP e + 0#64, 8⟩] := by simp [observe, accessList, accessOf_store, co5.fr.rsp]
  have A7 : accessList (observe s6 [i1521]) = [⟨true, SP e + 8#64, 8⟩] := by simp [observe, accessList, accessOf_store, co6.fr.rsp]
  have A8 : accessList (observe s7 [i1526]) = [⟨true, SP e + 0x10#64, 8⟩] := by simp [observe, accessList, accessOf_stImm, co7.fr.rsp]
  have A9 : accessList (observe s8 [i1535]) = [⟨true, SP e + 0x18#64, 8⟩] := by simp [observe, accessList, accessOf_store, co8.fr.rsp]
  have A10 : accessList (observe s9 [i1540]) = [] := by simp [observe, accessList, accessOf_movReg]
  have A11 : accessList (observe s10 [i1543]) = [] := by simp [observe, accessList, accessOf_movReg]
  have A12 : accessList (observe s11 [i1546]) = [] := by simp [observe, accessList, accessOf_movReg]
  have A13 : accessList (observe s12 [i1549]) = [] := by simp [observe, accessList, accessOf_movReg]
  have front2 := p1.append p2
  have O2 := piece_access_append p1 p2 A1 A2
  have front3 := front2.append p3
  have O3 := piece_access_append front2 p3 O2 A3
  have front4 := front3.append p4
  have O4 := piece_access_append front3 p4 O3 A4
  have front5 := front4.append p5
  have O5 := piece_access_append front4 p5 O4 A5
  have front6 := front5.append p6
  have O6 := piece_access_append front5 p6 O5 A6
  have front7 := front6.append p7
  have O7 := piece_access_append front6 p7 O6 A7
  have front8 := front7.append p8
  have O8 := piece_access_append front7 p8 O7 A8
  have front9 := front8.append p9
  have O9 := piece_access_append front8 p9 O8 A9
  have front10 := front9.append p10
  have O10 := piece_access_append front9 p10 O9 A10
  have front11 := front10.append p11
  have O11 := piece_access_append front10 p11 O10 A11
  have front12 := front11.append p12
  have O12 := piece_access_append front11 p12 O11 A12
  have front13 := front12.append p13
  have O13 := piece_access_append front12 p13 O12 A13
  refine ⟨_, s13, front13, ⟨g13.core, g13.cur, g13.rip, top, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [rg13, Regs.get_set_ne _ _ _ _ (by decide), rg12, Regs.get_set_ne _ _ _ _ (by decide), rg11,
      Regs.get_set_same, rg10, Regs.get_set_ne _ _ _ _ (by decide)]; exact g9.core.rbx
  · rw [rg13, Regs.get_set_ne _ _ _ _ (by decide), rg12, Regs.get_set_ne _ _ _ _ (by decide), rg11,
      Regs.get_set_ne _ _ _ _ (by decide), rg10, Regs.get_set_same]; exact x9si
  · rw [rg13, Regs.get_set_ne _ _ _ _ (by decide), rg12, Regs.get_set_same]; exact g11c.fr.rsp
  · rw [rg13, Regs.get_set_same]; exact g12c.fr.r13
  · rw [e0]; show lw e s13 0x0 = _; rw [LW13]; exact W0
  · rw [show SP e + (8 : Val) = nv (rE e - 168 + 0x8) from h.sp_add 8]; show lw e s13 0x8 = _; rw [LW13]; exact W8
  · rw [show SP e + (0x10 : Val) = nv (rE e - 168 + 0x10) from h.sp_add 0x10]; show lw e s13 0x10 = _
    rw [LW13]; exact W16
  · rw [show SP e + (0x18 : Val) = nv (rE e - 168 + 0x18) from h.sp_add 0x18]; show lw e s13 0x18 = _
    rw [LW13]; exact W24
  · exact ⟨hb64, by show formPlace < 2 ^ 64; decide, hs64⟩
  · rw [LW13]; exact W48
  · rw [LW13]; exact W50
  · rw [LW13]; exact W58
  · rw [G9 .r15 (by decide) (by decide) (by decide) (by decide), G0 .r15 (by decide) (by decide) (by decide)]
    exact L.r15
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using O13

set_option maxHeartbeats 8000000 in
theorem fixed_next_observed {f : Cpu} {r b : Nat} {stp : DState} {k : Nat} {st'' : DState}
    (g : TracePoint e m a f 1557 st'') (rax : f.regs.get .rax = 0) (hel : (nd m a).element < (D m a).nodesCount)
    (rs : RegionOffStack e m a) (hk : k < cnt m a) (r15 : f.regs.get .r15 = nv b)
    (l48 : lw e f 0x48 = nv ((D m a).nodeAddr (nd m a).element)) (l50 : lw e f 0x50 = nv (cnt m a - k))
    (l58 : lw e f 0x58 = nv (stp.next + k * (el m a).memSize))
    (pre : decFixedEntries (kid m a) (nd m a).element (k + 1) stp.next (el m a).memSize b (el m a).sszSize
      (stF m a r b stp) = .ok st'') :
    ∃ tr v, DPiece e m a f v tr 7 ∧ DecodePub.FixedSeqLoop e m a v r b stp (k + 1) st'' ∧
      tr.map Prod.snd = [i1557, i1560, i1566, i1571, i1575, i1580, i1585] ∧
      accessList (observe f (tr.map Prod.snd)) =
        [⟨false, SP e + 0x48#64, 8⟩, ⟨false, nv ((D m a).nodeAddr (nd m a).element) + 0x20#64, 8⟩,
          ⟨false, SP e + 0x58#64, 8⟩, ⟨true, SP e + 0x58#64, 8⟩,
          ⟨false, SP e + 0x50#64, 8⟩, ⟨true, SP e + 0x50#64, 8⟩] := by
  have co0 := g.core
  have l0 := co0.fr.live
  have hcnt : cnt m a < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (sc_lt m a)
  have ⟨hs64, hm64⟩ := el_lt m a
  -- 1557: test rax, rax
  obtain ⟨s1, p1, g1, rg1, mm1, ff1⟩ := h.piece_adv g i1557_l rfl rfl
    (by rw [show accessOf i1557 f = [] from accessOf_binRegReg f 3 .test .q .rax .rax]; exact safeAcc_nil _ _)
    (testRR_step f l0 .rax 3) (keepR0 _) (df_logic _ _ _ _)
  have l1 := g1.core.fr.live
  have fz : Cc.ne.eval s1.flags = false := by
    rw [ff1, ne_logic, rax]; rfl
  obtain ⟨p2, g2⟩ := h.piece_jf g1 i1560_l fz
  generalize hs2 : ({s1 with rip := pcOf dv e.link (1560 + 6)} : Cpu) = s2 at g2 p2
  have l2 := g2.core.fr.live
  have co2 := g2.core
  have rs2 : ∀ x, s2.regs.get x = f.regs.get x := by intro x; rw [← hs2]; show s1.regs.get x = _; rw [rg1]
  have ms2 : s2.mem = f.mem := by rw [← hs2]; show s1.mem = _; rw [mm1]
  -- 1566: rsi := [SP + 0x48]
  obtain ⟨sf3, v3⟩ := h.rdS co2 0x48 (by omega)
  obtain ⟨s3, p3, g3, rg3, mm3, ff3⟩ := h.piece_adv g2 i1566_l rfl rfl
    (by rw [accessOf_load s2 5 .rsi .rsp 0x48#64]; exact sf3)
    (movLoad_step s2 l2 .rsi .rsp 0x48#64 5) (keepR .rsi (by decide) _ _) rfl
  have l3 := g3.core.fr.live
  have x3 : s3.regs.get .rsi = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [rg3, Regs.get_set_same, v3]; show s2.mem.readSize .q _ = _; rw [ms2]; exact l48
  -- 1571: rax := [rsi + 0x20]
  obtain ⟨sf4, v4⟩ := h.piece_rdN g3 hel x3 32 (by omega)
  obtain ⟨s4, p4, g4, rg4, mm4, ff4⟩ := h.piece_adv g3 i1571_l rfl rfl
    (by rw [accessOf_load s3 4 .rax .rsi 0x20#64]; exact sf4)
    (movLoad_step s3 l3 .rax .rsi 0x20#64 4) (keepR .rax (by decide) _ _) rfl
  have l4 := g4.core.fr.live
  have x4 : s4.regs.get .rax = nv (el m a).memSize := by rw [rg4, Regs.get_set_same]; exact v4
  have co4 := g4.core
  -- 1575: [SP + 0x58] += rax
  obtain ⟨sf5, v5⟩ := h.rdS co4 0x58 (by omega)
  have l58' : lw e s4 0x58 = nv (stp.next + k * (el m a).memSize) := by
    show s4.mem.readSize .q _ = _; rw [mm4, mm3, ms2]; exact l58
  obtain ⟨s5, p5, g5, rg5, ff5, w5, fr5⟩ := h.piece_advS g4 rs i1575_l rfl rfl 0x58 (Or.inr ⟨by omega, by omega⟩)
    (h.rsp_add co4 0x58) (by rw [Acc.addMR s4 5 .rsp .rax 0x58#64]; simp)
    (addMR_step s4 l4 .rsp .rax 0x58#64 5) (df_add _ _ _ _)
  have l5 := g5.core.fr.live
  have co5 := g5.core
  have w5' : lw e s5 0x58 = nv (stp.next + (k + 1) * (el m a).memSize) := by
    rw [w5, v5, l58', x4, ← BitVec.ofNat_add]
    congr 1
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  -- 1580: [SP + 0x50] -= 1
  obtain ⟨sf6, v6⟩ := h.rdS co5 0x50 (by omega)
  have l50' : lw e s5 0x50 = nv (cnt m a - k) := by
    rw [fr5 0x50 (by omega) (Or.inl (by omega))]; show s4.mem.readSize .q _ = _; rw [mm4, mm3, ms2]; exact l50
  obtain ⟨s6, p6, g6, rg6, ff6, w6, fr6⟩ := h.piece_advS g5 rs i1580_l rfl rfl 0x50 (Or.inr ⟨by omega, by omega⟩)
    (h.rsp_add co5 0x50) (by rw [Acc.decM s5 5 .rsp 0x50#64]; simp)
    (decM_step s5 l5 .rsp 0x50#64 5) (df_dec _ _ _)
  have l6 := g6.core.fr.live
  have w6' : lw e s6 0x50 = nv (cnt m a - (k + 1)) := by
    rw [w6, v6, l50']
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  -- 1585: jmp 1491
  obtain ⟨p7, g7⟩ := h.piece_jm g6 i1585_l 1491 (by decide) (by rw [offset_eq]; decide)
  have rs6 : ∀ x, s6.regs.get x = f.regs.get x ∨ x = .rsi ∨ x = .rax := by
    intro x
    by_cases h1 : x = .rsi
    · exact Or.inr (Or.inl h1)
    by_cases h2 : x = .rax
    · exact Or.inr (Or.inr h2)
    left
    rw [rg6, rg5, rg4, Regs.get_set_ne _ _ _ _ (Ne.symm h2), rg3, Regs.get_set_ne _ _ _ _ (Ne.symm h1), rs2]
  have A1 : accessList (observe f [i1557]) = [] := by simp [observe, accessList, accessOf_binRegReg]
  have A2 : accessList (observe s1 [i1560]) = [] := by simp [observe, accessList, accessOf_jcc]
  have A3 : accessList (observe s2 [i1566]) = [⟨false, SP e + 0x48#64, 8⟩] := by simp [observe, accessList, accessOf_load, co2.fr.rsp]
  have A4 : accessList (observe s3 [i1571]) = [⟨false, nv ((D m a).nodeAddr (nd m a).element) + 0x20#64, 8⟩] := by simp [observe, accessList, accessOf_load, x3]
  have A5 : accessList (observe s4 [i1575]) = [⟨false, SP e + 0x58#64, 8⟩, ⟨true, SP e + 0x58#64, 8⟩] := by simp [observe, accessList, Acc.addMR, co4.fr.rsp]
  have A6 : accessList (observe s5 [i1580]) = [⟨false, SP e + 0x50#64, 8⟩, ⟨true, SP e + 0x50#64, 8⟩] := by simp [observe, accessList, Acc.decM, co5.fr.rsp]
  have A7 : accessList (observe s6 [i1585]) = [] := by simp [observe, accessList, accessOf_jmp]
  have front2 := p1.append p2
  have O2 := piece_access_append p1 p2 A1 A2
  have front3 := front2.append p3
  have O3 := piece_access_append front2 p3 O2 A3
  have front4 := front3.append p4
  have O4 := piece_access_append front3 p4 O3 A4
  have front5 := front4.append p5
  have O5 := piece_access_append front4 p5 O4 A5
  have front6 := front5.append p6
  have O6 := piece_access_append front5 p6 O5 A6
  have front7 := front6.append p7
  have O7 := piece_access_append front6 p7 O6 A7
  refine ⟨_, {s6 with rip := pcOf dv e.link 1491}, front7, ⟨g7.core, g7.rip, g7.cur,
    ?_, ?_, ?_, ?_, by omega, pre⟩, rfl, ?_⟩
  · show s6.regs.get .r15 = _
    rcases rs6 .r15 with h1 | h1 | h1
    · rw [h1]; exact r15
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  · show lw e s6 0x48 = _
    rw [fr6 0x48 (by omega) (Or.inl (by omega)), fr5 0x48 (by omega) (Or.inl (by omega))]
    show s4.mem.readSize .q _ = _; rw [mm4, mm3, ms2]; exact l48
  · exact w6'
  · show lw e s6 0x58 = _
    rw [fr6 0x58 (by omega) (Or.inr (by omega))]; exact w5'
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using O7

end Setup

end Ssz.X86_64.ssz_decode_value
