import SszProofs.X86_64.ssz_decode_value.PathEV1

/-! Group (e) on x86-64, label 62: a `List` of variable size elements (offsets 1693 to 1791).

1693 `test %rbp, %rbp`, 1696 `je 1587`, 1698 `cmp $4, %rbp`, 1702 `jb 2091`, 1708 `mov (%r13), %rsi`,
1712 `lea 4(%rsi), %rdx`, 1716 `cmp 0x18(%rbx), %rdx`, 1720 `ja 2035`, 1726 `mov (%rsi), %eax`,
1728 `cmp $4, %rax`, 1732 `jb 2105`, 1738 `test $3, %al`, 1740 `jne 2112`, 1746 `cmp %rbp, %rax`,
1749 `ja 2119`, 1755 `mov %rax, %rdx`, 1758 `shr $2, %rdx`, 1762 `cmp 0x8(%r12), %rdx`,
1767 `ja 2056`, 1773 `mov %rdx, 0x50(%rsp)`, 1778 `add %rsi, %rax`, 1781 `cmp 0x18(%rbx), %rax`,
1785 `ja 2035`, then label 64 (1791).
`Setup.e_list`: the nine outcomes as one disjunction, each with its conditions. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_sub a_sub ne_logic e_logic)

/-- `test $3, %al` then `jne`: the zero flag of a byte test. -/
theorem ev_ne_b (v : Val) (af : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .b v af f) = !decide (v &&& Size.b.mask = 0) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc]
  rw [Bool.eq_iff_iff]; simp

theorem ev_test3 (o : Nat) (ho : o < 2 ^ 64) :
    ((nv o &&& Size.b.mask &&& (0x3#64 &&& Size.b.mask) &&& Size.b.mask) &&& Size.b.mask = 0) ↔ o % 4 = 0 := by
  have e : (nv o &&& Size.b.mask &&& (0x3#64 &&& Size.b.mask) &&& Size.b.mask) &&& Size.b.mask = nv (o % 4) := by
    apply BitVec.eq_of_toNat_eq
    have hm : Size.b.mask.toNat = 255 := rfl
    have h3 : (0x3#64).toNat = 3 := rfl
    simp only [BitVec.toNat_and, toNat_ofNat_lt ho, hm, h3]
    rw [toNat_ofNat_lt (by omega)]
    have a1 : o &&& 255 = o % 256 := Nat.and_two_pow_sub_one_eq_mod o 8
    have a2 : (3 : Nat) &&& 255 = 3 := by decide
    rw [a1, a2]
    have a3 : o % 256 &&& 3 = o % 256 % 4 := Nat.and_two_pow_sub_one_eq_mod (o % 256) 2
    rw [a3, Nat.mod_mod_of_dvd _ (by decide)]
    have a4 : o % 4 &&& 255 = o % 4 := Nat.and_two_pow_sub_one_of_lt_two_pow (show o % 4 < 2 ^ 8 by omega)
    rw [a4, a4]
  rw [e]
  have h4 : o % 4 < 2 ^ 64 := by omega
  rw [← nv_eq_lit h4 (by decide : 0 < 2 ^ 64)]
  exact Iff.rfl

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 16000000 in
theorem e_list {s0 : Cpu} {n : Nat} {st : DState} (g0 : Gd e m a s0 n 1693 st)
    (rs : RegionOffStack e m a) (rbp : s0.regs.get .rbp = nv (scope m a)) (hsp : st.pos = pos m a) :
    (scope m a = 0 ∧ ∃ s, Gd e m a s (n + 2) 1587 st ∧ s.regs = s0.regs) ∨
    (scope m a ≠ 0 ∧ scope m a < 4 ∧ ∃ s, Gd e m a s (n + 4) 2091 st) ∨
    (4 ≤ scope m a ∧ endAddr m a < st.pos + 4 ∧ ∃ s, Gd e m a s (n + 8) 2035 st) ∨
    (4 ≤ scope m a ∧ st.pos + 4 ≤ endAddr m a ∧ u32At m st.pos < 4 ∧ ∃ s, Gd e m a s (n + 11) 2105 st) ∨
    (4 ≤ scope m a ∧ st.pos + 4 ≤ endAddr m a ∧ 4 ≤ u32At m st.pos ∧ u32At m st.pos % 4 ≠ 0 ∧
      ∃ s, Gd e m a s (n + 13) 2112 st) ∨
    (4 ≤ scope m a ∧ st.pos + 4 ≤ endAddr m a ∧ 4 ≤ u32At m st.pos ∧ u32At m st.pos % 4 = 0 ∧
      scope m a < u32At m st.pos ∧ ∃ s, Gd e m a s (n + 15) 2119 st) ∨
    (4 ≤ scope m a ∧ st.pos + 4 ≤ endAddr m a ∧ 4 ≤ u32At m st.pos ∧ u32At m st.pos % 4 = 0 ∧
      u32At m st.pos ≤ scope m a ∧ (nd m a).length < u32At m st.pos / 4 ∧ ∃ s, Gd e m a s (n + 19) 2056 st) ∨
    (4 ≤ scope m a ∧ st.pos + 4 ≤ endAddr m a ∧ 4 ≤ u32At m st.pos ∧ u32At m st.pos % 4 = 0 ∧
      u32At m st.pos ≤ scope m a ∧ u32At m st.pos / 4 ≤ (nd m a).length ∧ endAddr m a < st.pos + u32At m st.pos ∧
      ∃ s, Gd e m a s (n + 23) 2035 st) ∨
    (4 ≤ scope m a ∧ st.pos + 4 ≤ endAddr m a ∧ 4 ≤ u32At m st.pos ∧ u32At m st.pos % 4 = 0 ∧
      u32At m st.pos ≤ scope m a ∧ u32At m st.pos / 4 ≤ (nd m a).length ∧ st.pos + u32At m st.pos ≤ endAddr m a ∧
      ∃ s, Gd e m a s (n + 23) 1791 st ∧ V64 e m a s s0 st (u32At m st.pos / 4)) := by
  have co0 := g0.core
  have l0 := co0.fr.live
  have hsc := sc_lt m a
  have hlen := nd_length_lt m a
  have hi := h.nodeIdx_lt
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hspos : st.pos ≤ endAddr m a := by rw [hsp]; exact (enc_fit h.entry).1
  have hend : endAddr m a ≤ 2 ^ 56 := (enc_fit h.entry).2
  have hpos64 : st.pos < 2 ^ 64 := by omega
  -- 1693: test rbp, rbp
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g0 i1693_l rfl rfl
    (by rw [show accessOf i1693 s0 = _ from accessOf_binRegReg s0 3 .test .q .rbp .rbp]; exact safeAcc_nil _ _)
    (testRR_step s0 l0 .rbp 3) (keepR0 _) (df_logic _ _ _ _)
  have l1 := g1.core.fr.live
  have fz : Cc.e.eval s1.flags = decide (scope m a = 0) := by
    rw [ff1, e_logic, rbp]; simp only [decide_eq_decide]; exact nvz hsc
  by_cases hz0 : scope m a = 0
  · have gj := h.jt g1 i1696_l 1587 (by decide) (by rw [offset_eq]; rfl) (by rw [fz]; simp [hz0])
    exact Or.inl ⟨hz0, _, gj.cast (by omega) rfl, rg1⟩
  have g2 := h.jf g1 i1696_l (by rw [fz]; simp [hz0])
  generalize hs2 : ({s1 with rip := pcOf dv e.link (1696 + 2)} : Cpu) = s2 at g2
  have l2 := g2.core.fr.live
  have rs2 : ∀ x, s2.regs.get x = s0.regs.get x := by intro x; rw [← hs2]; show s1.regs.get x = _; rw [rg1]
  have ms2 : s2.mem = s0.mem := by rw [← hs2]; show s1.mem = _; rw [mm1]
  -- 1698: cmp $4, rbp
  obtain ⟨s3, g3, rg3, mm3, ff3⟩ := h.adv g2 i1698_l rfl rfl
    (by rw [show accessOf i1698 s2 = [] from accessOf_binRegImm s2 4 .cmp .q .rbp 0x4#64]; exact safeAcc_nil _ _)
    (cmpRegImm_step s2 l2 .rbp 0x4#64 4) (keepR0 _) (df_sub _ _ _ _)
  have l3 := g3.core.fr.live
  have fb3 : Cc.b.eval s3.flags = decide (scope m a < 4) := by
    rw [ff3, b_sub, rs2, rbp, toNat_ofNat_lt hsc]
    have : (0x4#64).toNat = 4 := rfl
    rw [this]
  by_cases hlt4 : scope m a < 4
  · have gj := h.jt g3 i1702_l 2091 (by decide) (by rw [offset_eq]; rfl) (by rw [fb3]; simp [hlt4])
    exact Or.inr (Or.inl ⟨hz0, hlt4, _, gj.cast (by omega) rfl⟩)
  have g4 := h.jf g3 i1702_l (by rw [fb3]; simp [hlt4])
  generalize hs4 : ({s3 with rip := pcOf dv e.link (1702 + 6)} : Cpu) = s4 at g4
  have l4 := g4.core.fr.live
  have rs4 : ∀ x, s4.regs.get x = s0.regs.get x := by intro x; rw [← hs4]; show s3.regs.get x = _; rw [rg3, rs2]
  have ms4 : s4.mem = s0.mem := by rw [← hs4]; show s3.mem = _; rw [mm3, ms2]
  -- 1708: rsi := [r13]
  obtain ⟨sf5, v5⟩ := h.rdC0 g4
  obtain ⟨s5, g5, rg5, mm5, ff5⟩ := h.adv g4 i1708_l rfl rfl
    (by rw [accessOf_load s4 4 .rsi .r13 0x0#64]; exact sf5)
    (movLoad_step s4 l4 .rsi .r13 0x0#64 4) (keepR .rsi (by decide) _ _) rfl
  have l5 := g5.core.fr.live
  have x5 : s5.regs.get .rsi = nv st.pos := by rw [rg5, Regs.get_set_same]; exact v5
  -- 1712: rdx := rsi + 4
  obtain ⟨s6, g6, rg6, mm6, ff6⟩ := h.adv g5 i1712_l rfl rfl
    (by have ac : accessOf i1712 s5 = [] := accessOf_lea s5 4 .rdx _
        rw [ac]; exact safeAcc_nil _ _)
    (lea_step s5 l5 .rdx .rsi 0x4#64 4) (keepR .rdx (by decide) _ _) rfl
  have l6 := g6.core.fr.live
  have x6 : s6.regs.get .rdx = nv (st.pos + 4) := by
    rw [rg6, Regs.get_set_same, x5, ← BitVec.ofNat_add]
  have x6s : s6.regs.get .rsi = nv st.pos := by rw [rg6, Regs.get_set_ne _ _ _ _ (by decide)]; exact x5
  -- 1716: cmp rdx, [rbx + 0x18]
  obtain ⟨sf7, v7⟩ := h.rdX g6 0x18 (by omega)
  obtain ⟨s7, g7, rg7, mm7, ff7⟩ := h.adv g6 i1716_l rfl rfl
    (by rw [Acc2.cmpRM s6 4 .rdx .rbx 0x18#64]; exact sf7)
    (cmpRMq_step s6 l6 .rdx .rbx 0x18#64 4) (keepR0 _) (df_sub _ _ _ _)
  have l7 := g7.core.fr.live
  have fa7 : Cc.a.eval s7.flags = decide (endAddr m a < st.pos + 4) := by
    have v7' : s6.mem.readSize .q (s6.regs.get .rbx + 0x18#64) = nv (endAddr m a) := v7
    rw [ff7, a_sub, x6, v7', toNat_ofNat_lt (show endAddr m a < 2 ^ 64 by omega),
      toNat_ofNat_lt (show st.pos + 4 < 2 ^ 64 by omega)]
  by_cases hle1 : endAddr m a < st.pos + 4
  · have gj := h.jt g7 i1720_l 2035 (by decide) (by rw [offset_eq]; rfl) (by rw [fa7]; simp [hle1])
    exact Or.inr (Or.inr (Or.inl ⟨by omega, hle1, _, gj.cast (by omega) rfl⟩))
  have g8 := h.jf g7 i1720_l (by rw [fa7]; simp [hle1])
  generalize hs8 : ({s7 with rip := pcOf dv e.link (1720 + 6)} : Cpu) = s8 at g8
  have l8 := g8.core.fr.live
  have rs8 : ∀ x, s8.regs.get x = s7.regs.get x := by intro x; rw [← hs8]
  have x8s : s8.regs.get .rsi = nv st.pos := by rw [rs8, rg7]; exact x6s
  -- 1726: eax := [rsi] (32 bits)
  have hx : pos m a ≤ st.pos ∧ st.pos + 4 ≤ endAddr m a := ⟨by omega, by omega⟩
  have rd := h.ev_rd32 g8.cur hx (A := s8.regs.get .rsi + 0x0#64) (by rw [x8s, BitVec.add_zero])
  obtain ⟨s9, g9, rg9, mm9, ff9⟩ := h.adv g8 i1726_l rfl rfl
    (by rw [Acc2.ld32 s8 2 .rax .rsi 0x0#64]; exact rd.1)
    (ld32_step s8 l8 .rax .rsi 0x0#64 2) (keepR .rax (by decide) _ _) rfl
  have l9 := g9.core.fr.live
  have hu32 := ev_u32_lt m st.pos
  have hu : u32At m st.pos < 2 ^ 64 := by omega
  have x9 : s9.regs.get .rax = nv (u32At m st.pos) := by rw [rg9, Regs.get_set_same]; exact rd.2
  have x9s : s9.regs.get .rsi = nv st.pos := by rw [rg9, Regs.get_set_ne _ _ _ _ (by decide)]; exact x8s
  -- 1728: cmp $4, rax
  obtain ⟨s10, g10, rg10, mm10, ff10⟩ := h.adv g9 i1728_l rfl rfl
    (by rw [show accessOf i1728 s9 = [] from accessOf_binRegImm s9 4 .cmp .q .rax 0x4#64]; exact safeAcc_nil _ _)
    (cmpRegImm_step s9 l9 .rax 0x4#64 4) (keepR0 _) (df_sub _ _ _ _)
  have l10 := g10.core.fr.live
  have fb10 : Cc.b.eval s10.flags = decide (u32At m st.pos < 4) := by
    rw [ff10, b_sub, x9, toNat_ofNat_lt hu]
    have : (0x4#64).toNat = 4 := rfl
    rw [this]
  by_cases hlt : u32At m st.pos < 4
  · have gj := h.jt g10 i1732_l 2105 (by decide) (by rw [offset_eq]; rfl) (by rw [fb10]; simp [hlt])
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hlt, _, gj.cast (by omega) rfl⟩)))
  have g11 := h.jf g10 i1732_l (by rw [fb10]; simp [hlt])
  generalize hs11 : ({s10 with rip := pcOf dv e.link (1732 + 6)} : Cpu) = s11 at g11
  have l11 := g11.core.fr.live
  have rs11 : ∀ x, s11.regs.get x = s9.regs.get x := by intro x; rw [← hs11]; show s10.regs.get x = _; rw [rg10]
  -- 1738: test $3, %al
  obtain ⟨s12, g12, rg12, mm12, ff12⟩ := h.adv g11 i1738_l rfl rfl
    (by rw [Acc2.testBI s11 2 0x3#64]; exact safeAcc_nil _ _)
    (testBI_step s11 l11 2 0x3#64) (keepR0 _) (df_logic _ _ _ _)
  have l12 := g12.core.fr.live
  have fn12 : Cc.ne.eval s12.flags = !decide (u32At m st.pos % 4 = 0) := by
    rw [ff12, ev_ne_b, rs11, x9]
    exact congrArg (fun b => !b) (decide_eq_decide.mpr (ev_test3 (u32At m st.pos) hu))
  by_cases hm4 : u32At m st.pos % 4 = 0
  swap
  · have gj := h.jt g12 i1740_l 2112 (by decide) (by rw [offset_eq]; rfl) (by rw [fn12]; simp [hm4])
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, hm4, _, gj.cast (by omega) rfl⟩))))
  have g13 := h.jf g12 i1740_l (by rw [fn12]; simp [hm4])
  generalize hs13 : ({s12 with rip := pcOf dv e.link (1740 + 6)} : Cpu) = s13 at g13
  have l13 := g13.core.fr.live
  have rs13 : ∀ x, s13.regs.get x = s9.regs.get x := by
    intro x; rw [← hs13]; show s12.regs.get x = _; rw [rg12, rs11]
  -- 1746: cmp rax, rbp
  have x13r : s13.regs.get .rax = nv (u32At m st.pos) := by rw [rs13]; exact x9
  have x13b : s13.regs.get .rbp = nv (scope m a) := by
    rw [rs13, rg9, Regs.get_set_ne _ _ _ _ (by decide), rs8, rg7, rg6, Regs.get_set_ne _ _ _ _ (by decide), rg5,
      Regs.get_set_ne _ _ _ _ (by decide), rs4]; exact rbp
  obtain ⟨s14, g14, rg14, mm14, ff14⟩ := h.adv g13 i1746_l rfl rfl
    (by rw [show accessOf i1746 s13 = [] from accessOf_binRegReg s13 3 .cmp .q .rax .rbp]; exact safeAcc_nil _ _)
    (cmpRegReg_step s13 l13 .rax .rbp 3) (keepR0 _) (df_sub _ _ _ _)
  have l14 := g14.core.fr.live
  have fa14 : Cc.a.eval s14.flags = decide (scope m a < u32At m st.pos) := by
    rw [ff14, a_sub, x13r, x13b, toNat_ofNat_lt hu, toNat_ofNat_lt hsc]
  by_cases hsco : scope m a < u32At m st.pos
  · have gj := h.jt g14 i1749_l 2119 (by decide) (by rw [offset_eq]; rfl) (by rw [fa14]; simp [hsco])
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, hm4, hsco, _,
      gj.cast (by omega) rfl⟩)))))
  have g15 := h.jf g14 i1749_l (by rw [fa14]; simp [hsco])
  generalize hs15 : ({s14 with rip := pcOf dv e.link (1749 + 6)} : Cpu) = s15 at g15
  have l15 := g15.core.fr.live
  have rs15 : ∀ x, s15.regs.get x = s13.regs.get x := by
    intro x; rw [← hs15]; show s14.regs.get x = _; rw [rg14]
  have x15 : s15.regs.get .rax = nv (u32At m st.pos) := by rw [rs15]; exact x13r
  -- 1755: rdx := rax
  obtain ⟨s16, g16, rg16, mm16, ff16⟩ := h.adv g15 i1755_l rfl rfl
    (by rw [accessOf_movReg s15 3 .rdx .rax]; exact safeAcc_nil _ _)
    (movReg_step s15 l15 .rdx .rax 3) (keepR .rdx (by decide) _ _) rfl
  have l16 := g16.core.fr.live
  have x16 : s16.regs.get .rdx = nv (u32At m st.pos) := by rw [rg16, Regs.get_set_same, x15]
  -- 1758: shr $2, rdx
  obtain ⟨s17, g17, rg17, mm17, ff17⟩ := h.adv g16 i1758_l rfl rfl
    (by rw [show accessOf i1758 s16 = [] from by
          simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]]
        exact safeAcc_nil _ _)
    (Ssz.X86_64.ssz_get_generalized_index.shrI_step s16 l16 .rdx 0x02#8 4 (by decide)) (keepR .rdx (by decide) _ _)
    (df_shift _ _ _ _ _ _ _ _ _)
  have l17 := g17.core.fr.live
  have x17 : s17.regs.get .rdx = nv (u32At m st.pos / 4) := by
    rw [rg17, Regs.get_set_same, x16]; exact shr2 hu
  -- 1762: cmp rdx, [r12 + 8]
  obtain ⟨sf18, v18⟩ := h.rdN g17 hi (h.selfN g17.core) 8 (by omega)
  obtain ⟨s18, g18, rg18, mm18, ff18⟩ := h.adv g17 i1762_l rfl rfl
    (by rw [Acc2.cmpRM s17 5 .rdx .r12 0x8#64]; exact sf18)
    (cmpRMq_step s17 l17 .rdx .r12 0x8#64 5) (keepR0 _) (df_sub _ _ _ _)
  have l18 := g18.core.fr.live
  have fa18 : Cc.a.eval s18.flags = decide ((nd m a).length < u32At m st.pos / 4) := by
    rw [ff18, a_sub, x17, v18, toNat_ofNat_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hu)]
    show decide ((nv (nd m a).length).toNat < _) = _
    rw [toNat_ofNat_lt hlen]
  by_cases hlim : (nd m a).length < u32At m st.pos / 4
  · have gj := h.jt g18 i1767_l 2056 (by decide) (by rw [offset_eq]; rfl) (by rw [fa18]; simp [hlim])
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, hm4, by omega,
      hlim, _, gj.cast (by omega) rfl⟩))))))
  have g19 := h.jf g18 i1767_l (by rw [fa18]; simp [hlim])
  generalize hs19 : ({s18 with rip := pcOf dv e.link (1767 + 6)} : Cpu) = s19 at g19
  have l19 := g19.core.fr.live
  have rs19 : ∀ x, s19.regs.get x = s18.regs.get x := by intro x; rw [← hs19]
  have x19 : s19.regs.get .rdx = nv (u32At m st.pos / 4) := by rw [rs19, rg18]; exact x17
  -- 1773: [SP + 0x50] := rdx
  obtain ⟨s20, g20, rg20, ff20, w20, fr20⟩ := h.advS g19 rs i1773_l rfl rfl 0x50 (Or.inr ⟨by omega, by omega⟩)
    (h.rsp_add g19.core 0x50) (by rw [accessOf_store s19 5 .rsp .rdx 0x50#64]; simp)
    (movStore_step s19 l19 .rdx .rsp 0x50#64 5) rfl
  have l20 := g20.core.fr.live
  have x20r : s20.regs.get .rax = nv (u32At m st.pos) := by
    rw [rg20, rs19, rg18, rg17, Regs.get_set_ne _ _ _ _ (by decide), rg16, Regs.get_set_ne _ _ _ _ (by decide), rs15]
    exact x13r
  have x20s : s20.regs.get .rsi = nv st.pos := by
    rw [rg20, rs19, rg18, rg17, Regs.get_set_ne _ _ _ _ (by decide), rg16, Regs.get_set_ne _ _ _ _ (by decide), rs15,
      rs13, x9s]
  -- 1778: add rsi, rax  (rax := rax + rsi)
  obtain ⟨s21, g21, rg21, mm21, ff21⟩ := h.adv g20 i1778_l rfl rfl
    (by rw [show accessOf i1778 s20 = [] from accessOf_binRegReg s20 3 .add .q .rax .rsi]; exact safeAcc_nil _ _)
    (Ssz.X86_64.ssz_get_generalized_index.addRR_step s20 l20 .rax .rsi 3) (keepR .rax (by decide) _ _) (df_add _ _ _ _)
  have l21 := g21.core.fr.live
  have x21 : s21.regs.get .rax = nv (u32At m st.pos + st.pos) := by
    rw [rg21, Regs.get_set_same, x20r, x20s, ← BitVec.ofNat_add]
  have hsum : u32At m st.pos + st.pos < 2 ^ 64 := by omega
  -- 1781: cmp rax, [rbx + 0x18]
  obtain ⟨sf22, v22⟩ := h.rdX g21 0x18 (by omega)
  obtain ⟨s22, g22, rg22, mm22, ff22⟩ := h.adv g21 i1781_l rfl rfl
    (by rw [Acc2.cmpRM s21 4 .rax .rbx 0x18#64]; exact sf22)
    (cmpRMq_step s21 l21 .rax .rbx 0x18#64 4) (keepR0 _) (df_sub _ _ _ _)
  have l22 := g22.core.fr.live
  have fa22 : Cc.a.eval s22.flags = decide (endAddr m a < st.pos + u32At m st.pos) := by
    have v22' : s21.mem.readSize .q (s21.regs.get .rbx + 0x18#64) = nv (endAddr m a) := v22
    rw [ff22, a_sub, x21, v22', toNat_ofNat_lt (show endAddr m a < 2 ^ 64 by omega), toNat_ofNat_lt hsum,
      Nat.add_comm (u32At m st.pos) st.pos]
  by_cases hle2 : endAddr m a < st.pos + u32At m st.pos
  · have gj := h.jt g22 i1785_l 2035 (by decide) (by rw [offset_eq]; rfl) (by rw [fa22]; simp [hle2])
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, hm4,
      by omega, by omega, hle2, _, gj.cast (by omega) rfl⟩)))))))
  have g23 := h.jf g22 i1785_l (by rw [fa22]; simp [hle2])
  have ms19 : s19.mem = s0.mem := by
    have e19 : s19.mem = s18.mem := by rw [← hs19]
    have e15 : s15.mem = s14.mem := by rw [← hs15]
    have e13 : s13.mem = s12.mem := by rw [← hs13]
    have e11 : s11.mem = s10.mem := by rw [← hs11]
    have e8 : s8.mem = s7.mem := by rw [← hs8]
    rw [e19, mm18, mm17, mm16, e15, mm14, e13, mm12, e11, mm10, mm9, e8, mm7, mm6, mm5, ms4]
  have V : ∀ s', s'.regs = s22.regs → s'.mem = s22.mem → V64 e m a s' s0 st (u32At m st.pos / 4) := by
    intro s' hr hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr, rg22, rg21, Regs.get_set_ne _ _ _ _ (by decide)]; exact x20s
    · intro x h1 h2 h3 h4
      rw [hr, rg22, rg21, Regs.get_set_ne _ _ _ _ h1.symm, rg20, rs19, rg18, rg17, Regs.get_set_ne _ _ _ _ h3.symm, rg16,
        Regs.get_set_ne _ _ _ _ h3.symm, rs15, rs13, rg9, Regs.get_set_ne _ _ _ _ h1.symm, rs8, rg7, rg6,
        Regs.get_set_ne _ _ _ _ h3.symm, rg5, Regs.get_set_ne _ _ _ _ h4.symm, rs4]
    · have : lw e s' 0x50 = lw e s20 0x50 := by unfold lw; rw [hm, mm22, mm21]
      rw [this, w20, x19]
    · intro c hc1 hc2
      calc lw e s' c = lw e s20 c := by unfold lw; rw [hm, mm22, mm21]
        _ = lw e s19 c := fr20 c hc1 (by omega)
        _ = lw e s0 c := by unfold lw; rw [ms19]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, hm4,
    by omega, by omega, by omega, _, g23.cast (by omega) rfl, V _ rfl rfl⟩)))))))

end Setup

end Ssz.X86_64.ssz_decode_value
