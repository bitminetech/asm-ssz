import SszProofs.X86_64.ssz_decode_value.PathEV1

/-! Group (e) on x86-64, label 60 for a `Vector` of variable size elements, the full branch
(offsets 1619 to 1691): `Setup.e_vecF`. See PathEV1. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_sub a_sub ne_logic e_logic)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 16000000 in
theorem e_vecF {s0 : Cpu} {n : Nat} {st : DState} (g0 : Gd e m a s0 n 1619 st)
    (rs : RegionOffStack e m a) (hv : (nd m a).kind = kindVector)
    (rbp : s0.regs.get .rbp = nv (scope m a)) (hsp : st.pos = pos m a) :
    (scope m a / 4 < (nd m a).length → ∃ s, Gd e m a s (n + 9) 2091 st) ∧
    (¬scope m a / 4 < (nd m a).length → endAddr m a - st.pos < 4 * (nd m a).length →
      ∃ s, Gd e m a s (n + 15) 2035 st) ∧
    (¬scope m a / 4 < (nd m a).length → ¬endAddr m a - st.pos < 4 * (nd m a).length →
      u32At m st.pos ≠ 4 * (nd m a).length → ∃ s, Gd e m a s (n + 18) 2098 st) ∧
    (¬scope m a / 4 < (nd m a).length → ¬endAddr m a - st.pos < 4 * (nd m a).length →
      u32At m st.pos = 4 * (nd m a).length →
      ∃ s, Gd e m a s (n + 19) 1791 st ∧ V64 e m a s s0 st (nd m a).length) := by
  have co0 := g0.core
  have l0 := co0.fr.live
  have hsc := sc_lt m a
  have hlen := nd_length_lt m a
  have hi := h.nodeIdx_lt
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  -- 1619: rcx := [SP + 0x40]
  obtain ⟨sf1, v1⟩ := h.rdS co0 0x40 (by omega)
  have k40 : lw e s0 0x40 = nv (nd m a).kind := by
    have := co0.kind; rwa [show SP e + (0x40 : Val) = nv (rE e - 168 + 0x40) from h.sp_add 0x40] at this
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g0 i1619_l rfl rfl
    (by rw [accessOf_load s0 5 .rcx .rsp 0x40#64]; exact sf1)
    (movLoad_step s0 l0 .rcx .rsp 0x40#64 5) (keepR .rcx (by decide) _ _) rfl
  have l1 := g1.core.fr.live
  have x1 : s1.regs.get .rcx = nv (nd m a).kind := by rw [rg1, Regs.get_set_same, v1, k40]
  -- 1624: cmp $7, %rcx
  obtain ⟨s2, g2, rg2, mm2, ff2⟩ := h.adv g1 i1624_l rfl rfl
    (by rw [show accessOf i1624 s1 = [] from accessOf_binRegImm s1 4 .cmp .q .rcx 0x7#64]; exact safeAcc_nil _ _)
    (cmpRegImm_step s1 l1 .rcx 0x7#64 4) (keepR0 _) (df_sub _ _ _ _)
  have l2 := g2.core.fr.live
  have fne : Cc.ne.eval s2.flags = false := by
    rw [ff2, ne_sub]
    show (!decide (s1.regs.get .rcx = 0x7#64)) = false
    rw [x1, hv]; decide
  have g3 := h.jf g2 i1628_l fne
  generalize hs3 : ({s2 with rip := pcOf dv e.link (1628 + 2)} : Cpu) = s3 at g3
  have l3 := g3.core.fr.live
  have rs3 : ∀ x, s3.regs.get x = s0.regs.get x ∨ x = .rcx := by
    intro x
    by_cases hx : x = .rcx
    · exact Or.inr hx
    left; rw [← hs3]; show s2.regs.get x = _
    rw [rg2, rg1, Regs.get_set_ne _ _ _ _ (Ne.symm hx)]
  have ms3 : s3.mem = s0.mem := by rw [← hs3]; show s2.mem = _; rw [mm2, mm1]
  -- 1630: rax := [r12 + 8]
  obtain ⟨sf4, v4⟩ := h.rdN g3 hi (h.selfN g3.core) 8 (by omega)
  obtain ⟨s4, g4, rg4, mm4, ff4⟩ := h.adv g3 i1630_l rfl rfl
    (by rw [accessOf_load s3 5 .rax .r12 0x8#64]; exact sf4)
    (movLoad_step s3 l3 .rax .r12 0x8#64 5) (keepR .rax (by decide) _ _) rfl
  have l4 := g4.core.fr.live
  have co4 := g4.core
  have x4 : s4.regs.get .rax = nv (nd m a).length := by rw [rg4, Regs.get_set_same]; exact v4
  -- 1635: [SP + 0x50] := rax
  obtain ⟨s5, g5, rg5, ff5, w5, fr5⟩ := h.advS g4 rs i1635_l rfl rfl 0x50 (Or.inr ⟨by omega, by omega⟩)
    (h.rsp_add co4 0x50) (by rw [accessOf_store s4 5 .rsp .rax 0x50#64]; simp)
    (movStore_step s4 l4 .rax .rsp 0x50#64 5) rfl
  have l5 := g5.core.fr.live
  -- 1640: rdx := rbp
  obtain ⟨s6, g6, rg6, mm6, ff6⟩ := h.adv g5 i1640_l rfl rfl
    (by rw [accessOf_movReg s5 3 .rdx .rbp]; exact safeAcc_nil _ _)
    (movReg_step s5 l5 .rdx .rbp 3) (keepR .rdx (by decide) _ _) rfl
  have l6 := g6.core.fr.live
  have x6 : s6.regs.get .rdx = nv (scope m a) := by
    rw [rg6, Regs.get_set_same, rg5, rg4, Regs.get_set_ne _ _ _ _ (by decide)]
    rcases rs3 .rbp with h' | h'
    · rw [h']; exact rbp
    · exact absurd h' (by decide)
  -- 1643: shr $2, %rdx
  obtain ⟨s7, g7, rg7, mm7, ff7⟩ := h.adv g6 i1643_l rfl rfl
    (by rw [show accessOf i1643 s6 = [] from by
          simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]]
        exact safeAcc_nil _ _)
    (Ssz.X86_64.ssz_get_generalized_index.shrI_step s6 l6 .rdx 0x02#8 4 (by decide)) (keepR .rdx (by decide) _ _)
    (df_shift _ _ _ _ _ _ _ _ _)
  have l7 := g7.core.fr.live
  have x7 : s7.regs.get .rdx = nv (scope m a / 4) := by
    rw [rg7, Regs.get_set_same, x6]; exact shr2 hsc
  have x7a : s7.regs.get .rax = nv (nd m a).length := by
    rw [rg7, Regs.get_set_ne _ _ _ _ (by decide), rg6, Regs.get_set_ne _ _ _ _ (by decide), rg5]; exact x4
  -- 1647: cmp %rax, %rdx
  obtain ⟨s8, g8, rg8, mm8, ff8⟩ := h.adv g7 i1647_l rfl rfl
    (by rw [show accessOf i1647 s7 = [] from accessOf_binRegReg s7 3 .cmp .q .rdx .rax]; exact safeAcc_nil _ _)
    (cmpRegReg_step s7 l7 .rdx .rax 3) (keepR0 _) (df_sub _ _ _ _)
  have l8 := g8.core.fr.live
  have fb : Cc.b.eval s8.flags = decide (scope m a / 4 < (nd m a).length) := by
    rw [ff8, b_sub, x7, x7a, toNat_ofNat_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hsc), toNat_ofNat_lt hlen]
  have hspos : st.pos ≤ endAddr m a := by rw [hsp]; exact (enc_fit h.entry).1
  have hne0 : (nd m a).length ≠ 0 :=
    (Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a h.entry []).2.2 _ hi _
      (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hi) hv
  by_cases hlt : scope m a / 4 < (nd m a).length
  · have gj := h.jt g8 i1650_l 2091 (by decide) (by rw [offset_eq]; rfl) (by rw [fb]; simp [hlt])
    exact ⟨fun _ => ⟨_, gj.cast (by omega) rfl⟩, fun hn => absurd hlt hn, fun hn => absurd hlt hn,
      fun hn => absurd hlt hn⟩
  have gf := h.jf g8 i1650_l (by rw [fb]; simp [hlt])
  generalize hs9 : ({s8 with rip := pcOf dv e.link (1650 + 6)} : Cpu) = s9 at gf
  have l9 := gf.core.fr.live
  have h4 : 4 * (nd m a).length < 2 ^ 64 := by omega
  have rs9 : ∀ x, s9.regs.get x = s8.regs.get x := by intro x; rw [← hs9]
  have x9 : s9.regs.get .rax = nv (nd m a).length := by rw [rs9, rg8]; exact x7a
  -- 1656: shl $2, %rax
  obtain ⟨s10, g10, rg10, mm10, ff10⟩ := h.adv gf i1656_l rfl rfl
    (by rw [show accessOf i1656 s9 = [] from by
          simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]]
        exact safeAcc_nil _ _)
    (Ssz.X86_64.ssz_get_generalized_index.shlI_step s9 l9 .rax 0x02#8 4 (by decide)) (keepR .rax (by decide) _ _)
    (df_shift _ _ _ _ _ _ _ _ _)
  have l10 := g10.core.fr.live
  have x10 : s10.regs.get .rax = nv (4 * (nd m a).length) := by
    rw [rg10, Regs.get_set_same, x9]; exact shl2 h4
  -- 1660: rsi := [r13]
  obtain ⟨sf11, v11⟩ := h.rdC0 g10
  obtain ⟨s11, g11, rg11, mm11, ff11⟩ := h.adv g10 i1660_l rfl rfl
    (by rw [accessOf_load s10 4 .rsi .r13 0x0#64]; exact sf11)
    (movLoad_step s10 l10 .rsi .r13 0x0#64 4) (keepR .rsi (by decide) _ _) rfl
  have l11 := g11.core.fr.live
  have x11 : s11.regs.get .rsi = nv st.pos := by rw [rg11, Regs.get_set_same]; exact v11
  -- 1664: rdx := [rbx + 0x18]
  obtain ⟨sf12, v12⟩ := h.rdX g11 0x18 (by omega)
  obtain ⟨s12, g12, rg12, mm12, ff12⟩ := h.adv g11 i1664_l rfl rfl
    (by rw [accessOf_load s11 4 .rdx .rbx 0x18#64]; exact sf12)
    (movLoad_step s11 l11 .rdx .rbx 0x18#64 4) (keepR .rdx (by decide) _ _) rfl
  have l12 := g12.core.fr.live
  have x12 : s12.regs.get .rdx = nv (endAddr m a) := by rw [rg12, Regs.get_set_same]; exact v12
  have x12s : s12.regs.get .rsi = nv st.pos := by rw [rg12, Regs.get_set_ne _ _ _ _ (by decide)]; exact x11
  have hend : endAddr m a < 2 ^ 64 := by have := (enc_fit h.entry).2; omega
  -- 1668: sub %rsi, %rdx
  obtain ⟨s13, g13, rg13, mm13, ff13⟩ := h.adv g12 i1668_l rfl rfl
    (by rw [show accessOf i1668 s12 = [] from accessOf_binRegReg s12 3 .sub .q .rdx .rsi]; exact safeAcc_nil _ _)
    (subRR_step s12 l12 .rdx .rsi 3) (keepR .rdx (by decide) _ _) (df_sub _ _ _ _)
  have l13 := g13.core.fr.live
  have x13 : s13.regs.get .rdx = nv (endAddr m a - st.pos) := by
    rw [rg13, Regs.get_set_same, x12, x12s]; exact nv_sub hspos hend
  have x13a : s13.regs.get .rax = nv (4 * (nd m a).length) := by
    rw [rg13, Regs.get_set_ne _ _ _ _ (by decide), rg12, Regs.get_set_ne _ _ _ _ (by decide), rg11,
      Regs.get_set_ne _ _ _ _ (by decide)]; exact x10
  have x13s : s13.regs.get .rsi = nv st.pos := by
    rw [rg13, Regs.get_set_ne _ _ _ _ (by decide)]; exact x12s
  -- 1671: cmp %rax, %rdx
  obtain ⟨s14, g14, rg14, mm14, ff14⟩ := h.adv g13 i1671_l rfl rfl
    (by rw [show accessOf i1671 s13 = [] from accessOf_binRegReg s13 3 .cmp .q .rdx .rax]; exact safeAcc_nil _ _)
    (cmpRegReg_step s13 l13 .rdx .rax 3) (keepR0 _) (df_sub _ _ _ _)
  have fb2 : Cc.b.eval s14.flags = decide (endAddr m a - st.pos < 4 * (nd m a).length) := by
    rw [ff14, b_sub, x13, x13a, toNat_ofNat_lt (by omega), toNat_ofNat_lt h4]
  by_cases hb2 : endAddr m a - st.pos < 4 * (nd m a).length
  · have gj := h.jt g14 i1674_l 2035 (by decide) (by rw [offset_eq]; rfl) (by rw [fb2]; simp [hb2])
    exact ⟨fun hn => absurd hn hlt, fun _ _ => ⟨_, gj.cast (by omega) rfl⟩, fun _ hn => absurd hb2 hn,
      fun _ hn => absurd hb2 hn⟩
  have g15 := h.jf g14 i1674_l (by rw [fb2]; simp [hb2])
  generalize hs15 : ({s14 with rip := pcOf dv e.link (1674 + 6)} : Cpu) = s15 at g15
  have l15 := g15.core.fr.live
  have rs15 : ∀ x, s15.regs.get x = s14.regs.get x := by intro x; rw [← hs15]
  have x15s : s15.regs.get .rsi = nv st.pos := by rw [rs15, rg14]; exact x13s
  -- 1680: rdx := [rsi] (32 bits)
  have hx : pos m a ≤ st.pos ∧ st.pos + 4 ≤ endAddr m a := ⟨by omega, by omega⟩
  have rd := h.ev_rd32 g15.cur hx (A := s15.regs.get .rsi + 0x0#64) (by rw [x15s, BitVec.add_zero])
  obtain ⟨s16, g16, rg16, mm16, ff16⟩ := h.adv g15 i1680_l rfl rfl
    (by rw [Acc2.ld32 s15 2 .rdx .rsi 0x0#64]; exact rd.1)
    (ld32_step s15 l15 .rdx .rsi 0x0#64 2) (keepR .rdx (by decide) _ _) rfl
  have l16 := g16.core.fr.live
  have x16 : s16.regs.get .rdx = nv (u32At m st.pos) := by rw [rg16, Regs.get_set_same]; exact rd.2
  have x16a : s16.regs.get .rax = nv (4 * (nd m a).length) := by
    rw [rg16, Regs.get_set_ne _ _ _ _ (by decide), rs15, rg14]; exact x13a
  -- 1682: cmp %rax, %rdx
  obtain ⟨s17, g17, rg17, mm17, ff17⟩ := h.adv g16 i1682_l rfl rfl
    (by rw [show accessOf i1682 s16 = [] from accessOf_binRegReg s16 3 .cmp .q .rdx .rax]; exact safeAcc_nil _ _)
    (cmpRegReg_step s16 l16 .rdx .rax 3) (keepR0 _) (df_sub _ _ _ _)
  have l17 := g17.core.fr.live
  have hu : u32At m st.pos < 2 ^ 64 := by have := ev_u32_lt m st.pos; omega
  by_cases hq : u32At m st.pos = 4 * (nd m a).length
  · have fne : Cc.ne.eval s17.flags = false := by
      rw [ff17, ne_sub, x16, x16a]
      have : nv (u32At m st.pos) = nv (4 * (nd m a).length) := by rw [hq]
      rw [this]; simp
    have g18 := h.jf g17 i1685_l fne
    have g19 := h.jm g18 i1691_l 1791 (by decide) (by rw [offset_eq]; rfl)
    have ms : s17.mem = s5.mem := by
      have e15 : s15.mem = s14.mem := by rw [← hs15]
      have e9 : s9.mem = s8.mem := by rw [← hs9]
      rw [mm17, mm16, e15, mm14, mm13, mm12, mm11, mm10, e9, mm8, mm7, mm6]
    have V : ∀ s', s'.regs = s17.regs → s'.mem = s17.mem → V64 e m a s' s0 st (nd m a).length := by
      intro s' hr hm
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hr, rg17, rg16, Regs.get_set_ne _ _ _ _ (by decide)]; exact x15s
      · intro x h1 h2 h3 h4
        rw [hr, rg17, rg16, Regs.get_set_ne _ _ _ _ h3.symm, rs15, rg14, rg13, Regs.get_set_ne _ _ _ _ h3.symm, rg12,
          Regs.get_set_ne _ _ _ _ h3.symm, rg11, Regs.get_set_ne _ _ _ _ h4.symm, rg10, Regs.get_set_ne _ _ _ _ h1.symm, rs9, rg8,
          rg7, Regs.get_set_ne _ _ _ _ h3.symm, rg6, Regs.get_set_ne _ _ _ _ h3.symm, rg5, rg4,
          Regs.get_set_ne _ _ _ _ h1.symm]
        rcases rs3 x with h' | h'
        · exact h'
        · exact absurd h' h2
      · have : lw e s' 0x50 = lw e s5 0x50 := by unfold lw; rw [hm, ms]
        rw [this, w5]; exact x4
      · intro c hc1 hc2
        have := fr5 c hc1 (by omega)
        calc lw e s' c = lw e s5 c := by unfold lw; rw [hm, ms]
          _ = lw e s4 c := this
          _ = lw e s0 c := by unfold lw; rw [mm4, ms3]
    exact ⟨fun hn => absurd hn hlt, fun _ hn => absurd hn hb2, fun _ _ hn => absurd hq hn,
      fun _ _ _ => ⟨_, g19.cast (by omega) rfl, V _ rfl rfl⟩⟩
  · have fne : Cc.ne.eval s17.flags = true := by
      rw [ff17, ne_sub, x16, x16a]
      have : ¬ nv (u32At m st.pos) = nv (4 * (nd m a).length) := fun h' => hq ((ev_nv_eq hu h4).mp h')
      simp [this]
    have gj := h.jt g17 i1685_l 2098 (by decide) (by rw [offset_eq]; rfl) fne
    exact ⟨fun hn => absurd hn hlt, fun _ hn => absurd hn hb2, fun _ _ _ => ⟨_, gj.cast (by omega) rfl⟩,
      fun _ _ hn => absurd hn hq⟩

end Setup

end Ssz.X86_64.ssz_decode_value
