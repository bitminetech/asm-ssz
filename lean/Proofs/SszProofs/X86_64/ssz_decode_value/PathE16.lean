import SszProofs.X86_64.ssz_decode_value.PathE15

/-! Group (e) on x86-64, label 60 for a `Vector` of variable size elements (offsets 1619 to 1691).

1619 `mov 0x40(%rsp), %rcx` (the kind), 1624 `cmp $7, %rcx`, 1628 `jne 1693` (a list: label 62), 1630
`mov 0x8(%r12), %rax` (the length), 1635 `mov %rax, 0x50(%rsp)`, 1640 `mov %rbp, %rdx`, 1643 `shr $2, %rdx`,
1647 `cmp %rax, %rdx`, 1650 `jb 2091` (`SCOPE_TOO_SMALL`), 1656 `shl $2, %rax`, 1660 `mov (%r13), %rsi`,
1664 `mov 0x18(%rbx), %rdx`, 1668 `sub %rsi, %rdx`, 1671 `cmp %rax, %rdx`, 1674 `jb 2035` (`TRUNCATED`), 1680
`mov (%rsi), %edx`, 1682 `cmp %rax, %rdx`, 1685 `jne 2098` (`FIRST_OFFSET`), 1691 `jmp 1791`.
`Setup.e_vec`: PROVED: the outcomes at 2091 (`SCOPE_TOO_SMALL`) and 2035 (`TRUNCATED`) as states.
NOT YET: the outcomes at 2098 (`FIRST_OFFSET`, after the 32-bit load at 1680) and at 1791 (label 64). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_sub a_sub ne_logic e_logic)

theorem shl2 {x : Nat} (h : 4 * x < 2 ^ 64) : nv x <<< 2 = nv (4 * x) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : x < 2 ^ 64 := by omega
  have h2 : x * 2 ^ 2 = 4 * x := by omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h1, h2]

theorem shr2 {x : Nat} (hx : x < 2 ^ 64) : nv x >>> 2 = nv (x / 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (show x / 4 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]

theorem nv_sub {x y : Nat} (hy : y ≤ x) (hx : x < 2 ^ 64) : nv x - nv y = nv (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt hx, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

/-- The entry gives `pos ≤ end ≤ 2^56`. -/
theorem enc_fit {m : Bytes} {a : Args} (he : entry m a) : pos m a ≤ endAddr m a ∧ endAddr m a ≤ 2 ^ 56 := by
  obtain ⟨_, _, _, _, _, _, hpe, _, _, _, _, _, _, _, _, he56, _⟩ := he
  exact ⟨hpe, he56⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
theorem e_vec {s0 : Cpu} {n : Nat} {st : DState} (g0 : Gd e m a s0 n 1619 st)
    (rs : RegionOffStack e m a) (hv : (nd m a).kind = kindVector)
    (rbp : s0.regs.get .rbp = nv (scope m a)) (hspos : st.pos ≤ endAddr m a) :
    (scope m a / 4 < (nd m a).length → ∃ s, Gd e m a s (n + 9) 2091 st) ∧
    (¬scope m a / 4 < (nd m a).length → endAddr m a - st.pos < 4 * (nd m a).length →
      ∃ s, Gd e m a s (n + 15) 2035 st) := by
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
  by_cases hlt : scope m a / 4 < (nd m a).length
  · have gj := h.jt g8 i1650_l 2091 (by decide) (by rw [offset_eq]; rfl) (by rw [fb]; simp [hlt])
    exact ⟨fun _ => ⟨_, gj.cast (by omega) rfl⟩, fun hn => absurd hlt hn⟩
  have gf := h.jf g8 i1650_l (by rw [fb]; simp [hlt])
  refine ⟨fun h' => absurd h' hlt, fun _ hbl => ?_⟩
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
  -- 1671: cmp %rax, %rdx
  obtain ⟨s14, g14, rg14, mm14, ff14⟩ := h.adv g13 i1671_l rfl rfl
    (by rw [show accessOf i1671 s13 = [] from accessOf_binRegReg s13 3 .cmp .q .rdx .rax]; exact safeAcc_nil _ _)
    (cmpRegReg_step s13 l13 .rdx .rax 3) (keepR0 _) (df_sub _ _ _ _)
  have fb2 : Cc.b.eval s14.flags = decide (endAddr m a - st.pos < 4 * (nd m a).length) := by
    rw [ff14, b_sub, x13, x13a, toNat_ofNat_lt (by omega), toNat_ofNat_lt h4]
  have gj := h.jt g14 i1674_l 2035 (by decide) (by rw [offset_eq]; rfl) (by rw [fb2]; simp [hbl])
  exact ⟨_, gj.cast (by omega) rfl⟩

end Setup

end Ssz.X86_64.ssz_decode_value
