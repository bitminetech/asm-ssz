import SszProofs.X86_64.ssz_decode_value.PathEV4

/-! Group (e) on x86-64, the offset check loop (labels 64 to 66, offsets 1791 to 1842).

1791 `mov 0x50(%rsp), %r8` (the count), 1796 `xor %ecx, %ecx`; the loop at 1798 (label 65):
1798 `cmp %r8, %rcx`, 1801 `jae 1842`, 1803 `mov (%rsi,%rcx,4), %eax`, 1806 `lea 1(%rcx), %rdx`,
1810 `cmp %r8, %rdx`, 1813 `jae 1833`, 1815 `mov (%rsi,%rdx,4), %r9d`, 1819 `cmp %rax, %r9`,
1822 `jb 2126` (`OFFSET_UNORDERED`), 1828 `mov %rdx, %rcx`, 1831 `jmp 1798`; label 66:
1833 `cmp %rax, %rbp`, 1836 `jb 2119` (`OFFSET_PAST_SCOPE`), then 1842 (label 67, `J67`).

- `L65`: the facts at 1798 after `k` entries checked.
- `Setup.ev_loop65`: the loop by induction on the entries left, to `Fin` (the refusals, or `J67`).
- `Setup.ev_e64`: label 64 (1791) to the loop. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_sub a_sub ae_sub ne_logic e_logic)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

/-- The facts at 1798 after `k` of `count` entries are checked. -/
structure L65 (e : Env) (m : Bytes) (a : Args) (s : Cpu) (n r b : Nat) (stp : DState) (count k : Nat) : Prop where
  g : Gd e m a s n 1798 stp
  rcx : s.regs.get .rcx = nv k
  r8 : s.regs.get .r8 = nv count
  rsi : s.regs.get .rsi = nv stp.pos
  rbp : s.regs.get .rbp = nv (scope m a)
  r14 : s.regs.get .r14 = nv r
  r15 : s.regs.get .r15 = nv b
  w48 : lw e s 0x48 = nv ((D m a).nodeAddr (nd m a).element)
  w50 : lw e s 0x50 = nv count

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 16000000 in
/-- The offset check loop from entry `k`, `d` entries left. -/
theorem ev_loop65 {SB : Bytes → Args → Nat} (hSB : 2 ^ 72 ≤ SB m a) (h67 : J67 SB e m a)
    {r b : Nat} {stp : DState} (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hk1 : (nd m a).kind ≠ kindContainer) (hk2 : (nd m a).kind ≠ kindByteList) (hk3 : (nd m a).kind ≠ kindBitList)
    (hes : (el m a).sszSize = 0) (hne : ¬((nd m a).kind ≠ kindVector ∧ scope m a = 0))
    {count : Nat} (vt : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .ok count) (cl : count < 2 ^ 62)
    (hpw : peWalk m a r b stp) {n0 : Nat} (hn0 : n0 ≤ 170) :
    ∀ d s n k, k + d = count → L65 e m a s n r b stp count k → n ≤ n0 + 11 * k →
      (List.range k).foldlM (ev_F65 m stp.pos (scope m a) count) () = .ok () → Fin SB e m a
  | d, s, n, k, hk, L, hn, hp => by
    have g := L.g
    have co := g.core
    have l0 := co.fr.live
    have hpos : stp.pos = pos m a := pe_pos hP
    have tf := ev_tab_fit vt
    have hend : endAddr m a ≤ 2 ^ 56 := (enc_fit h.entry).2
    have hpe : pos m a ≤ endAddr m a := (enc_fit h.entry).1
    have hsc := sc_lt m a
    have hpos64 : stp.pos < 2 ^ 64 := by omega
    have hk64 : k < 2 ^ 64 := by omega
    have hkeep : ∀ s' : Cpu, (∀ x, x ≠ .rax → x ≠ .rdx → x ≠ .r9 → x ≠ .rcx → s'.regs.get x = s.regs.get x) →
        s'.regs.get .r14 = nv r ∧ s'.regs.get .r15 = nv b ∧ s'.regs.get .rbp = nv (scope m a) ∧
          s'.regs.get .rsi = nv stp.pos ∧ s'.regs.get .r8 = nv count := by
      intro s' H
      exact ⟨by rw [H _ (by decide) (by decide) (by decide) (by decide)]; exact L.r14,
        by rw [H _ (by decide) (by decide) (by decide) (by decide)]; exact L.r15,
        by rw [H _ (by decide) (by decide) (by decide) (by decide)]; exact L.rbp,
        by rw [H _ (by decide) (by decide) (by decide) (by decide)]; exact L.rsi,
        by rw [H _ (by decide) (by decide) (by decide) (by decide)]; exact L.r8⟩
    have hlw : ∀ s' : Cpu, s'.mem = s.mem → lw e s' 0x48 = nv ((D m a).nodeAddr (nd m a).element) ∧
        lw e s' 0x50 = nv count := by
      intro s' H
      exact ⟨by unfold lw; rw [H]; exact L.w48, by unfold lw; rw [H]; exact L.w50⟩
    -- 1798: cmp rcx, r8
    obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g (j := 1798) i1798_l rfl rfl
      (by rw [show accessOf i1798 s = [] from accessOf_binRegReg s 3 .cmp .q .rcx .r8]; exact safeAcc_nil _ _)
      (cmpRegReg_step s l0 .rcx .r8 3) (keepR0 _) (df_sub _ _ _ _)
    have l1 := g1.core.fr.live
    have fae : Cc.ae.eval s1.flags = decide (count ≤ k) := by
      rw [ff1, ae_sub, L.rcx, L.r8, toNat_ofNat_lt hk64, toNat_ofNat_lt (by omega)]
    by_cases hkc : count ≤ k
    · -- k = count: label 67
      have hkc' : k = count := by omega
      subst hkc'
      have gj := h.jt g1 i1801_l 1842 (by decide) (by rw [offset_eq]; rfl) (by rw [fae]; simp)
      have hc : checkOffsets m stp.pos (scope m a) k = .ok () := by rw [ev_chk_eq]; exact hp
      obtain ⟨q1, q2, q3, q4, q5⟩ := hkeep {s1 with rip := pcOf dv e.link 1842} (fun x _ _ _ _ => by
        show s1.regs.get x = _; rw [rg1])
      obtain ⟨q6, q7⟩ := hlw {s1 with rip := pcOf dv e.link 1842} (by show s1.mem = _; rw [mm1])
      exact h67 _ (n + 2) r b stp k gj.reach cl (by omega) gj.core gj.rip hP hk1 hk2 hk3 hes hne vt hc q1 q2 q3 q4 q5
        q6 q7 gj.cur
    have g2 := h.jf g1 i1801_l (by rw [fae]; simp [hkc])
    generalize hs2 : ({s1 with rip := pcOf dv e.link (1801 + 2)} : Cpu) = s2 at g2
    have l2 := g2.core.fr.live
    have rs2 : ∀ x, s2.regs.get x = s.regs.get x := by intro x; rw [← hs2]; show s1.regs.get x = _; rw [rg1]
    have ms2 : s2.mem = s.mem := by rw [← hs2]; show s1.mem = _; rw [mm1]
    have hkl : k < count := by omega
    -- 1803: eax := [rsi + 4 rcx]
    have hix : stp.pos + 4 * k < 2 ^ 64 := by omega
    have hx : pos m a ≤ stp.pos + 4 * k ∧ stp.pos + 4 * k + 4 ≤ endAddr m a := ⟨by omega, by omega⟩
    have rd := h.ev_rd32 g2.cur hx (A := s2.regs.get .rsi + s2.regs.get .rcx * 4)
      (by rw [rs2, rs2, L.rsi, L.rcx, ev_idx4 hix])
    obtain ⟨s3, g3, rg3, mm3, ff3⟩ := h.adv g2 i1803_l rfl rfl
      (by have ac : accessOf i1803 s2 = [⟨false, s2.regs.get .rsi + s2.regs.get .rcx * 4, 4⟩] :=
            Acc2.ld32x s2 3 .rax .rsi .rcx
          rw [ac]; exact rd.1)
      (ld32x_step s2 l2 .rax .rsi .rcx 3) (keepR .rax (by decide) _ _) rfl
    have l3 := g3.core.fr.live
    have hu : u32At m (stp.pos + 4 * k) < 2 ^ 64 := by have := ev_u32_lt m (stp.pos + 4 * k); omega
    have x3 : s3.regs.get .rax = nv (u32At m (stp.pos + 4 * k)) := by rw [rg3, Regs.get_set_same]; exact rd.2
    have rs3 : ∀ x, x ≠ .rax → s3.regs.get x = s.regs.get x := by
      intro x hx; rw [rg3, Regs.get_set_ne _ _ _ _ hx.symm, rs2]
    have ms3 : s3.mem = s.mem := by rw [mm3, ms2]
    -- 1806: rdx := rcx + 1
    obtain ⟨s4, g4, rg4, mm4, ff4⟩ := h.adv g3 i1806_l rfl rfl
      (by have ac : accessOf i1806 s3 = [] := accessOf_lea s3 4 .rdx _
          rw [ac]; exact safeAcc_nil _ _)
      (lea_step s3 l3 .rdx .rcx 0x1#64 4) (keepR .rdx (by decide) _ _) rfl
    have l4 := g4.core.fr.live
    have x4 : s4.regs.get .rdx = nv (k + 1) := by
      rw [rg4, Regs.get_set_same, rs3 _ (by decide), L.rcx, ← BitVec.ofNat_add]
    have x4a : s4.regs.get .rax = nv (u32At m (stp.pos + 4 * k)) := by
      rw [rg4, Regs.get_set_ne _ _ _ _ (by decide)]; exact x3
    have rs4 : ∀ x, x ≠ .rax → x ≠ .rdx → s4.regs.get x = s.regs.get x := by
      intro x h1 h2; rw [rg4, Regs.get_set_ne _ _ _ _ h2.symm]; exact rs3 x h1
    have ms4 : s4.mem = s.mem := by rw [mm4, ms3]
    -- 1810: cmp rdx, r8
    obtain ⟨s5, g5, rg5, mm5, ff5⟩ := h.adv g4 i1810_l rfl rfl
      (by rw [show accessOf i1810 s4 = [] from accessOf_binRegReg s4 3 .cmp .q .rdx .r8]; exact safeAcc_nil _ _)
      (cmpRegReg_step s4 l4 .rdx .r8 3) (keepR0 _) (df_sub _ _ _ _)
    have l5 := g5.core.fr.live
    have fae5 : Cc.ae.eval s5.flags = decide (count ≤ k + 1) := by
      rw [ff5, ae_sub, x4, rs4 _ (by decide) (by decide), L.r8, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    have rs5 : ∀ x, s5.regs.get x = s4.regs.get x := by intro x; rw [rg5]
    have ms5 : s5.mem = s.mem := by rw [mm5, ms4]
    by_cases hlast : count ≤ k + 1
    · -- the last entry: label 66
      have hlk : k + 1 = count := by omega
      have gj := h.jt g5 i1813_l 1833 (by decide) (by rw [offset_eq]; rfl) (by rw [fae5]; simp [hlast])
      generalize hs6 : ({s5 with rip := pcOf dv e.link 1833} : Cpu) = s6 at gj
      have l6 := gj.core.fr.live
      have rg6 : s6.regs = s5.regs := by rw [← hs6]
      have mm6 : s6.mem = s5.mem := by rw [← hs6]
      have x6a : s6.regs.get .rax = nv (u32At m (stp.pos + 4 * k)) := by rw [rg6, rs5]; exact x4a
      have x6b : s6.regs.get .rbp = nv (scope m a) := by
        rw [rg6, rs5, rs4 _ (by decide) (by decide)]; exact (hkeep s (fun _ _ _ _ _ => rfl)).2.2.1
      -- 1833: cmp rbp, rax
      obtain ⟨s7, g7, rg7, mm7, ff7⟩ := h.adv gj i1833_l rfl rfl
        (by rw [show accessOf i1833 s6 = [] from accessOf_binRegReg s6 3 .cmp .q .rbp .rax]; exact safeAcc_nil _ _)
        (cmpRegReg_step s6 l6 .rbp .rax 3) (keepR0 _) (df_sub _ _ _ _)
      have l7 := g7.core.fr.live
      have fb7 : Cc.b.eval s7.flags = decide (scope m a < u32At m (stp.pos + 4 * k)) := by
        rw [ff7, b_sub, x6b, x6a, toNat_ofNat_lt hsc, toNat_ofNat_lt hu]
      have hF : ev_F65 m stp.pos (scope m a) count () k =
          if scope m a < u32At m (stp.pos + 4 * k) then .error Ssz.Status.OFFSET_PAST_SCOPE else .ok () := by
        unfold ev_F65; rw [if_neg (by omega)]
      by_cases hsco : scope m a < u32At m (stp.pos + 4 * k)
      · have gj2 := h.jt g7 i1836_l 2119 (by decide) (by rw [offset_eq]; rfl) (by rw [fb7]; simp [hsco])
        have hc : checkOffsets m stp.pos (scope m a) count = .error Ssz.Status.OFFSET_PAST_SCOPE := by
          rw [ev_chk_eq]; exact ev_fold_err _ hkl hp (by rw [hF, if_pos hsco])
        exact h.refuse_at (SB := SB) gj2 (c := Ssz.Status.OFFSET_PAST_SCOPE) (by decide) (by decide) i2119_l i2124_l
          (by rw [offset_eq]; rfl) (by omega) (ev_walk_chk hpw hes hne vt hc)
      · have g8 := h.jf g7 i1836_l (by rw [fb7]; simp [hsco])
        have hc : checkOffsets m stp.pos (scope m a) count = .ok () := by
          have hr : List.range count = List.range (k + 1) := by rw [hlk]
          rw [ev_chk_eq, hr]
          exact ev_fold_succ _ k hp (by rw [hF, if_neg hsco])
        have K : ∀ x, x ≠ .rax → x ≠ .rdx → x ≠ .r9 → x ≠ .rcx →
            ({s7 with rip := pcOf dv e.link (1836 + 6)} : Cpu).regs.get x = s.regs.get x := by
          intro x h1 h2 h3 h4
          show s7.regs.get x = _
          rw [rg7, rg6, rs5, rs4 x h1 h2]
        obtain ⟨q1, q2, q3, q4, q5⟩ := hkeep _ K
        obtain ⟨q6, q7⟩ := hlw ({s7 with rip := pcOf dv e.link (1836 + 6)} : Cpu)
          (by show s7.mem = _; rw [mm7, mm6, ms5])
        exact h67 _ (n + 8) r b stp count g8.reach cl (by omega) g8.core g8.rip hP hk1 hk2 hk3 hes hne vt hc q1 q2 q3
          q4 q5 q6 q7 g8.cur
    -- not the last entry
    have hk1' : k + 1 < count := by omega
    have g9 := h.jf g5 i1813_l (by rw [fae5]; simp [hlast])
    generalize hs9 : ({s5 with rip := pcOf dv e.link (1813 + 2)} : Cpu) = s9 at g9
    have l9 := g9.core.fr.live
    have rs9 : ∀ x, s9.regs.get x = s4.regs.get x := by intro x; rw [← hs9]; show s5.regs.get x = _; rw [rg5]
    have ms9 : s9.mem = s.mem := by rw [← hs9]; show s5.mem = _; rw [ms5]
    -- 1815: r9d := [rsi + 4 rdx]
    have hix2 : stp.pos + 4 * (k + 1) < 2 ^ 64 := by omega
    have hx2 : pos m a ≤ stp.pos + 4 * (k + 1) ∧ stp.pos + 4 * (k + 1) + 4 ≤ endAddr m a := ⟨by omega, by omega⟩
    have rd2 := h.ev_rd32 g9.cur hx2 (A := s9.regs.get .rsi + s9.regs.get .rdx * 4)
      (by rw [rs9, rs9, rs4 _ (by decide) (by decide), x4, (hkeep s (fun _ _ _ _ _ => rfl)).2.2.2.1, ev_idx4 hix2])
    obtain ⟨s10, g10, rg10, mm10, ff10⟩ := h.adv g9 i1815_l rfl rfl
      (by have ac : accessOf i1815 s9 = [⟨false, s9.regs.get .rsi + s9.regs.get .rdx * 4, 4⟩] :=
            Acc2.ld32x s9 4 .r9 .rsi .rdx
          rw [ac]; exact rd2.1)
      (ld32x_step s9 l9 .r9 .rsi .rdx 4) (keepR .r9 (by decide) _ _) rfl
    have l10 := g10.core.fr.live
    have hu2 : u32At m (stp.pos + 4 * (k + 1)) < 2 ^ 64 := by have := ev_u32_lt m (stp.pos + 4 * (k + 1)); omega
    have x10 : s10.regs.get .r9 = nv (u32At m (stp.pos + 4 * (k + 1))) := by
      rw [rg10, Regs.get_set_same]; exact rd2.2
    have x10a : s10.regs.get .rax = nv (u32At m (stp.pos + 4 * k)) := by
      rw [rg10, Regs.get_set_ne _ _ _ _ (by decide), rs9]; exact x4a
    -- 1819: cmp r9, rax
    obtain ⟨s11, g11, rg11, mm11, ff11⟩ := h.adv g10 i1819_l rfl rfl
      (by rw [show accessOf i1819 s10 = [] from accessOf_binRegReg s10 3 .cmp .q .r9 .rax]; exact safeAcc_nil _ _)
      (cmpRegReg_step s10 l10 .r9 .rax 3) (keepR0 _) (df_sub _ _ _ _)
    have l11 := g11.core.fr.live
    have fb11 : Cc.b.eval s11.flags =
        decide (u32At m (stp.pos + 4 * (k + 1)) < u32At m (stp.pos + 4 * k)) := by
      rw [ff11, b_sub, x10, x10a, toNat_ofNat_lt hu2, toNat_ofNat_lt hu]
    have hF : ev_F65 m stp.pos (scope m a) count () k =
        if u32At m (stp.pos + 4 * (k + 1)) < u32At m (stp.pos + 4 * k) then .error Ssz.Status.OFFSET_UNORDERED
        else .ok () := by
      unfold ev_F65; rw [if_pos hk1']
    by_cases hun : u32At m (stp.pos + 4 * (k + 1)) < u32At m (stp.pos + 4 * k)
    · have gj2 := h.jt g11 i1822_l 2126 (by decide) (by rw [offset_eq]; rfl) (by rw [fb11]; simp [hun])
      have hc : checkOffsets m stp.pos (scope m a) count = .error Ssz.Status.OFFSET_UNORDERED := by
        rw [ev_chk_eq]; exact ev_fold_err _ hkl hp (by rw [hF, if_pos hun])
      exact h.refuse_215 (SB := SB) gj2 (by omega) (ev_walk_chk hpw hes hne vt hc)
    have g12 := h.jf g11 i1822_l (by rw [fb11]; simp [hun])
    generalize hs12 : ({s11 with rip := pcOf dv e.link (1822 + 6)} : Cpu) = s12 at g12
    have l12 := g12.core.fr.live
    have rg12 : s12.regs = s11.regs := by rw [← hs12]
    have mm12 : s12.mem = s11.mem := by rw [← hs12]
    have x12 : s12.regs.get .rdx = nv (k + 1) := by
      rw [rg12, rg11, rg10, Regs.get_set_ne _ _ _ _ (by decide), rs9]; exact x4
    -- 1828: rcx := rdx
    obtain ⟨s13, g13, rg13, mm13, ff13⟩ := h.adv g12 i1828_l rfl rfl
      (by rw [accessOf_movReg s12 3 .rcx .rdx]; exact safeAcc_nil _ _)
      (movReg_step s12 l12 .rcx .rdx 3) (keepR .rcx (by decide) _ _) rfl
    have l13 := g13.core.fr.live
    -- 1831: jmp 1798
    have g14 := h.jm g13 i1831_l 1798 (by decide) (by rw [offset_eq]; rfl)
    have K : ∀ x, x ≠ .rax → x ≠ .rdx → x ≠ .r9 → x ≠ .rcx →
        ({s13 with rip := pcOf dv e.link 1798} : Cpu).regs.get x = s.regs.get x := by
      intro x h1 h2 h3 h4
      show s13.regs.get x = _
      rw [rg13, Regs.get_set_ne _ _ _ _ h4.symm, rg12, rg11, rg10, Regs.get_set_ne _ _ _ _ h3.symm, rs9, rs4 x h1 h2]
    obtain ⟨q1, q2, q3, q4, q5⟩ := hkeep _ K
    obtain ⟨q6, q7⟩ := hlw ({s13 with rip := pcOf dv e.link 1798} : Cpu)
      (by show s13.mem = _; rw [mm13, mm12, mm11, mm10, ms9])
    have hp' : (List.range (k + 1)).foldlM (ev_F65 m stp.pos (scope m a) count) () = .ok () :=
      ev_fold_succ _ k hp (by rw [hF, if_neg hun])
    have L' : L65 e m a {s13 with rip := pcOf dv e.link 1798} (n + 11) r b stp count (k + 1) :=
      ⟨g14.cast (by omega) rfl, by show s13.regs.get .rcx = _; rw [rg13, Regs.get_set_same]; exact x12, q5, q4, q3, q1, q2,
        q6, q7⟩
    exact ev_loop65 hSB h67 hP hk1 hk2 hk3 hes hne vt cl hpw hn0 (d - 1) _ (n + 11) (k + 1) (by omega) L' (by omega) hp'
termination_by d _ _ _ _ _ _ _ => d
decreasing_by omega

end Setup

end Ssz.X86_64.ssz_decode_value
