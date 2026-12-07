import SszProofs.X86_64.ssz_decode_value.PathE10

/-! Group (e) on x86-64, loop 52 (offsets 1491 to 1585), the fixed size entries: the facts
of the loop (`L52`), the folds' stores and `ChildIn`, and one entry up to its `call`.

- `fold_tail`, `kid_prefix`, `childIn_fold`: the stores of a child's result are among the stores of
  the walk (`ChildIn`).
- `L52`: the state at 1491 after `k` entries.
- `Setup.l52_setup`: 1491 to 1549, `CallAt` at 1552 for the entry's child. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub imul_eq addRR_step stImm_step cmpMI_step)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall elemStart)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)

theorem fold_tail {F : DState → Nat → Except Nat DState} {s0 stf : DState}
    (hg : ∀ s x s', F s x = .ok s' → ∃ ws, s'.writes = s.writes ++ ws) :
    ∀ (d k : Nat) (sk : DState), (List.range k).foldlM F s0 = .ok sk →
      (List.range (k + d)).foldlM F s0 = .ok stf → ∃ ws, stf.writes = sk.writes ++ ws
  | 0, k, sk, h1, h2 => by
    rw [Nat.add_zero, h1] at h2
    injection h2 with h2; subst h2; exact ⟨[], by simp⟩
  | d + 1, k, sk, h1, h2 => by
    rw [← Nat.add_assoc, List.range_succ, List.foldlM_append] at h2
    cases h3 : (List.range (k + d)).foldlM F s0 with
    | error c => rw [h3] at h2; cases h2
    | ok s'' =>
      rw [h3] at h2
      have h2' : List.foldlM F s'' [k + d] = .ok stf := h2
      rw [List.foldlM_cons] at h2'
      have h4 : F s'' (k + d) = .ok stf := by
        cases hF : F s'' (k + d) with
        | error c => rw [hF] at h2'; cases h2'
        | ok x =>
          rw [hF] at h2'
          have h5 : List.foldlM F x [] = .ok stf := h2'
          simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h5
          rw [h5]
      obtain ⟨w1, e1⟩ := fold_tail hg d k sk h1 h3
      obtain ⟨w2, e2⟩ := hg _ _ _ h4
      exact ⟨w1 ++ w2, by rw [e2, e1, List.append_assoc]⟩

/-- A child walk keeps the stores before as a prefix. -/
theorem kid_prefix {m : Bytes} {a : Args} {j : Nat} {t : SlotRef} {sc : Nat} {st st' : DState}
    (h : kid m a j t sc st = .ok st') : ∃ ws, st'.writes = st.writes ++ ws := by
  obtain ⟨p, n, w⟩ := st
  unfold kid at h
  rw [Ssz.Proofs.Reference.DecodeRequests.walk_prefix] at h
  cases hr : decWalk (D m a) m (endAddr m a) (childFuel (D m a)) j t sc ⟨p, n, []⟩ with
  | error c => rw [hr] at h; cases h
  | ok r =>
    rw [hr] at h
    simp only [Ssz.Proofs.Reference.DecodeRequests.shiftR_ok, Except.ok.injEq] at h
    subst h
    exact ⟨r.writes, rfl⟩

/-- The element node of the call, its facts: `(el m a).memSize < 2^64` and so on. -/
theorem el_lt (m : Bytes) (a : Args) :
    (el m a).sszSize < 2 ^ 64 ∧ (el m a).memSize < 2 ^ 64 := ⟨Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _,
  Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _⟩

/-- The state at 1491 after `k` entries. -/
structure L52 (e : Env) (m : Bytes) (a : Args) (u : Cpu) (n : Nat) (r b : Nat) (stp : DState) (k : Nat)
    (st : DState) : Prop where
  gd : Gd e m a u n 1491 st
  r15 : u.regs.get .r15 = nv b
  l48 : lw e u 0x48 = nv ((D m a).nodeAddr (nd m a).element)
  l50 : lw e u 0x50 = nv (cnt m a - k)
  l58 : lw e u 0x58 = nv (stp.next + k * (el m a).memSize)
  kle : k ≤ cnt m a
  pre : decFixedEntries (kid m a) (nd m a).element k stp.next (el m a).memSize b (el m a).sszSize
    (stF m a r b stp) = .ok st

/-- The child of entry `k`. -/
abbrev tE (m : Bytes) (a : Args) (b : Nat) (stp : DState) (k : Nat) : SlotRef :=
  ⟨stp.next + k * (el m a).memSize, b, formPlace⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
theorem l52_setup {s0 : Cpu} {n r b : Nat} {stp : DState} {k : Nat} {st : DState}
    (L : L52 e m a s0 n r b stp k st) (rs : RegionOffStack e m a) (hk : k < cnt m a)
    (hel : (nd m a).element < (D m a).nodesCount)
    (top : TopCall m a (nd m a).element (tE m a b stp k) (el m a).sszSize st)
    (hb64 : b < 2 ^ 64) :
    ∃ v, Reach e m a v (n + 13) ∧ CallAt e m a v 1552 (nd m a).element (tE m a b stp k) (el m a).sszSize st ∧
      lw e v 0x48 = nv ((D m a).nodeAddr (nd m a).element) ∧ lw e v 0x50 = nv (cnt m a - k) ∧
      lw e v 0x58 = nv (stp.next + k * (el m a).memSize) ∧ v.regs.get .r15 = nv b := by
  have g0 := L.gd
  have co0 := g0.core
  have l0 := co0.fr.live
  have hcnt : cnt m a < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (sc_lt m a)
  have ⟨hs64, hm64⟩ := el_lt m a
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  -- 1491: cmpq $0, 0x50(%rsp)
  obtain ⟨sf1, v1⟩ := h.rdS co0 0x50 (by omega)
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g0 i1491_l rfl rfl
    (by rw [accessOf_cmpMI .rsp 0x50#64 0x0#64 6 s0]; exact sf1)
    (Ssz.X86_64.ssz_get_generalized_index.cmpMI_step s0 l0 .rsp 0x50#64 0x0#64 6) (keepR0 _) (df_sub _ _ _ _)
  have fz : Cc.e.eval s1.flags = false := by
    rw [ff1, e_sub, v1, L.l50]
    simp only [decide_eq_false_iff_not]
    intro c
    have := (nvz (show cnt m a - k < 2 ^ 64 by omega)).mp c
    omega
  have g2 := h.jf g1 i1497_l fz
  generalize hs2 : ({s1 with rip := pcOf dv e.link (1497 + 6)} : Cpu) = s2 at g2
  have l2 := g2.core.fr.live
  have co2 := g2.core
  have rs2 : ∀ x, s2.regs.get x = s0.regs.get x := by intro x; rw [← hs2]; show s1.regs.get x = _; rw [rg1]
  have ms2 : s2.mem = s0.mem := by rw [← hs2]; show s1.mem = _; rw [mm1]
  -- 1503: rsi := [SP + 0x48]
  obtain ⟨sf3, v3⟩ := h.rdS co2 0x48 (by omega)
  obtain ⟨s3, g3, rg3, mm3, ff3⟩ := h.adv g2 i1503_l rfl rfl
    (by rw [accessOf_load s2 5 .rsi .rsp 0x48#64]; exact sf3)
    (movLoad_step s2 l2 .rsi .rsp 0x48#64 5) (keepR .rsi (by decide) _ _) rfl
  have l3 := g3.core.fr.live
  have x3 : s3.regs.get .rsi = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [rg3, Regs.get_set_same, v3]; show s2.mem.readSize .q _ = _; rw [ms2]; exact L.l48
  -- 1508: r9 := [rsi + 0x18]
  obtain ⟨sf4, v4⟩ := h.rdN g3 hel x3 24 (by omega)
  obtain ⟨s4, g4, rg4, mm4, ff4⟩ := h.adv g3 i1508_l rfl rfl
    (by rw [accessOf_load s3 4 .r9 .rsi 0x18#64]; exact sf4)
    (movLoad_step s3 l3 .r9 .rsi 0x18#64 4) (keepR .r9 (by decide) _ _) rfl
  have l4 := g4.core.fr.live
  have x4 : s4.regs.get .r9 = nv (el m a).sszSize := by rw [rg4, Regs.get_set_same]; exact v4
  have co4 := g4.core
  -- 1512: r8 := [SP + 0x58]
  obtain ⟨sf5, v5⟩ := h.rdS co4 0x58 (by omega)
  obtain ⟨s5, g5, rg5, mm5, ff5⟩ := h.adv g4 i1512_l rfl rfl
    (by rw [accessOf_load s4 5 .r8 .rsp 0x58#64]; exact sf5)
    (movLoad_step s4 l4 .r8 .rsp 0x58#64 5) (keepR .r8 (by decide) _ _) rfl
  have l5 := g5.core.fr.live
  have x5 : s5.regs.get .r8 = nv (stp.next + k * (el m a).memSize) := by
    rw [rg5, Regs.get_set_same, v5]; show s4.mem.readSize .q _ = _; rw [mm4, mm3, ms2]; exact L.l58
  have co5 := g5.core
  -- 1517: [SP] := r8
  obtain ⟨s6, g6, rg6, ff6, w6, fr6⟩ := h.advS g5 rs i1517_l rfl rfl 0x0 (Or.inl (by omega))
    (h.rsp_add co5 0x0) (by rw [accessOf_store s5 4 .rsp .r8 0x0#64]; simp)
    (movStore_step s5 l5 .r8 .rsp 0x0#64 4) rfl
  have l6 := g6.core.fr.live
  have co6 := g6.core
  -- 1521: [SP + 8] := r15
  obtain ⟨s7, g7, rg7, ff7, w7, fr7⟩ := h.advS g6 rs i1521_l rfl rfl 0x8 (Or.inl (by omega))
    (h.rsp_add co6 0x8) (by rw [accessOf_store s6 5 .rsp .r15 0x8#64]; simp)
    (movStore_step s6 l6 .r15 .rsp 0x8#64 5) rfl
  have l7 := g7.core.fr.live
  have co7 := g7.core
  -- 1526: [SP + 0x10] := 0
  obtain ⟨s8, g8, rg8, ff8, w8, fr8⟩ := h.advS g7 rs i1526_l rfl rfl 0x10 (Or.inl (by omega))
    (h.rsp_add co7 0x10) (by rw [accessOf_stImm s7 9 .rsp 0x10#64 0x0#64]; simp)
    (stImm_step s7 l7 .rsp 0x10#64 0x0#64 9) rfl
  have l8 := g8.core.fr.live
  have co8 := g8.core
  -- 1535: [SP + 0x18] := r9
  obtain ⟨s9, g9, rg9, ff9, w9, fr9⟩ := h.advS g8 rs i1535_l rfl rfl 0x18 (Or.inl (by omega))
    (h.rsp_add co8 0x18) (by rw [accessOf_store s8 5 .rsp .r9 0x18#64]; simp)
    (movStore_step s8 l8 .r9 .rsp 0x18#64 5) rfl
  have l9 := g9.core.fr.live
  -- the register moves
  obtain ⟨s10, g10, rg10, mm10, ff10⟩ := h.adv g9 i1540_l rfl rfl
    (by rw [accessOf_movReg s9 3 .rsi .rsi]; exact safeAcc_nil _ _)
    (movReg_step s9 l9 .rsi .rsi 3) (keepR .rsi (by decide) _ _) rfl
  have l10 := g10.core.fr.live
  obtain ⟨s11, g11, rg11, mm11, ff11⟩ := h.adv g10 i1543_l rfl rfl
    (by rw [accessOf_movReg s10 3 .rdi .rbx]; exact safeAcc_nil _ _)
    (movReg_step s10 l10 .rdi .rbx 3) (keepR .rdi (by decide) _ _) rfl
  have l11 := g11.core.fr.live
  obtain ⟨s12, g12, rg12, mm12, ff12⟩ := h.adv g11 i1546_l rfl rfl
    (by rw [accessOf_movReg s11 3 .rdx .rsp]; exact safeAcc_nil _ _)
    (movReg_step s11 l11 .rdx .rsp 3) (keepR .rdx (by decide) _ _) rfl
  have l12 := g12.core.fr.live
  obtain ⟨s13, g13, rg13, mm13, ff13⟩ := h.adv g12 i1549_l rfl rfl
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
  refine ⟨s13, g13.reach.cast (by omega), ⟨g13.core, g13.cur, g13.rip, top, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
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

end Setup

end Ssz.X86_64.ssz_decode_value
