import SszProofs.ARM64.ssz_level_root.PubShape
import SszProofs.ARM64.MerkleRec
import SszProofs.ARM64.MerkleRecPubHash

/-!
`MerkleRec.RootPubStep` for `ssz_level_root` (`root_pub_of`): two runs from entries that agree on `RdR`,
with the same placement and SP, have walks with `SameEv`.

Each run is the head (`enterTrace` and `preTr`, functions of the base, SP and the `level` argument), the
two events at the branch on the depth (the same in both runs, the `level` bytes agree), the BL to
`ssz_subtree_root` (or `ssz_progressive_root` at depth 64) and its callee (`SameEv` by the induction
hypothesis: the call memories agree on `RdS` or `RdP`), and the tail (`MidShape`): the branch on
`level.mixin` (the same in both runs), the mix-in stores, the BL to `ssz_active_fields_word` (the same
events, `af_same`) and the BL to `ssz_hash_pair` and its callee (`hash_same`: the same `ctx.sha` pointer).

The calls' `EqualAt` come from the joint induction (`MerkleRec.joint`) of the four step statements, which
`root_pub_of` takes as hypotheses.
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame Ssz.Reference
  Ssz.Contract.L0 Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : LevelRoot.Args}

/-- The tails of the two runs have the same events. -/
theorem midShape_same (he₁ : LevelRoot.entry m₁ a) (he₂ : LevelRoot.entry m₂ a) (A₁ : Adm e₁ m₁ a)
    (A₂ : Adm e₂ m₂ a) (hb : e₁.base = e₂.base) (hs : e₁.sha = e₂.sha) (hsp : e₁.state.sp = e₂.state.sp)
    (agree : ∀ p, RdR m₁ a p → m₁ p = m₂ p) {evs₁ evs₂ : List Event}
    (ms₁ : MidShape e₁ m₁ a evs₁) (ms₂ : MidShape e₂ m₂ a evs₂) : SameEv e₁.sha evs₁ evs₂ := by
  have hS : S0 e₁.state = S0 e₂.state := by rw [S0_eq, S0_eq, hsp]
  have hL : rL e₁.state = rL e₂.state := by rw [reg1 A₁, reg1 A₂]
  have hx : xA e₂.state = xA e₁.state := by
    show (S0 e₂.state + 112#64).toNat = (S0 e₁.state + 112#64).toNat
    rw [hS]
  have hmix : (LevelRoot.L m₂ a).mixin = (LevelRoot.L m₁ a).mixin := by rw [L_same he₁ agree]
  obtain ⟨z₁, o₁, t₁⟩ := ms₁
  obtain ⟨z₂, o₂, t₂⟩ := ms₂
  by_cases h0 : (LevelRoot.L m₁ a).mixin = 0
  · rw [z₁ h0, z₂ (by rw [hmix]; exact h0)]
    exact SameEv.of_eq (by simp only [hS, hL, hb])
  by_cases h1 : (LevelRoot.L m₁ a).mixin = 1
  · obtain ⟨u₁, T₁, q₁, pc₁, sp₁, k₁, hs₁⟩ := o₁ h1
    obtain ⟨u₂, T₂, q₂, pc₂, sp₂, k₂, hs₂⟩ := o₂ (by rw [hmix]; exact h1)
    obtain ⟨g₁, H₁, hT₁, ent₁, adm₁, cw₁⟩ := hs₁
    obtain ⟨g₂, H₂, hT₂, ent₂, adm₂, cw₂⟩ := hs₂
    rw [hx] at ent₂ adm₂
    rw [q₁, q₂, hT₁, hT₂]
    have ne : u₁.pc + 0xfffffffffffffa98#64 ≠ e₁.sha := by
      have h : u₁.pc + 0xfffffffffffffa98#64 = e₁.base + BitVec.ofNat 64 0 := by rw [pc₁]; bv_omega
      rw [h]; exact local_ne_sha (by decide) A₁.placed
    refine SameEv.append (SameEv.of_eq (by simp only [hS, hL, hb])) (SameEv.append (SameEv.of_eq (by simp only [hS, hb])) (SameEv.append (SameEv.of_eq (by simp only [hS, hb])) (SameEv.append (SameEv.of_eq (by simp only [hS, hb])) (SameEv.append (SameEv.of_eq (by simp only [hS, hL, hb])) (SameEv.append (SameEv.of_eq (by simp only [hS, hb])) (SameEv.append ?_ (SameEv.of_eq (by simp only [hS, hb]))))))))
    refine SameEv.cons2 (show mkEvent e₁.sha (.bl 0xfffffffffffffa98#64) u₁ =
        mkEvent e₂.sha (.bl 0xfffffffffffffa98#64) u₂ by
      rw [← hs]; exact mkEvent_bl_congr (by rw [pc₁, pc₂, hb]) (by rw [sp₁, sp₂, hS]) ne) ?_
    exact hash_same ent₁ ent₂ adm₁ adm₂ hb hs (by rw [callee_sp, callee_sp, sp₁, sp₂, hS])
      (buf_call he₁ he₂ A₁ A₂ hsp agree k₁ k₂ _) cw₁ cw₂
  · have h2 : (LevelRoot.L m₁ a).mixin = 2 := by
      have := (Ssz.Proofs.Reference.LevelWalk.level_mixin _ m₁ a.node a.slot _ he₁.2.1).1
      omega
    obtain ⟨v₁, G₁, E₁, u₁, T₁, q₁, pcA₁, spA₁, kA₁, entA₁, admA₁, cwA₁, pc₁, sp₁, k₁, hs₁⟩ := t₁ h2
    obtain ⟨v₂, G₂, E₂, u₂, T₂, q₂, pcA₂, spA₂, kA₂, entA₂, admA₂, cwA₂, pc₂, sp₂, k₂, hs₂⟩ :=
      t₂ (by rw [hmix]; exact h2)
    obtain ⟨g₁, H₁, hT₁, ent₁, adm₁, cw₁⟩ := hs₁
    obtain ⟨g₂, H₂, hT₂, ent₂, adm₂, cw₂⟩ := hs₂
    rw [hx] at ent₂ adm₂ entA₂ admA₂
    rw [afArgs_same he₁ agree] at entA₂ admA₂
    rw [q₁, q₂, hT₁, hT₂]
    have neA : v₁.pc + 0x31c#64 ≠ e₁.sha := by
      have h : v₁.pc + 0x31c#64 = e₁.base + BitVec.ofNat 64 2160 := by rw [pcA₁]; bv_omega
      rw [h]; exact local_ne_sha (by decide) A₁.placed
    have ne : u₁.pc + 0xfffffffffffffa98#64 ≠ e₁.sha := by
      have h : u₁.pc + 0xfffffffffffffa98#64 = e₁.base + BitVec.ofNat 64 0 := by rw [pc₁]; bv_omega
      rw [h]; exact local_ne_sha (by decide) A₁.placed
    refine SameEv.append (SameEv.of_eq (by simp only [hS, hL, hb])) (SameEv.append (SameEv.of_eq (by simp only [hS, hb])) (SameEv.append (SameEv.of_eq (by simp only [hS, hb])) (SameEv.append (SameEv.of_eq (by simp only [hS, hb])) (SameEv.append (SameEv.of_eq (by simp only [hS, hL, hb])) (SameEv.append ?_ (SameEv.append (SameEv.of_eq (by simp only [hS, hb])) (SameEv.append ?_ (SameEv.of_eq (by simp only [hS, hb])))))))))
    · refine SameEv.cons2 (show mkEvent e₁.sha (.bl 0x31c#64) v₁ = mkEvent e₂.sha (.bl 0x31c#64) v₂ by
        rw [← hs]; exact mkEvent_bl_congr (by rw [pcA₁, pcA₂, hb]) (by rw [spA₁, spA₂, hS]) neA) ?_
      refine SameEv.of_eq ?_
      exact af_same entA₁ entA₂ (ssz_active_fields_word.adm_of admA₁) (ssz_active_fields_word.adm_of admA₂) hb
        (by rw [callee_sp, callee_sp, spA₁, spA₂, hS])
        (by
          have := af_agree he₁ he₂ A₁ A₂ hsp agree kA₁ kA₂ (xA e₁.state)
          exact this) cwA₁ cwA₂
    · refine SameEv.cons2 (show mkEvent e₁.sha (.bl 0xfffffffffffffa98#64) u₁ =
          mkEvent e₂.sha (.bl 0xfffffffffffffa98#64) u₂ by
        rw [← hs]; exact mkEvent_bl_congr (by rw [pc₁, pc₂, hb]) (by rw [sp₁, sp₂, hS]) ne) ?_
      exact hash_same ent₁ ent₂ adm₁ adm₂ hb hs (by rw [callee_sp, callee_sp, sp₁, sp₂, hS])
        (buf_call he₁ he₂ A₁ A₂ hsp agree k₁ k₂ _) cw₁ cw₂

end

theorem root_pub_of (ps : ProgStep) (ss : SubStep) (ls : LeafStep) : RootPubStep := by
  intro m₁ a he₁ ihS ihP e₁ e₂ m₂ f₁ f₂ evs₁ evs₂ he₂ adm₁ adm₂ hb hs hsp agree w₁ w₂
  have A₁ := adm_of adm₁
  have A₂ := adm_of adm₂
  have ihSub : ∀ m, IHSub m a := fun m e' m' a' he' _ adm' =>
    (joint rootStep ps ss ls _).2.2.1 e' m' a' he' (Nat.lt_succ_self _) adm'
  have ihProg : ∀ m, IHProg m a := fun m e' m' a' he' _ adm' =>
    (joint rootStep ps ss ls _).2.1 e' m' a' he' (Nat.lt_succ_self _) adm'
  have hS : S0 e₁.state = S0 e₂.state := by rw [S0_eq, S0_eq, hsp]
  have hL : rL e₁.state = rL e₂.state := by rw [reg1 A₁, reg1 A₂]
  have hr := rA_same hsp
  have hhead : (enterTrace e₁.base 1216 e₁.state.sp 144 ++ preTr e₁.base e₁.state) =
      (enterTrace e₂.base 1216 e₂.state.sp 144 ++ preTr e₂.base e₂.state) := by
    rw [hb, hsp, preTr_eq e₂.base hS hL]
  have hmixL := L_same he₁ agree
  by_cases hd : (LevelRoot.L m₁ a).depth = depthSpine
  · have hd2 : (LevelRoot.L m₂ a).depth = depthSpine := by rw [hmixL]; exact hd
    obtain ⟨t₁, g₁, P₁, V₁, c₁, p₁, so₁, ms₁, q₁⟩ := shape_prog he₁ A₁ hd (ihProg m₁) w₁
    obtain ⟨t₂, g₂, P₂, V₂, c₂, p₂, so₂, ms₂, q₂⟩ := shape_prog he₂ A₂ hd2 (ihProg m₂) w₂
    have ent₂ := so₂.ent
    have adm₂' := so₂.adm
    rw [hr] at ent₂ adm₂'
    rw [q₁, q₂]
    refine SameEv.append (SameEv.of_eq hhead) (SameEv.append (SameEv.of_eq (by simp only [hS, hb]))
      (SameEv.append ?_ (midShape_same he₁ he₂ A₁ A₂ hb hs hsp agree ms₁ ms₂)))
    have ne : t₁.pc + 0x260#64 ≠ e₁.sha := by
      have h : t₁.pc + 0x260#64 = e₁.base + BitVec.ofNat 64 1920 := by rw [p₁.pc]; bv_omega
      rw [h]; exact local_ne_sha (by decide) A₁.placed
    refine SameEv.cons2 (show mkEvent e₁.sha (.bl 0x260#64) t₁ = mkEvent e₂.sha (.bl 0x260#64) t₂ by
      rw [← hs]; exact mkEvent_bl_congr (by rw [p₁.pc, p₂.pc, hb]) (by rw [p₁.sp, p₂.sp, hS]) ne) ?_
    have rs := prog_setup he₁ A₁ c₁ p₁
    have hdesc : AgreeOn (descriptorBytes m₁ a.desc) m₁ (fun p => t₁.mem.read8 p) :=
      rs.agree.mono fun p hp => Or.inl (Or.inl hp)
    have hmeas : MeasureP.measure4 (ProgressiveRoot.D (fun p => t₁.mem.read8 p) (ProgressiveCall.prArgs a (rA e₁.state)))
        (ProgressiveCall.prArgs a (rA e₁.state)).node .progressive <
        MeasureP.measure4 (LevelRoot.D m₁ a) a.node .root := by
      show MeasureP.measure4 (descriptorAt (fun p => t₁.mem.read8 p) a.desc) a.node .progressive <
        MeasureP.measure4 (descriptorAt m₁ a.desc) a.node .root
      rw [MeasureP.measure4_congr (D := descriptorAt m₁ a.desc) .progressive (workNeed_agree he₁.1.1 hdesc a.node)]
      exact MeasureP.measure4_root_prog _ _
    exact (ihP _ _ so₁.ent hmeas (calleeEnv e₁.base e₁.sha (.bl 0x260#64) t₁ (tP (rootLv m₁ a)))
      (calleeEnv e₂.base e₂.sha (.bl 0x260#64) t₂ (tP (rootLv m₂ a))) (fun p => t₂.mem.read8 p) g₁ g₂ P₁ P₂ ent₂ so₁.adm adm₂' hb hs
      (by rw [callee_sp, callee_sp, p₁.sp, p₂.sp, hS])
      (fun p hp => rdP_call he₁ he₂ A₁ A₂ c₁ p₁ c₂ p₂ hsp agree p hp) so₁.cw so₂.cw).1
  · have hd2 : ¬(LevelRoot.L m₂ a).depth = depthSpine := by rw [hmixL]; exact hd
    obtain ⟨t₁, g₁, P₁, V₁, c₁, p₁, so₁, ms₁, q₁⟩ := shape_sub he₁ A₁ hd (ihSub m₁) w₁
    obtain ⟨t₂, g₂, P₂, V₂, c₂, p₂, so₂, ms₂, q₂⟩ := shape_sub he₂ A₂ hd2 (ihSub m₂) w₂
    have ent₂ := so₂.ent
    have adm₂' := so₂.adm
    rw [hr] at ent₂ adm₂'
    rw [q₁, q₂]
    refine SameEv.append (SameEv.of_eq hhead) (SameEv.append (SameEv.of_eq (by simp only [hS, hb]))
      (SameEv.append (SameEv.append ?_ (SameEv.of_eq (by simp only [hS, hb])))
        (midShape_same he₁ he₂ A₁ A₂ hb hs hsp agree ms₁ ms₂)))
    have ne : t₁.pc + 0x7c#64 ≠ e₁.sha := by
      have h : t₁.pc + 0x7c#64 = e₁.base + BitVec.ofNat 64 1424 := by rw [p₁.pc]; bv_omega
      rw [h]; exact local_ne_sha (by decide) A₁.placed
    refine SameEv.cons2 (show mkEvent e₁.sha (.bl 0x7c#64) t₁ = mkEvent e₂.sha (.bl 0x7c#64) t₂ by
      rw [← hs]; exact mkEvent_bl_congr (by rw [p₁.pc, p₂.pc, hb]) (by rw [p₁.sp, p₂.sp, hS]) ne) ?_
    have rs := range_setup he₁ A₁ c₁ p₁
    have hdesc : AgreeOn (descriptorBytes m₁ a.desc) m₁ (fun p => t₁.mem.read8 p) :=
      rs.agree.mono fun p hp => Or.inl (Or.inl hp)
    have hmeas : MeasureP.measure4 (SubtreeRoot.D (fun p => t₁.mem.read8 p) (LevelRootCall.stArgs a (rA e₁.state)))
        (LevelRootCall.stArgs a (rA e₁.state)).node .subtree <
        MeasureP.measure4 (LevelRoot.D m₁ a) a.node .root := by
      show MeasureP.measure4 (descriptorAt (fun p => t₁.mem.read8 p) a.desc) a.node .subtree <
        MeasureP.measure4 (descriptorAt m₁ a.desc) a.node .root
      rw [MeasureP.measure4_congr (D := descriptorAt m₁ a.desc) .subtree (workNeed_agree he₁.1.1 hdesc a.node)]
      exact MeasureP.measure4_root_sub _ _
    exact (ihS _ _ so₁.ent hmeas (calleeEnv e₁.base e₁.sha (.bl 0x7c#64) t₁ (tS (rootLv m₁ a)))
      (calleeEnv e₂.base e₂.sha (.bl 0x7c#64) t₂ (tS (rootLv m₂ a))) (fun p => t₂.mem.read8 p) g₁ g₂ P₁ P₂ ent₂ so₁.adm adm₂' hb hs
      (by rw [callee_sp, callee_sp, p₁.sp, p₂.sp, hS])
      (fun p hp => rdS_call he₁ he₂ A₁ A₂ c₁ p₁ c₂ p₂ hsp agree p hp) so₁.cw so₂.cw).1

end Ssz.ARM64.ssz_level_root
