import SszProofs.ARM64.ssz_build_proof.PubCallV3

/-!
`ssz_build_proof` public trace: the part of `enter31` after the call of `ssz_value_level`
(`after_call`): the work store (`work_steps`) and the label-31 state of the first level of
a pass, from the facts of the slot block and of the call (`VIn`, `VOut`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

section
variable {e : Env} {m : Bytes} {a : Args}

/-- From the call of `ssz_value_level` to label 31 of the first level. -/
theorem after_call (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P : Nat} {t u f : State} {evs : List Event} (h : At30 e m a P t) (vi : VIn e.base e.state t u)
    (vo : VOut e m a u f evs) :
    ∃ g, Seg e.base e.sha (ret e) f g (workTr e.base e.state) ∧
      At31 e m a P (a.scratch + 160) (a.scratch + 256) (descriptorAt m a.type).root
        (Ssz.Proofs.Reference.MerkleLinks.topSlot m a.type a.value) 0 [] g ∧
      HoldsLevel (fun p => g.mem.read8 p) (a.scratch + scrLevel)
        (Ssz.Reference.valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root
          (Ssz.Proofs.Reference.MerkleLinks.topSlot m a.type a.value)) := by
  have r := room A
  have hf := (scr_fit he).1
  have b := big328 he big
  have bf := br_fit he
  have ss := scr_stack he A
  have kp : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → MerkleRec.Kept j := fun j h1 h2 => Or.inr ⟨h1, h2⟩
  have x23f : f.readReg64 (.gpr 23#5) = rS e.state := by
    rw [vo.regs 23#5 (kp _ (by decide) (by decide)), vi.kept 23#5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h.x23]
  have scrW : ∀ k, k < 328 → writable m a (BitVec.ofNat 64 (a.scratch + k)) := fun k hk => by
    right; unfold scratchBytes Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega
  have wA_eq : wA e.state + 0#64 = BitVec.ofNat 64 (a.scratch + 256) := by
    rw [BitVec.add_zero, wA, show ((0x100#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 256 from rfl, rS_add A]
  have rS0 : rS e.state + 0#64 = BitVec.ofNat 64 a.scratch := by rw [BitVec.add_zero, reg3 A]
  obtain ⟨g, s3, c3, wo⟩ := work_steps (ret := ret e) vo.ctx vo.pc x23f
    (canRead_range f.mem (rS e.state) 8 0 8 (le_refl _) fun k hk => (vo.ctx.keep _).1 (by
      have hs := scr_fit he
      rw [m0_eq, reg3 A, ofNat_add64]
      refine enter_canRead _ _ _ _ 1 (A.readPerm _ (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega))
    (canWrite_range f.mem (wA e.state) 8 0 8 (le_refl _) fun k hk => by
        rw [(vo.ctx.keep _).2, m0_eq, enter_canWrite, wA,
          show ((0x100#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 256 from rfl, rS_add A, ofNat_add64,
          Nat.add_assoc]
        exact (A.writePerm _ (scrW (256 + k) (by omega))).2)
    (fun p hp => by
      rw [wA_eq, within_nat_iff (by omega)] at hp
      left; right; unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega)
  obtain ⟨_, _, _, _, hBS, _, _, _, _, _⟩ := id he
  have S0N := S0_toNat r.1
  have hsp := e.state.sp.isLt
  -- the bytes of `g` are those of `t` off the level, the work word and the slot words
  have chain : ∀ p, ¬Ssz.Layout.Within (a.scratch + scrLevel) levelSize p →
      ¬Ssz.Layout.Within (a.scratch + 256) 8 p → ¬Within (S0 e.state + BitVec.ofNat 64 96) 8 p →
      ¬Within (S0 e.state + BitVec.ofNat 64 104) 8 p → ¬Within (S0 e.state + BitVec.ofNat 64 112) 8 p →
      g.mem.read8 p = t.mem.read8 p := by
    intro p nl nw n96 n104 n112
    rw [wo.mem, wA_eq, read8_write64_out _ _ _ _ (by rw [within_nat_iff (by omega)]; exact nw), vo.kept p nl,
      vi.mem]
    unfold memV
    rw [read8_write64_out _ _ _ _ n112, read8_write64_out _ _ _ _ n104, read8_write64_out _ _ _ _ n96]
  have slotNS : ∀ p, ¬stack e p → ∀ c, c + 8 ≤ 192 → ¬Within (S0 e.state + BitVec.ofNat 64 c) 8 p :=
    fun p ns c hc hw => ns (frame_within A hc hw)
  have scrNS : ∀ p, a.scratch ≤ p.toNat → p.toNat < a.scratch + scratchSize m a.scratch → ¬stack e p :=
    fun p h1 h2 => notStack A (Or.inr (Or.inr (by unfold scratchBytes Ssz.Layout.Within; omega)))
  have chainK : ∀ p, SetKeep m a (e.base.toNat + 8400) p → g.mem.read8 p = t.mem.read8 p := by
    intro p hp
    have q := setKeep_scr he A hp
    have ns := setKeep_ns he A big hp
    exact chain p (fun hw => q (by unfold Ssz.Layout.Within scrLevel levelSize at hw; omega))
      (fun hw => q (by unfold Ssz.Layout.Within at hw; omega)) (slotNS p ns 96 (by omega))
      (slotNS p ns 104 (by omega)) (slotNS p ns 112 (by omega))
  have chainS : ∀ p, Ssz.Layout.Within (a.scratch + 160) 96 p → g.mem.read8 p = f.mem.read8 p := by
    intro p hp
    rw [wo.mem, wA_eq, read8_write64_out _ _ _ _ (by
      rw [within_nat_iff (by omega)]; unfold Ssz.Layout.Within at hp ⊢; omega)]
  have chainB : ∀ p, Ssz.Layout.Within a.branch (branchSize m a.branch) p → g.mem.read8 p = t.mem.read8 p := by
    intro p hp
    have ns := notStack A (Or.inr (Or.inl hp))
    unfold Ssz.Layout.Apart at hBS
    exact chain p (fun hw => by unfold Ssz.Layout.Within at hw hp; simp only [scrLevel, levelSize] at hw; omega)
      (fun hw => by unfold Ssz.Layout.Within at hw hp; omega) (slotNS p ns 96 (by omega))
      (slotNS p ns 104 (by omega)) (slotNS p ns 112 (by omega))
  -- the work size word
  have rdScr : f.mem.read64 (rS e.state + 0#64) = BitVec.ofNat 64 (scratchSize m a.scratch) := by
    have q : u64At (fun p => f.mem.read8 p) a.scratch = u64At m a.scratch := by
      apply u64At_same
      intro i hi
      have hw : Ssz.Layout.Within a.scratch 8 (addr (a.scratch + i)) := within_addr _ _ _ hi (by omega)
      have hk : SetKeep m a (e.base.toNat + 8400) (addr (a.scratch + i)) :=
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hw))))
      have ns := setKeep_ns he A big hk
      show f.mem.read8 _ = m _
      rw [vo.kept _ (fun hl => by unfold Ssz.Layout.Within at hl hw; simp only [scrLevel, levelSize] at hl; omega),
        vi.mem]
      unfold memV
      rw [read8_write64_out _ _ _ _ (slotNS _ ns 112 (by omega)), read8_write64_out _ _ _ _ (slotNS _ ns 104 (by omega)),
        read8_write64_out _ _ _ _ (slotNS _ ns 96 (by omega))]
      exact (h.keep _ hk).trans (mC_readable he A big (Or.inr (Or.inr (Or.inr (Or.inl hw)))))
    rw [rS0, read64_u64At (fun p => f.mem.read8 p) f.mem (fun _ => rfl), q]
    rfl
  have hwork : HoldsU64 (fun p => g.mem.read8 p) (a.scratch + scrWork) (scratchSize m a.scratch - scrWork) := by
    refine ⟨by unfold scrWork; omega, ?_⟩
    rw [u64At_read64 _ g.mem (fun _ => rfl), wo.mem, show a.scratch + scrWork = a.scratch + 256 from rfl, ← wA_eq,
      read64_write64_same, rdScr, show ((0x100#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 256 from rfl]
    have hs := (scr_fit he).1
    rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    unfold scrWork; omega
  have hlev : HoldsLevel (fun p => g.mem.read8 p) (a.scratch + scrLevel)
      (Ssz.Reference.valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root
        (Ssz.Proofs.Reference.MerkleLinks.topSlot m a.type a.value)) :=
    holds_same vo.level (sameBytes_of_agree (fun p hp => chainS p (by
      unfold Ssz.Layout.Within at hp ⊢; simp only [scrLevel] at hp; omega)) (by unfold scrLevel; omega))
  have stt := BuildProofCall.initState he big hlev hwork
  have rg : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 27#5 → j ≠ 28#5 → j.toNat ≠ 0 → j.toNat ≠ 1 → j.toNat ≠ 2 →
      j.toNat ≠ 3 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 20#5 → 19 ≤ j.toNat → j.toNat ≤ 29 →
      g.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    intro j h9 h27 h28 h0 h1 h2 h3 h10 h11 h20 l1 l2
    rw [wo.kept j h9 h27 h28, vo.regs j (kp j l1 l2), vi.kept j h0 h1 h2 h3 h10 h11 h20]
  refine ⟨g, s3, ⟨⟨c3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.p01, ?_, stt, Nat.zero_le _, fun _ => rfl,
      fun _ k hk => absurd hk (by simp)⟩, wo.pc⟩, hlev⟩
  · rw [rg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h.x19]
  · rw [wo.kept 20#5 (by decide) (by decide) (by decide), vo.regs 20#5 (kp _ (by decide) (by decide)), vi.x20,
      show ((0x0a0#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 160 from rfl, rS_add A]
  · rw [rg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h.x21]
  · rw [rg 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h.x22]
  · rw [rg 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h.x23]
  · rw [rg 24#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h.x24]
  · rw [rg 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h.x25]
  · rw [rg 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h.x26]
  · rw [wo.x27]
  · rw [wo.x28]; exact (BitVec.add_zero (wA e.state)).symm.trans wA_eq
  · intro p hp
    show g.mem.read8 p = mC e p
    rw [chainK p hp]; exact h.keep p hp
  · rw [← h.pass]
    refine read64_congr fun k hk => ?_
    have w1 := within_offset (S0 e.state + BitVec.ofNat 64 152) k 8 hk (by omega)
    have q := (within_S0 A (c := 152) (n := 8) (by omega) _).mp w1
    have st := frame_within A (c := 152) (k := 8) (by omega) w1
    refine chain _ (fun hl => ?_) (fun hw => ?_) (fun hw => ?_) (fun hw => ?_) (fun hw => ?_)
    · unfold Ssz.Layout.Within scrLevel levelSize at hl
      exact scrNS _ (by omega) (by omega) st
    · unfold Ssz.Layout.Within at hw
      exact scrNS _ (by omega) (by omega) st
    · have := (within_S0 A (c := 96) (n := 8) (by omega) _).mp hw; omega
    · have := (within_S0 A (c := 104) (n := 8) (by omega) _).mp hw; omega
    · have := (within_S0 A (c := 112) (n := 8) (by omega) _).mp hw; omega
  · intro hP
    obtain ⟨h8, h16, hb⟩ := h.head hP
    have sb : SameBytes (fun p => t.mem.read8 p) (fun p => g.mem.read8 p) (a.branch + 8) 16 :=
      sameBytes_of_agree (fun p hp => chainB p (by unfold Ssz.Layout.Within at hp ⊢; omega)) (by omega)
    refine ⟨⟨h8.1, by rw [u64At_same (sb_sub sb (Nat.le_refl _) (by omega))]; exact h8.2⟩, ⟨h16.1, ?_⟩, hb⟩
    have q := u64_in sb 8 (by omega)
    rw [show a.branch + 8 + 8 = a.branch + 16 by omega] at q
    rw [q]; exact h16.2


/-- The slot block (2684 to 2728): exact events `slotTr`. -/
theorem slot_all (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P : Nat} {t : State} (h : At30 e m a P t) :
    ∃ u, Seg e.base e.sha (ret e) t u (slotTr e.base e.state) ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u ∧ VIn e.base e.state t u := by
  have r := room A
  have b := big328 he big
  exact slot_steps (ret := ret e) h.ctx h.pc h.x19 h.x21 h.x23 h.x25 (al0 A)
    (fun k hk => by
      have e1 : S0 e.state + 96#64 + BitVec.ofNat 64 k =
          e.state.sp + (0 - BitVec.ofNat 64 192) + BitVec.ofNat 64 (96 + k) := by
        rw [S0_eq', BitVec.ofNat_add, ← BitVec.add_assoc]
      unfold m0; rw [m0_eq, enter_canWrite, e1]
      exact (A.stackPerm _ (frame_byte A (by omega))).2)
    (fun p hp => Or.inr (Or.inr hp)) (rdNode he A (k := 24) (by omega))

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- Label 30 to label 31 of the first level, in both runs. -/
theorem Pr.top (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) {P : Nat} {t₁ t₂ : State}
    (h₁ : At30 e₁ m₁ a P t₁) (h₂ : At30 e₂ m₂ a P t₂) :
    ∃ g₁ g₂, Two e₁ e₂ t₁ g₁ t₂ g₂ ∧
      At31 e₁ m₁ a P (a.scratch + 160) (a.scratch + 256) (descriptorAt m₁ a.type).root
        (Ssz.Proofs.Reference.MerkleLinks.topSlot m₁ a.type a.value) 0 [] g₁ ∧
      At31 e₂ m₂ a P (a.scratch + 160) (a.scratch + 256) (descriptorAt m₂ a.type).root
        (Ssz.Proofs.Reference.MerkleLinks.topSlot m₂ a.type a.value) 0 [] g₂ ∧
      HoldsLevel (fun p => g₁.mem.read8 p) (a.scratch + scrLevel)
        (Ssz.Reference.valueLevel (descriptorAt m₁ a.type) m₁ (descriptorAt m₁ a.type).root
          (Ssz.Proofs.Reference.MerkleLinks.topSlot m₁ a.type a.value)) ∧
      HoldsLevel (fun p => g₂.mem.read8 p) (a.scratch + scrLevel)
        (Ssz.Reference.valueLevel (descriptorAt m₂ a.type) m₂ (descriptorAt m₂ a.type).root
          (Ssz.Proofs.Reference.MerkleLinks.topSlot m₂ a.type a.value)) := by
  have V := pr.vals
  obtain ⟨u₁, s₁, c₁, vi₁⟩ := slot_all pr.he₁ pr.A₁ big₁ h₁
  obtain ⟨u₂, s₂, c₂, vi₂⟩ := slot_all pr.he₂ pr.A₂ big₂ h₂
  rw [V.slotTr_eq] at s₂
  obtain ⟨f₁, f₂, evs₁, evs₂, T, vo₁, vo₂⟩ := pr.callV big₁ big₂ h₁ h₂ c₁ c₂ vi₁ vi₂
  obtain ⟨g₁, w₁, a₁, hl₁⟩ := after_call pr.he₁ pr.A₁ big₁ h₁ vi₁ vo₁
  obtain ⟨g₂, w₂, a₂, hl₂⟩ := after_call pr.he₂ pr.A₂ big₂ h₂ vi₂ vo₂
  rw [V.workTr_eq] at w₂
  exact ⟨g₁, g₂, (Two.of_eq s₁ s₂).trans (T.trans (Two.of_eq w₁ w₂)), a₁, a₂, hl₁, hl₂⟩

end

end Ssz.ARM64.ssz_build_proof
