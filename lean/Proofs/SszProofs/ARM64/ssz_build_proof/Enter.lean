import SszProofs.ARM64.ssz_build_proof.Loop

/-!
`ssz_build_proof`: from label 30 of any pass to label 31 of its first level (`enter31`):
the slot (2684 to 2728), the BL to `ssz_value_level` (2732), the work (2736 to 2752).
`setKeep_scr`, `setKeep_br`: a `SetKeep` byte is outside `scratch[160, size)` and outside
`branch[8, size)`, the bytes the loop writes.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A `SetKeep` byte is outside `scratch[160, size)`. -/
theorem setKeep_scr (he : entry m a) (A : Adm e m a) {p : BitVec 64}
    (hp : SetKeep m a (e.base.toNat + 8400) p) :
    ¬(a.scratch + 160 ≤ p.toNat ∧ p.toNat < a.scratch + scratchSize m a.scratch) := by
  have hf := (scr_fit he).1
  have tb : textBytes = 10480 := rfl
  obtain ⟨_, _, _, _, hBS, _, ⟨hS1, hS2⟩, _, hSG, _⟩ := id he
  rintro ⟨h1, h2⟩
  rcases hp with hp | hp | hp | hp
  · rcases hp with hp | hp | hp | hp | hp
    · have hd : Ssz.Layout.Within a.type (descriptorAt m a.type).size p := hp
      unfold Ssz.Layout.Within at hd; unfold Ssz.Layout.Apart at hS1; omega
    · exact hS2 p hp (by unfold Ssz.Layout.Within; omega)
    · unfold Ssz.Layout.Within at hp; unfold Ssz.Layout.Apart at hSG; omega
    · unfold Ssz.Layout.Within at hp; omega
    · unfold Ssz.Layout.Within at hp; unfold Ssz.Layout.Apart at hBS; omega
  · unfold Ssz.Layout.Within scrSha at hp; omega
  · unfold Ssz.Layout.Within BuildProofCall.ctxOf scrCtx at hp; omega
  · apply A.dataApart p (Or.inr (by unfold scratchBytes Ssz.Layout.Within; omega))
    left; unfold Ssz.Layout.Within at hp ⊢; rw [tb]; omega

/-- A `SetKeep` byte is outside `branch[8, size)`. -/
theorem setKeep_br (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {p : BitVec 64} (hp : SetKeep m a (e.base.toNat + 8400) p) :
    ¬(a.branch + 8 ≤ p.toNat ∧ p.toNat < a.branch + branchSize m a.branch) := by
  have hf := (scr_fit he).1
  have b := big_size he big
  have tb : textBytes = 10480 := rfl
  obtain ⟨_, _, _, _, hBS, ⟨hB1, hB2⟩, _, hBG, _, _⟩ := id he
  rintro ⟨h1, h2⟩
  rcases hp with hp | hp | hp | hp
  · rcases hp with hp | hp | hp | hp | hp
    · have hd : Ssz.Layout.Within a.type (descriptorAt m a.type).size p := hp
      unfold Ssz.Layout.Within at hd; unfold Ssz.Layout.Apart at hB1; omega
    · exact hB2 p hp (by unfold Ssz.Layout.Within; omega)
    · unfold Ssz.Layout.Within at hp; unfold Ssz.Layout.Apart at hBG; omega
    · unfold Ssz.Layout.Within at hp; unfold Ssz.Layout.Apart at hBS; omega
    · unfold Ssz.Layout.Within at hp; omega
  · unfold Ssz.Layout.Within scrSha at hp; unfold Ssz.Layout.Apart at hBS; omega
  · unfold Ssz.Layout.Within BuildProofCall.ctxOf scrCtx at hp; unfold Ssz.Layout.Apart at hBS; omega
  · apply A.dataApart p (Or.inl (by unfold Ssz.Layout.Within; omega))
    left; unfold Ssz.Layout.Within at hp ⊢; rw [tb]; omega

/-- A word of the root node, readable after ENTER and outside `Wall`. -/
theorem rdNode (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 72) :
    RdOk (s0 e.state) (Wall e m a) (nodeA e.state + BitVec.ofNat 64 k) := by
  have hn := node_in he
  have hf := (dfacts he).2.1
  rw [nodeA_val he A, ofNat_add64]
  have hd : ∀ p, Ssz.Layout.Within (nodeN m a + k) 8 p → Ssz.Layout.Within a.type (descriptorAt m a.type).size p := by
    intro p hp; unfold Ssz.Layout.Within at *; omega
  refine rdok0 A (by omega) (fun p hp => Or.inl (hd p hp)) (fun p hp => ?_)
  exact notWr A (le_refl _) (desc_nw he (hd p hp)) (notStack A (Or.inl (Or.inl (hd p hp))))

theorem big328 (he : entry m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    328 ≤ scratchSize m a.scratch := by
  have h1 := (BuildProofCall.size_ge he big).2.2
  have h2 := work_need_ge he.1.1 (BuildProofCall.top_valid he).1
  omega

theorem good_slot (he : entry m a) (A : Adm e m a) : GoodB e m a (slotTr e.base e.state) := by
  apply good_of_own
  intro ev hev
  simp only [slotTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_frame A (c := 96) (by omega)
  · exact ok_frame A (c := 104) (by omega)
  · exact ok_node he A (k := 24) (by omega)
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_frame A (c := 112) (by omega)
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A

theorem good_work (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    GoodB e m a (workTr e.base e.state) := by
  have hf := (scr_fit he).1
  have b := big328 he big
  apply good_of_own
  intro ev hev
  simp only [workTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl
  · exact ok_pev A
  · exact ok_size he A
  · exact ok_pev A
  · rw [BitVec.add_zero, wA, show ((0x100#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 256 from rfl, rS_add A]
    refine ok_wr A (by omega) fun p hp => ?_
    right; unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega
  · exact ok_pev A

/-- From label 30 of pass `P` to label 31 of its first level. -/
theorem enter31 (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P : Nat} {t : State} (h : At30 e m a P t) :
    ∃ g L, Seg e.base e.sha (ret e) t g L ∧ GoodB e m a L ∧ L.length ≤ 78 ∧
      At31 e m a P (a.scratch + 160) (a.scratch + 256) (descriptorAt m a.type).root
        (Ssz.Proofs.Reference.MerkleLinks.topSlot m a.type a.value) 0 [] g := by
  have r := room A
  have hf := (scr_fit he).1
  have b := big328 he big
  have bf := br_fit he
  have ss := scr_stack he A
  obtain ⟨u, s1, c1, vi⟩ := slot_steps (ret := ret e) h.ctx h.pc h.x19 h.x21 h.x23 h.x25 (al0 A)
    (fun k hk => by
      have e1 : S0 e.state + 96#64 + BitVec.ofNat 64 k =
          e.state.sp + (0 - BitVec.ofNat 64 192) + BitVec.ofNat 64 (96 + k) := by
        rw [S0_eq', BitVec.ofNat_add, ← BitVec.add_assoc]
      unfold m0; rw [m0_eq, enter_canWrite, e1]
      exact (A.stackPerm _ (frame_byte A (by omega))).2)
    (fun p hp => Or.inr (Or.inr hp)) (rdNode he A (k := 24) (by omega))
  obtain ⟨f, evs, s2, vo⟩ := call_v (ret := ret e) he A big h c1 vi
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
  refine ⟨g, _, s1.trans (s2.trans s3), (good_slot he A).append (vo.good.append (good_work he A big)), ?_,
    ⟨⟨c3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.p01, ?_, stt, Nat.zero_le _, fun _ => rfl,
      fun _ k hk => absurd hk (by simp)⟩, wo.pc⟩⟩
  · have := vo.steps
    simp only [List.length_append, List.length_cons, slotTr, workTr, List.length_nil]
    omega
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

end

end Ssz.ARM64.ssz_build_proof
