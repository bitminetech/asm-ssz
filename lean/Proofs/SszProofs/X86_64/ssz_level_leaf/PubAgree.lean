import SszProofs.X86_64.ssz_level_leaf.PubCallR
import SszProofs.X86_64.ssz_child_level.PublicNarrow

/-! Agreement of the two runs of `ssz_level_leaf` at its two call memories, and the callee
facts of the `ssz_level_root` call at measure `n`.

- `la_same`: the `ssz_level_root` arguments (the child's node and slot) are the same in two
  memories that agree on `RdL`.
- `rdC_agree`: the two `ssz_child_level` call memories agree on `RdC`: every byte of it is
  off the stack and keeps its entry value.
- `rdR_agree`: the two `ssz_level_root` call memories agree on `RdR`: the shared bytes and
  the child's slot span keep their entry values; the child `Level` (80 bytes at `work + 8`)
  holds `childLevel` of the same arguments in both (`holdsLevel_bytes`).
- `root_ok`: `EqualAt`, bounds, entry and measure of the `ssz_level_root` call (as
  `leaf_case`). -/
set_option linter.constructorNameAsVariable false

namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LeafCall Ssz.Proofs.Reference.Frame
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

/-- Equal little-endian numbers: equal bytes. -/
theorem readLE_bytes_eq (M M' : Crypto.Baseline.Memory) : ∀ (w A : Nat), readLE M A w = readLE M' A w →
    ∀ i < w, M (addr (A + i)) = M' (addr (A + i))
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | w + 1, A, h, i, hi => by
    simp only [readLE] at h
    have b1 : (byteAt M A).toNat < 256 := UInt8.toNat_lt _
    have b2 : (byteAt M' A).toNat < 256 := UInt8.toNat_lt _
    have hb : (byteAt M A).toNat = (byteAt M' A).toNat := by omega
    have hr : readLE M (A + 1) w = readLE M' (A + 1) w := by omega
    rcases i with _ | i
    · have := UInt8.toNat_inj.mp hb
      simp only [byteAt] at this
      simpa using this
    · have := readLE_bytes_eq M M' w (A + 1) hr i (by omega)
      rwa [show A + 1 + i = A + (i + 1) by omega] at this

/-- Two memories that hold one `Level` at `A` have the same 80 bytes there. -/
theorem holdsLevel_bytes {M M' : Crypto.Baseline.Memory} {A : Nat} {l : Level} (h : HoldsLevel M A l)
    (h' : HoldsLevel M' A l) : ∀ i < 80, M (addr (A + i)) = M' (addr (A + i)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h'
  intro i hi
  have g : ∀ d, u64At M (A + d) = u64At M' (A + d) → d ≤ i → i < d + 8 → M (addr (A + i)) = M' (addr (A + i)) :=
    fun d hd h1 h2 => by
      have := readLE_bytes_eq M M' 8 (A + d) hd (i - d) (by omega)
      rwa [show A + d + (i - d) = A + i by omega] at this
  by_cases c0 : i < 8
  · exact g 0 (by rw [Nat.add_zero]; exact h0.2.trans k0.2.symm) (by omega) (by omega)
  by_cases c1 : i < 16
  · exact g 8 (h1.2.trans k1.2.symm) (by omega) (by omega)
  by_cases c2 : i < 24
  · exact g 16 (h2.2.trans k2.2.symm) (by omega) (by omega)
  by_cases c3 : i < 32
  · exact g 24 (h3.2.trans k3.2.symm) (by omega) (by omega)
  by_cases c4 : i < 40
  · exact g 32 (h4.2.trans k4.2.symm) (by omega) (by omega)
  by_cases c5 : i < 48
  · exact g 40 (h5.2.trans k5.2.symm) (by omega) (by omega)
  by_cases c6 : i < 56
  · exact g 48 (h6.2.trans k6.2.symm) (by omega) (by omega)
  by_cases c7 : i < 64
  · exact g 56 (h7.2.trans k7.2.symm) (by omega) (by omega)
  by_cases c8 : i < 72
  · exact g 64 (h8.2.trans k8.2.symm) (by omega) (by omega)
  · exact g 72 (h9.2.trans k9.2.symm) (by omega) (by omega)

variable {a : Args}

/-- The slot agreement of two memories that agree on `RdL`. -/
theorem slotAgreeL {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) :
    SlotAgree m₁ m₂ a.desc a.node a.slot :=
  ⟨ent.1.1, ent.2.1.1, fun p hp => (ag p (Or.inl (Or.inl hp))).symm,
    fun p hp => (ag p (Or.inr (Or.inr (Or.inr hp)))).symm⟩

theorem L_same {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) : L m₂ a = L m₁ a := by
  have lf : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  exact Frame.levelAt_same (Frame.sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inl hp))).symm) (by omega))

theorem idx_same {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) : idx m₂ a = idx m₁ a :=
  Frame.u64At_same (Frame.sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inr (Or.inl hp)))).symm) ent.2.2.2.2.2.1)

/-- The child's node and slot are the same. -/
theorem childOf_same {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) :
    childOf m₂ a = childOf m₁ a := by
  unfold childOf
  rw [L_same ent ag, idx_same ent ag]
  exact Frame.childSlot_frame (slotAgreeL ent ag) ent.2.1 ent.2.2.2.2.2.2.1

theorem la_same {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) : la m₂ a = la m₁ a := by
  unfold la; rw [childOf_same ent ag]

/-- The child `Level` is the same. -/
theorem childLevel_same' {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p)
    (hm : (L m₁ a).mode ≠ modePacked) :
    childLevel (D m₂ a) m₂ (L m₂ a) (idx m₂ a) = childLevel (D m₁ a) m₁ (L m₁ a) (idx m₁ a) := by
  rw [L_same ent ag, idx_same ent ag]
  exact Frame.childLevel_frame (slotAgreeL ent ag) ent.2.1 hm ent.2.2.2.2.2.2.1

/-- The bytes of `RdL` are off the stack in both runs. -/
theorem rdL_ns {e₁ e₂ : Env} {m₁ : Bytes} {N₁ : Nat} (h₁ : Setup e₁ m₁ a N₁) (E : SameEnv e₁ e₂) {p : Address}
    (hp : RdL m₁ a p) : ¬stack e₁ p ∧ ¬stack e₂ p := by
  have n1 := h₁.readable_not_stack (rdL_readable hp)
  exact ⟨n1, fun st => n1 ((E.stack p).mpr st)⟩

/-- The two `ssz_child_level` call memories agree on `RdC`. -/
theorem rdC_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) {v₁ v₂ : Cpu} (c₁ : AtC e₁ m₁ a v₁)
    (c₂ : AtC e₂ m₂ a v₂) : ∀ p, ssz_child_level.RdC (mcC v₁) (clArgs a) p → mcC v₁ p = mcC v₂ p := by
  have ent := h₁.entry
  have hv : DescriptorValid m₁ a.desc := ent.1.1
  have cf : a.ctx + 64 ≤ 2 ^ 64 := ent.1.2.2.1
  have off : ∀ p, RdL m₁ a p → mcC v₁ p = mcC v₂ p := by
    intro p hp
    obtain ⟨n1, n2⟩ := rdL_ns h₁ E hp
    rw [h₁.mcC_off v₁ c₁ p n1, h₂.mcC_off v₂ c₂ p n2, ag p hp]
  have ag1 : AgreeOn (readable m₁ a) m₁ (mcC v₁) := fun p hp => h₁.mcC_off v₁ c₁ p (h₁.readable_not_stack hp)
  have hps : pubShared (mcC v₁) a.ctx a.desc = pubShared m₁ a.ctx a.desc :=
    pubShared_frame hv cf (ag1.mono fun p hp => Or.inl (pubShared_shared hp))
  have hA : SlotAgree m₁ (mcC v₁) a.desc a.node a.slot :=
    ⟨hv, ent.2.1.1, ag1.mono fun p hp => Or.inl (Or.inl hp), ag1.mono fun p hp => Or.inr (Or.inr (Or.inr hp))⟩
  intro p hp
  rcases hp with ps | lv | ix | sp
  · have ps' : pubShared (mcC v₁) a.ctx a.desc p := ps
    rw [hps] at ps'
    exact off p (Or.inl ps')
  · exact off p (Or.inr (Or.inl lv))
  · exact off p (Or.inr (Or.inr (Or.inl ix)))
  · have sp' : slotSpan (descriptorAt (mcC v₁) a.desc) (mcC v₁) a.node a.slot p := sp
    rw [hA.slotSame.span] at sp'
    exact off p (Or.inr (Or.inr (Or.inr sp')))

/-- The two `ssz_level_root` call memories agree on `RdR`. -/
theorem rdR_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) (hm : (L m₁ a).mode ≠ modePacked)
    (hg : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = false)
    {u₁ u₂ : Cpu} (c₁ : AtR e₁ m₁ a u₁) (c₂ : AtR e₂ m₂ a u₂) :
    ∀ p, RdR (mcR u₁) (la m₁ a) p → mcR u₁ p = mcR u₂ p := by
  have ent := h₁.entry
  have hv : DescriptorValid m₁ a.desc := ent.1.1
  have cf : a.ctx + 64 ≤ 2 ^ 64 := ent.1.2.2.1
  have hk : idx m₁ a < (L m₁ a).count := ent.2.2.2.2.2.2.1
  have hm₂ : (L m₂ a).mode ≠ modePacked := by rw [L_same ent ag]; exact hm
  obtain ⟨_, _, _, _, wS₁, wV₁⟩ := h₁.work_imp hm
  obtain ⟨_, _, _, _, wS₂, wV₂⟩ := h₂.work_imp hm₂
  have lS₁ : ApartFromShared m₁ a.ctx a.desc a.level levelSize := h₁.entry.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lS₂ : ApartFromShared m₂ a.ctx a.desc a.level levelSize := h₂.entry.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lV₁ : ApartFromValue (D m₁ a) m₁ a.node a.slot a.level levelSize := h₁.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lV₂ : ApartFromValue (D m₂ a) m₂ a.node a.slot a.level levelSize := h₂.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSA := slotAgreeL ent ag
  -- the shared bytes
  have hps₂ : pubShared m₂ a.ctx a.desc = pubShared m₁ a.ctx a.desc :=
    pubShared_frame hv cf (fun p hp => (ag p (Or.inl hp)).symm)
  have r1 : ∀ p, pubShared m₁ a.ctx a.desc p → mcR u₁ p = m₁ p := fun p hp =>
    h₁.mcR_m u₁ c₁ hm p (rdL_ns h₁ E (Or.inl hp)).1 (shared_not wS₁ (pubShared_shared hp))
      (shared_not lS₁ (pubShared_shared hp))
  have shared : ∀ p, pubShared m₁ a.ctx a.desc p → mcR u₁ p = mcR u₂ p := by
    intro p hp
    have hp₂ : pubShared m₂ a.ctx a.desc p := by rw [hps₂]; exact hp
    rw [r1 p hp, h₂.mcR_m u₂ c₂ hm₂ p (rdL_ns h₁ E (Or.inl hp)).2 (shared_not wS₂ (pubShared_shared hp₂))
      (shared_not lS₂ (pubShared_shared hp₂)), ag p (Or.inl hp)]
  -- the parent's slot span
  have span : ∀ p, slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot p → mcR u₁ p = mcR u₂ p := by
    intro p hp
    have hp₂ : slotSpan (D m₂ a) m₂ a.node a.slot p := by
      rw [show D m₂ a = descriptorAt m₂ a.desc from rfl, hSA.slotSame.span]; exact hp
    rw [h₁.mcR_m u₁ c₁ hm p (rdL_ns h₁ E (Or.inr (Or.inr (Or.inr hp)))).1 (wV₁ p hp) (lV₁ p hp),
      h₂.mcR_m u₂ c₂ hm₂ p (rdL_ns h₁ E (Or.inr (Or.inr (Or.inr hp)))).2 (wV₂ p hp₂) (lV₂ p hp₂),
      ag p (Or.inr (Or.inr (Or.inr hp)))]
  -- the child level
  have rs₁ := h₁.root_setup u₁ c₁ hm
  have hold₁ := rs₁.child
  have hold₂ := (h₂.root_setup u₂ c₂ hm₂).child
  rw [childLevel_same' ent ag hm] at hold₂
  have lvb := holdsLevel_bytes hold₁ hold₂
  -- the child's slot span lies in the parent's
  have hA : SlotAgree m₁ (mcR u₁) a.desc a.node a.slot := ⟨hv, ent.2.1.1, rs₁.agree.desc, rs₁.span⟩
  obtain ⟨_, hcv, hcs⟩ := ChildPositions.child_slot_any m₁ a.desc a.node a.slot (L m₁ a) (idx m₁ a) hv ent.2.1 hm hk hg
  generalize hcj : ChildSlot.childSlot (descriptorAt m₁ a.desc) m₁ (L m₁ a) (idx m₁ a) = cj at hcv hcs
  have hC := hA.sub cj.1 cj.2 hcv hcs
  have hps₁ : pubShared (mcR u₁) a.ctx a.desc = pubShared m₁ a.ctx a.desc := pubShared_frame hv cf r1
  intro p hp
  rcases hp with ps | lv | sp
  · have ps' : pubShared (mcR u₁) a.ctx a.desc p := ps
    rw [hps₁] at ps'
    exact shared p ps'
  · have lv' : Within (leafChildLevelAt a.work) 80 p := lv
    unfold Within at lv'
    have pe : p = addr (leafChildLevelAt a.work + (p.toNat - leafChildLevelAt a.work)) := by
      apply BitVec.eq_of_toNat_eq; simp only [addr]
      rw [toNat_ofNat_lt (by have := p.isLt; omega)]; omega
    rw [pe]
    exact lvb _ (by omega)
  · have hn : (la m₁ a).node = (childOf m₁ a).1 := by simp only [la, lrArgs]
    have hs : (la m₁ a).slot = (childOf m₁ a).2 := by simp only [la, lrArgs]
    have hd : (la m₁ a).desc = a.desc := by simp only [la, lrArgs]
    have hco : childOf m₁ a = ChildSlot.childSlot (descriptorAt m₁ a.desc) m₁ (L m₁ a) (idx m₁ a) := by
      unfold childOf D; rfl
    unfold Ssz.Contract.LevelRoot.D at sp
    rw [hd, hn, hs, hco, hcj, hC.slotSame.span] at sp
    apply span p
    apply hcs p
    exact sp

end Ssz.X86_64.ssz_level_leaf

namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Contract.L0 Ssz.Layout Ssz.Reference MerkleRec
  Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

/-- The callee facts of the `ssz_level_root` call at measure `n` (as in `leaf_case`). -/
theorem root_ok (J : ∀ n, Joint n) (n : Nat) (m : Bytes) (a : LevelLeaf.Args) (ent : LevelLeaf.entry m a)
    (hμ : Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (LevelLeaf.D m a) a.node .leaf < n + 1)
    (hm : (LevelLeaf.L m a).mode ≠ modePacked)
    (hg : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = false) (mc : Bytes)
    (hs : Ssz.Proofs.Reference.CallSite.LeafCall.RootSetup m mc a) :
    LocalCall.EqualAt (withBC LevelRoot.spec bRoot) .x86_64 stRoot (Root.machineAt bRoot) mc (la m a) ∧
    bRoot mc (la m a) + 64 ≤ bLeaf m a ∧
    stRoot mc (la m a) ≤ Ssz.Proofs.Reference.CallSite.ProgressiveBounds.rootStepsP cst K (leafLv m a - 1) ∧
    LevelRoot.entry mc (la m a) ∧
    Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (LevelRoot.D mc (la m a)) (la m a).node .root < n ∧
    rootLv mc (la m a) = levelsOf (descriptorAt m a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 := by
  obtain ⟨hl1, _⟩ := leaf_stackT ent
  have hl : 1 ≤ leafLv m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  obtain ⟨entR, _⟩ := Ssz.Proofs.Reference.CallSite.LeafCall.levelRoot_call ent hm hg hs
  have hD := Ssz.Proofs.Reference.Frame.descSame_of_agree hv hs.agree.desc
  obtain ⟨_, _, _, _, _, _, hk, _⟩ := id ent
  have hlt := Ssz.Proofs.Reference.CallSite.Measure.child_levels_lt m a.desc a.node a.slot (LevelLeaf.L m a)
    (LevelLeaf.idx m a) hv ent.2.1 hm hk hg
  have hme := Ssz.Proofs.Reference.CallSite.Measure.measure4_leaf_root m a.desc a.node a.slot (LevelLeaf.L m a)
    (LevelLeaf.idx m a) hv ent.2.1 hm hk hg
  have hd : (la m a).desc = a.desc := rfl
  have hn : (la m a).node = (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 := by
    simp only [la, Ssz.Proofs.Reference.CallSite.LeafCall.lrArgs]
  have lvc : rootLv mc (la m a) = levelsOf (descriptorAt m a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 := by
    unfold rootLv LevelRoot.D; rw [hd, hn]; exact levelsOf_same hD _
  have hlt' : rootLv mc (la m a) + 1 ≤ leafLv m a := by
    rw [lvc]; unfold leafLv LevelLeaf.D Ssz.Proofs.Reference.CallSite.LeafCall.childOf; exact hlt
  have hme' : Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (descriptorAt m a.desc)
      (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 .root <
      Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (descriptorAt m a.desc) a.node .leaf := by
    unfold Ssz.Proofs.Reference.CallSite.LeafCall.childOf; exact hme
  have mu : Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (LevelRoot.D mc (la m a)) (la m a).node .root < n := by
    have e1 := measure4_same hD (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 .root
    have : Ssz.Proofs.Reference.CallSite.MeasureP.measure4 (descriptorAt m a.desc) a.node .leaf < n + 1 := hμ
    unfold LevelRoot.D; rw [hd, hn]
    exact e1.trans_lt (Nat.lt_of_lt_of_le hme' (by omega))
  have stk : bRoot mc (la m a) + 64 ≤ bLeaf m a := by
    show tR (rootLv mc (la m a)) + 64 ≤ tL (leafLv m a)
    have := stackT_leaf_root hlt'
    omega
  have stp : stRoot mc (la m a) ≤ Ssz.Proofs.Reference.CallSite.ProgressiveBounds.rootStepsP cst K (leafLv m a - 1) := by
    show Ssz.Proofs.Reference.CallSite.ProgressiveBounds.rootStepsP cst K (rootLv mc (la m a)) ≤ _
    exact rootStepsP_le (by omega)
  exact ⟨(J n).2.2.2 mc _ entR mu, stk, stp, entR, mu, lvc⟩

end Ssz.X86_64.ssz_level_leaf
