import SszProofs.X86_64.ssz_hash_tree_root.PubNVal
import SszProofs.X86_64.ssz_level_leaf.PubAgree

/-! Copy of ssz_level_leaf/PubAgree.lean with `RdLn`, `RdRn`, `RdCn`, the tight bounds and `MerkleTight.joint`. Generated copy: same proofs, renamed names. -/

set_option linter.constructorNameAsVariable false

namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LeafCall Ssz.Proofs.Reference.Frame
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

variable {a : Args}

/-- The slot agreement of two memories that agree on `RdLn`. -/
theorem slotAgreeLT {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdLn m₁ a p → m₁ p = m₂ p) :
    SlotAgree m₁ m₂ a.desc a.node a.slot :=
  ⟨ent.1.1, ent.2.1.1, fun p hp => (ag p (Or.inl (Or.inl hp))).symm,
    fun p hp => (ag p (Or.inr (Or.inr (Or.inr hp)))).symm⟩

theorem L_sameT {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdLn m₁ a p → m₁ p = m₂ p) : L m₂ a = L m₁ a := by
  have lf : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  exact Frame.levelAt_same (Frame.sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inl hp))).symm) (by omega))

theorem idx_sameT {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdLn m₁ a p → m₁ p = m₂ p) : idx m₂ a = idx m₁ a :=
  Frame.u64At_same (Frame.sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inr (Or.inl hp)))).symm) ent.2.2.2.2.2.1)

/-- The child's node and slot are the same. -/
theorem childOf_sameT {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdLn m₁ a p → m₁ p = m₂ p) :
    childOf m₂ a = childOf m₁ a := by
  unfold childOf
  rw [L_sameT ent ag, idx_sameT ent ag]
  exact Frame.childSlot_frame (slotAgreeLT ent ag) ent.2.1 ent.2.2.2.2.2.2.1

theorem la_sameT {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdLn m₁ a p → m₁ p = m₂ p) : la m₂ a = la m₁ a := by
  unfold la; rw [childOf_sameT ent ag]

/-- The child `Level` is the same. -/
theorem childLevel_sameT' {m₁ m₂ : Bytes} (ent : entry m₁ a) (ag : ∀ p, RdLn m₁ a p → m₁ p = m₂ p)
    (hm : (L m₁ a).mode ≠ modePacked) :
    childLevel (D m₂ a) m₂ (L m₂ a) (idx m₂ a) = childLevel (D m₁ a) m₁ (L m₁ a) (idx m₁ a) := by
  rw [L_sameT ent ag, idx_sameT ent ag]
  exact Frame.childLevel_frame (slotAgreeLT ent ag) ent.2.1 hm ent.2.2.2.2.2.2.1

/-- The bytes of `RdLn` are off the stack in both runs. -/
theorem rdL_nsT {e₁ e₂ : Env} {m₁ : Bytes} {N₁ : Nat} (h₁ : Setup e₁ m₁ a N₁) (E : SameEnv e₁ e₂) {p : Address}
    (hp : RdLn m₁ a p) : ¬stack e₁ p ∧ ¬stack e₂ p := by
  have n1 := h₁.readable_not_stack (rdLn_readable hp)
  exact ⟨n1, fun st => n1 ((E.stack p).mpr st)⟩

/-- The two `ssz_child_level` call memories agree on `RdCn`. -/
theorem rdC_agreeT {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdLn m₁ a p → m₁ p = m₂ p) {v₁ v₂ : Cpu} (c₁ : AtC e₁ m₁ a v₁)
    (c₂ : AtC e₂ m₂ a v₂) : ∀ p, ssz_child_level.RdCn (mcC v₁) (clArgs a) p → mcC v₁ p = mcC v₂ p := by
  have ent := h₁.entry
  have hv : DescriptorValid m₁ a.desc := ent.1.1
  have cf : a.ctx + 64 ≤ 2 ^ 64 := ent.1.2.2.1
  have off : ∀ p, RdLn m₁ a p → mcC v₁ p = mcC v₂ p := by
    intro p hp
    obtain ⟨n1, n2⟩ := rdL_nsT h₁ E hp
    rw [h₁.mcC_off v₁ c₁ p n1, h₂.mcC_off v₂ c₂ p n2, ag p hp]
  have ag1 : AgreeOn (readable m₁ a) m₁ (mcC v₁) := fun p hp => h₁.mcC_off v₁ c₁ p (h₁.readable_not_stack hp)
  have hps : pubSh (mcC v₁) a.ctx a.desc = pubSh m₁ a.ctx a.desc :=
    pubSh_frame hv cf (ag1.mono fun p hp => Or.inl (pubSh_shared hp))
  have hA : SlotAgree m₁ (mcC v₁) a.desc a.node a.slot :=
    ⟨hv, ent.2.1.1, ag1.mono fun p hp => Or.inl (Or.inl hp), ag1.mono fun p hp => Or.inr (Or.inr (Or.inr hp))⟩
  intro p hp
  rcases hp with ps | lv | ix | sp
  · have ps' : pubSh (mcC v₁) a.ctx a.desc p := ps
    rw [hps] at ps'
    exact off p (Or.inl ps')
  · exact off p (Or.inr (Or.inl lv))
  · exact off p (Or.inr (Or.inr (Or.inl ix)))
  · have sp' : slotSpan (descriptorAt (mcC v₁) a.desc) (mcC v₁) a.node a.slot p := sp
    rw [hA.slotSame.span] at sp'
    exact off p (Or.inr (Or.inr (Or.inr sp')))

/-- The two `ssz_level_root` call memories agree on `RdRn`. -/
theorem rdR_agreeT {e₁ e₂ : Env} {m₁ m₂ : Bytes} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁) (h₂ : Setup e₂ m₂ a N₂)
    (E : SameEnv e₁ e₂) (ag : ∀ p, RdLn m₁ a p → m₁ p = m₂ p) (hm : (L m₁ a).mode ≠ modePacked)
    {u₁ u₂ : Cpu} (c₁ : AtR e₁ m₁ a u₁) (c₂ : AtR e₂ m₂ a u₂) :
    ∀ p, RdRn (mcR u₁) (la m₁ a) p → mcR u₁ p = mcR u₂ p := by
  have ent := h₁.entry
  have hv : DescriptorValid m₁ a.desc := ent.1.1
  have cf : a.ctx + 64 ≤ 2 ^ 64 := ent.1.2.2.1
  have hk : idx m₁ a < (L m₁ a).count := ent.2.2.2.2.2.2.1
  have hm₂ : (L m₂ a).mode ≠ modePacked := by rw [L_sameT ent ag]; exact hm
  obtain ⟨_, _, _, _, wS₁, wV₁⟩ := h₁.work_imp hm
  obtain ⟨_, _, _, _, wS₂, wV₂⟩ := h₂.work_imp hm₂
  have lS₁ : ApartFromShared m₁ a.ctx a.desc a.level levelSize := h₁.entry.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lS₂ : ApartFromShared m₂ a.ctx a.desc a.level levelSize := h₂.entry.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lV₁ : ApartFromValue (D m₁ a) m₁ a.node a.slot a.level levelSize := h₁.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lV₂ : ApartFromValue (D m₂ a) m₂ a.node a.slot a.level levelSize := h₂.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSA := slotAgreeLT ent ag
  -- the shared bytes
  have hps₂ : pubSh m₂ a.ctx a.desc = pubSh m₁ a.ctx a.desc :=
    pubSh_frame hv cf (fun p hp => (ag p (Or.inl hp)).symm)
  have r1 : ∀ p, pubSh m₁ a.ctx a.desc p → mcR u₁ p = m₁ p := fun p hp =>
    h₁.mcR_m u₁ c₁ hm p (rdL_nsT h₁ E (Or.inl hp)).1 (shared_not wS₁ (pubSh_shared hp))
      (shared_not lS₁ (pubSh_shared hp))
  have shared : ∀ p, pubSh m₁ a.ctx a.desc p → mcR u₁ p = mcR u₂ p := by
    intro p hp
    have hp₂ : pubSh m₂ a.ctx a.desc p := by rw [hps₂]; exact hp
    rw [r1 p hp, h₂.mcR_m u₂ c₂ hm₂ p (rdL_nsT h₁ E (Or.inl hp)).2 (shared_not wS₂ (pubSh_shared hp₂))
      (shared_not lS₂ (pubSh_shared hp₂)), ag p (Or.inl hp)]
  -- the parent's slot span
  have span : ∀ p, slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot p → mcR u₁ p = mcR u₂ p := by
    intro p hp
    have hp₂ : slotSpan (D m₂ a) m₂ a.node a.slot p := by
      rw [show D m₂ a = descriptorAt m₂ a.desc from rfl, hSA.slotSame.span]; exact hp
    rw [h₁.mcR_m u₁ c₁ hm p (rdL_nsT h₁ E (Or.inr (Or.inr (Or.inr hp)))).1 (wV₁ p hp) (lV₁ p hp),
      h₂.mcR_m u₂ c₂ hm₂ p (rdL_nsT h₁ E (Or.inr (Or.inr (Or.inr hp)))).2 (wV₂ p hp₂) (lV₂ p hp₂),
      ag p (Or.inr (Or.inr (Or.inr hp)))]
  -- the child level
  have rs₁ := h₁.root_setup u₁ c₁ hm
  have hold₁ := rs₁.child
  have hold₂ := (h₂.root_setup u₂ c₂ hm₂).child
  rw [childLevel_sameT' ent ag hm] at hold₂
  have lvb := holdsLevel_bytes hold₁ hold₂
  -- the child's slot span lies in the parent's
  have hA : SlotAgree m₁ (mcR u₁) a.desc a.node a.slot := ⟨hv, ent.2.1.1, rs₁.agree.desc, rs₁.span⟩
  obtain ⟨_, hcv, hcs⟩ := ChildMain.child_slot m₁ a.desc a.node a.slot (L m₁ a) (idx m₁ a) hv ent.2.1 hm hk
  generalize hcj : ChildSlot.childSlot (descriptorAt m₁ a.desc) m₁ (L m₁ a) (idx m₁ a) = cj at hcv hcs
  have hC := hA.sub cj.1 cj.2 hcv hcs
  have hps₁ : pubSh (mcR u₁) a.ctx a.desc = pubSh m₁ a.ctx a.desc := pubSh_frame hv cf r1
  intro p hp
  rcases hp with ps | lv | sp
  · have ps' : pubSh (mcR u₁) a.ctx a.desc p := ps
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
theorem root_okT (n : Nat) (m : Bytes) (a : LevelLeaf.Args) (ent : LevelLeaf.entry m a)
    (hμ : Ssz.Proofs.Reference.CallSite.Measure.measure (LevelLeaf.D m a) a.node .leaf < n + 1)
    (hm : (LevelLeaf.L m a).mode ≠ modePacked) (mc : Bytes)
    (hs : Ssz.Proofs.Reference.CallSite.LeafCall.RootSetup m mc a) :
    LocalCall.EqualAt (withBC LevelRoot.spec MerkleTight.bR) .x86_64 sbR (Root.machineAt MerkleTight.bR) mc (la m a) ∧
    MerkleTight.bR mc (la m a) + 64 ≤ MerkleTight.bL m a ∧ sbR mc (la m a) ≤ rootS (lvL m a - 1) ∧
    LevelRoot.entry mc (la m a) ∧
    Ssz.Proofs.Reference.CallSite.Measure.measure (LevelRoot.D mc (la m a)) (la m a).node .root < n ∧
    lvR mc (la m a) = levelsOf (descriptorAt m a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 := by
  obtain ⟨hl1, _⟩ := leaf_stack .x86_64 ent
  have hl : 1 ≤ lvL m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  obtain ⟨entR, _⟩ := Ssz.Proofs.Reference.CallSite.LeafCall.levelRoot_call ent hm hs
  have hD := Ssz.Proofs.Reference.Frame.descSame_of_agree hv hs.agree.desc
  obtain ⟨_, _, _, _, _, _, hk, _⟩ := id ent
  have hlt := child_levels_lt m a.desc a.node a.slot (LevelLeaf.L m a) (LevelLeaf.idx m a) hv ent.2.1 hm hk
  have hme := measure_leaf_root m a.desc a.node a.slot (LevelLeaf.L m a) (LevelLeaf.idx m a) hv ent.2.1 hm hk
  have hd : (la m a).desc = a.desc := rfl
  have hn : (la m a).node = (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 := by
    simp only [la, Ssz.Proofs.Reference.CallSite.LeafCall.lrArgs]
  have lvc : lvR mc (la m a) = levelsOf (descriptorAt m a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 := by
    unfold lvR LevelRoot.D; rw [hd, hn]; exact levelsOf_same hD _
  have hlt' : lvR mc (la m a) + 1 ≤ lvL m a := by
    rw [lvc]; unfold lvL LevelLeaf.D Ssz.Proofs.Reference.CallSite.LeafCall.childOf; exact hlt
  have hme' : Ssz.Proofs.Reference.CallSite.Measure.measure (descriptorAt m a.desc)
      (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 .root <
      Ssz.Proofs.Reference.CallSite.Measure.measure (descriptorAt m a.desc) a.node .leaf := by
    unfold Ssz.Proofs.Reference.CallSite.LeafCall.childOf; exact hme
  have mu : Ssz.Proofs.Reference.CallSite.Measure.measure (LevelRoot.D mc (la m a)) (la m a).node .root < n := by
    have e1 := measure_same hD (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 .root
    have : Ssz.Proofs.Reference.CallSite.Measure.measure (descriptorAt m a.desc) a.node .leaf < n + 1 := hμ
    unfold LevelRoot.D; rw [hd, hn]
    exact e1.trans_lt (Nat.lt_of_lt_of_le hme' (by omega))
  have stk : MerkleTight.bR mc (la m a) + 64 ≤ MerkleTight.bL m a := by
    unfold MerkleTight.bR MerkleTight.bL
    omega
  have stp : sbR mc (la m a) ≤ rootS (lvL m a - 1) := by
    have q : lvR mc (la m a) ≤ lvL m a - 1 := by
      have := hlt'; omega
    unfold sbR
    exact rootS_mono q
  exact ⟨(MerkleTight.joint n).2.2 mc _ entR mu, stk, stp, entR, mu, lvc⟩

end Ssz.X86_64.ssz_level_leaf

