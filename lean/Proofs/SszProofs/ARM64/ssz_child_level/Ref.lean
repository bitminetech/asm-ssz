import SszProofs.Reference.LevelBelow
import SszProofs.Reference.FrameContractLevel

/-!
Reference facts of the `ssz_child_level` entry, by mode, in natural numbers: the
child slot (`cs`), the node and field records the fields path reads, the walk
values of the variable path and their bounds, and the bytes the scan reads.
-/

namespace Ssz.ARM64.ssz_child_level.Ref

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.ChildLevel
open Ssz.Proofs.Reference Ssz.Proofs.Reference.ChildSlot

/-- The child slot of the call. -/
abbrev cs (m : Memory) (a : Args) : Nat × SlotRef := childSlot (D m a) m (L m a) (idx m a)

/-- The written level `W` of the slot. -/
abbrev Wv (m : Memory) (a : Args) : Level := valueLevel (D m a) m a.node a.slot

section

variable {m : Memory} {a : Args}

theorem hv (he : entry m a) : DescriptorValid m a.desc := he.1.1
theorem hN (he : entry m a) : MerkleSeq.AllValid (D m a) := Frame.allValid_of he.1.1

/-- The walk fields aside, the level is the written one. -/
theorem same (he : entry m a) :
    (L m a).mode = (Wv m a).mode ∧ (L m a).a = (Wv m a).a ∧ (L m a).b = (Wv m a).b ∧
      (L m a).count = (Wv m a).count ∧ (L m a).c = (Wv m a).c := by
  rcases he.2.1.2 with h | ⟨_, k', _, h⟩
  · rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem nogap (hp : (L m a).mode ≠ modePositions) : childGap (D m a) (L m a) (idx m a) = false := by
  unfold childGap
  have : ((L m a).mode == modePositions) = false := by simpa using hp
  rw [this, Bool.false_and]

theorem slot (he : entry m a) (hg : childGap (D m a) (L m a) (idx m a) = false) :
    (childLevel (D m a) m (L m a) (idx m a)).1 = valueLevel (D m a) m (cs m a).1 (cs m a).2 ∧
      SlotValid (D m a) m (cs m a).1 (cs m a).2 ∧
      ∀ p, slotSpan (D m a) m (cs m a).1 (cs m a).2 p → slotSpan (D m a) m a.node a.slot p :=
  ChildPositions.child_slot_any m a.desc a.node a.slot (L m a) (idx m a) he.1.1 he.2.1 he.2.2.2.2.2.2.1
    he.2.2.2.2.2.2.2.1 hg

theorem node_addr (he : entry m a) (hg : childGap (D m a) (L m a) (idx m a) = false) :
    (D m a).IsNodeAddr ((D m a).nodeAddr (cs m a).1) ∧ (D m a).nodeIndex ((D m a).nodeAddr (cs m a).1) = (cs m a).1 ∧
      ((L m a).mode = modeFixed ∨ (L m a).mode = modeVariable → (L m a).a = (D m a).nodeAddr (cs m a).1) :=
  ChildShape.child_isNodeAddr_any m a.desc a.node a.slot (L m a) (idx m a) he.1.1 he.2.1 he.2.2.2.2.2.2.1
    he.2.2.2.2.2.2.2.1 hg

theorem nodeAddr_lt (he : entry m a) (hg : childGap (D m a) (L m a) (idx m a) = false) :
    (D m a).nodeAddr (cs m a).1 < 2 ^ 64 :=
  LevelBounds.addrBelow m a.desc he.1.1 _ (slot he hg).2.1.1

/-! ## Fixed mode -/

theorem fixed_cs (hm : (L m a).mode = modeFixed) :
    cs m a = ((D m a).nodeIndex (L m a).a,
      ⟨(L m a).b + idx m a * (L m a).c, (L m a).b + idx m a * (L m a).c, formPlace⟩) :=
  childSlot_fixed _ m _ _ hm

/-! ## Variable mode -/

theorem var_cs (hm : (L m a).mode = modeVariable) :
    cs m a = ((D m a).nodeIndex (L m a).a,
      ⟨walkFrom m (idx m a) (L m a).b, walkFrom m (idx m a) (L m a).b, formNested⟩) :=
  childSlot_var _ m _ _ hm

theorem var_walk (he : entry m a) (hm : (L m a).mode = modeVariable) :
    (L m a).walkI ≤ idx m a → (L m a).walkV = walkFrom m (L m a).walkI (L m a).b :=
  LevelBounds.walk_fields (D m a) m a.node a.slot (L m a) (idx m a) he.2.1.2 hm

theorem var_snd (he : entry m a) (hm : (L m a).mode = modeVariable) :
    (childLevel (D m a) m (L m a) (idx m a)).2 = (idx m a, walkFrom m (idx m a) (L m a).b) :=
  LevelBounds.childLevel_walkV (D m a) m (L m a) (idx m a) hm (var_walk he hm)

/-- The size header of nested value `j` lies in the parent's bytes. -/
theorem var_header (he : entry m a) (hm : (L m a).mode = modeVariable) (j : Nat) (hj : j < (L m a).count) :
    walkFrom m j (L m a).b + 8 ≤ 2 ^ 64 ∧
      ∀ p, Within (walkFrom m j (L m a).b) 8 p → slotSpan (D m a) m a.node a.slot p := by
  obtain ⟨_, hsv, hsub⟩ := ChildMain.child_slot m a.desc a.node a.slot (L m a) j he.1.1 he.2.1
    he.2.2.2.2.2.2.1 (by rw [hm]; decide) hj
  rw [childSlot_var _ m _ _ hm] at hsv hsub
  obtain ⟨h8, hft, hsp, _⟩ := Frame.nested_header (D m a) (hN he) m _ _ (by simp [formNested, formPlace]) hsv
  simp only at h8 hft hsp
  refine ⟨by omega, fun p hp => hsub p ?_⟩
  show slotSpan (D m a) m _ _ p
  rw [hsp]; unfold Within at hp ⊢; omega

/-- Not the variable mode: the walk fields stay. -/
theorem nonvar_snd (hm : (L m a).mode ≠ modeVariable) :
    (childLevel (D m a) m (L m a) (idx m a)).2 = ((L m a).walkI, (L m a).walkV) :=
  ChildSlot.childLevel_walk_ne _ m _ _ hm

/-! ## Fields mode -/

theorem fields_facts (he : entry m a) (hf : (L m a).mode ≠ modeFixed) (hvar : (L m a).mode ≠ modeVariable)
    (hpos : (L m a).mode ≠ modePositions) :
    ∃ n f, (D m a).node? a.node = some n ∧ (L m a).a = (D m a).nodeAddr a.node ∧
      n.element + idx m a < (D m a).fieldsCount ∧ (D m a).field? (n.element + idx m a) = some f ∧
      cs m a = (f.node, ⟨(L m a).b + f.memOffset, (L m a).b, formPlace⟩) ∧ (L m a).b + f.memOffset < 2 ^ 64 := by
  have hsm := same he
  have hmp : (Wv m a).mode ≠ modePacked := by rw [← hsm.1]; exact he.2.2.2.2.2.2.1
  obtain ⟨n, hn, hsh⟩ := ChildShape.level_shape (D m a) m (hN he) a.node a.slot he.2.1.1 hmp
    (by rw [← hsm.1]; exact hpos)
  rcases hsh with ⟨hk, hmf, ha, hcnt⟩ | ⟨_, hfv, _⟩
  swap
  · rw [← hsm.1] at hfv; rcases hfv with h | h
    · exact absurd h hf
    · exact absurd h hvar
  have hLa : (L m a).a = (D m a).nodeAddr a.node := by rw [hsm.2.1]; exact ha
  have hi : (D m a).nodeIndex (L m a).a = a.node := by rw [hLa]; exact MerkleLevels.nodeIndex_nodeAddr _ _
  have hkl : idx m a < n.length := by rw [← hcnt, ← hsm.2.2.2.1]; exact he.2.2.2.2.2.2.2.1
  obtain ⟨n', _, hn', _, _, _, _, _, _, _, _, hcont⟩ := hN he a.node (MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  obtain ⟨hfc, _⟩ := hcont.1 hk
  have hlt : n.element + idx m a < (D m a).fieldsCount := by omega
  refine ⟨n, (D m a).field? (n.element + idx m a) |>.getD default, hn, hLa, hlt, ?_, ?_, ?_⟩
  · unfold Descriptor.field?; rw [if_pos hlt]; rfl
  · have hmF : (L m a).mode = modeFields := by rw [hsm.1]; exact hmf
    show childSlot (D m a) m (L m a) (idx m a) = _
    rw [childSlot_fields _ m _ _ hmF]
    simp only [hi, hn, Option.getD_some]
  · have := (MerkleWalkBounds.ChildLevel.child_nowrap m a he).2.1 (by rw [hsm.1]; exact hmf)
    have hmF : (L m a).mode = modeFields := by rw [hsm.1]; exact hmf
    rw [childSlot_fields _ m _ _ hmF] at this
    simpa only [hi, hn, Option.getD_some] using this

end

end Ssz.ARM64.ssz_child_level.Ref
