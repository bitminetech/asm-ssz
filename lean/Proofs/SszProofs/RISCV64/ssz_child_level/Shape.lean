import SszProofs.RISCV64.ssz_child_level.Shp
import SszProofs.Reference.FrameContractLevel
import SszProofs.Reference.ChildShape
import SszProofs.Reference.MerkleWalkBounds2
import SszProofs.Reference.LevelBelow

/-! The only file of `ssz_child_level` that imports the Merkle chain. It gives, for the child slot
`csOf` of every mode (FIXED, VARIABLE, FIELDS and POSITIONS), the three facts of
`ChildMain.child_slot` (the child level is `valueLevel` of the slot, the slot is valid, its bytes
lie inside the parent's bytes), `ApartFromValue` for the child, and the frame lemma for the call of
`ssz_value_level` (a copy of `Frame.calleeFrame` with `csOf`).

For POSITIONS mode the old `child_slot` does not apply (the level's `count` is the last position
plus 1, not the field count); the lemma `child_slot_pos` proves it for the record that
`findPosition` returns. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L0
open Ssz.Proofs.Reference
open Ssz.Proofs.Reference.ChildSlot (childSlot)

theorem csOf_ne_pos (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (h : L.mode ≠ modePositions) :
    csOf D m L k = childSlot D m L k := by
  unfold csOf childSlot
  by_cases h1 : L.mode = modeFixed
  · rw [if_pos h1, if_pos h1]
  by_cases h2 : L.mode = modeVariable
  · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
  · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_neg h]

/-- POSITIONS mode: the child slot of a position that holds a field is valid, its level is the
child level, and its bytes lie in the parent's. TO PROVE (see NOTES.md, isa-rv-afw REQUEST). -/
theorem child_slot_pos (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hm : L.mode = modePositions)
    (hng : childGap (descriptorAt m d) L k = false) :
    (childLevel (descriptorAt m d) m L k).1 =
        valueLevel (descriptorAt m d) m (csOf (descriptorAt m d) m L k).1 (csOf (descriptorAt m d) m L k).2 ∧
      SlotValid (descriptorAt m d) m (csOf (descriptorAt m d) m L k).1 (csOf (descriptorAt m d) m L k).2 ∧
      ∀ p, slotSpan (descriptorAt m d) m (csOf (descriptorAt m d) m L k).1 (csOf (descriptorAt m d) m L k).2 p →
        slotSpan (descriptorAt m d) m i s p := by
  sorry

/-- The child slot lemma in every mode, for a leaf that is not a gap. -/
theorem child_slot_all (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hk : k < L.count)
    (hng : childGap (descriptorAt m d) L k = false) :
    (childLevel (descriptorAt m d) m L k).1 =
        valueLevel (descriptorAt m d) m (csOf (descriptorAt m d) m L k).1 (csOf (descriptorAt m d) m L k).2 ∧
      SlotValid (descriptorAt m d) m (csOf (descriptorAt m d) m L k).1 (csOf (descriptorAt m d) m L k).2 ∧
      ∀ p, slotSpan (descriptorAt m d) m (csOf (descriptorAt m d) m L k).1 (csOf (descriptorAt m d) m L k).2 p →
        slotSpan (descriptorAt m d) m i s p := by
  by_cases hm : L.mode = modePositions
  · exact child_slot_pos m d i s L k hv hL hm hng
  · rw [csOf_ne_pos _ _ _ _ hm]
    exact ChildMain.child_slot m d i s L k hv hL hmode hk

theorem child_apart_all (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hk : k < L.count)
    (hng : childGap (descriptorAt m d) L k = false) (w n : Nat)
    (ha : ApartFromValue (descriptorAt m d) m i s w n) :
    ApartFromValue (descriptorAt m d) m (csOf (descriptorAt m d) m L k).1 (csOf (descriptorAt m d) m L k).2 w n :=
  fun p hp => ha p ((child_slot_all m d i s L k hv hL hmode hk hng).2.2 p hp)

/-- A node of a variable-size type has `valueFixed` at least 8. -/
theorem node_vf_ge' (D : Descriptor) (hN : ∀ j, j < D.nodesCount → D.NodeValid j) (j : Nat) (c : TypeNode)
    (hc : D.node? j = some c) (hs : c.sszSize = 0) : 8 ≤ c.valueFixed :=
  MerkleWalkBounds.node_vf_ge D hN j c hc hs

/-! ## The frame need at the call of `ssz_value_level` -/

/-- The frame need of `ssz_child_level` at its call: the callee arguments are the child node address
and the slot at `slot`, which holds the child slot `csOf`. -/
def CalleeFrameC : Prop :=
  ∀ (m mc : Memory) (a : Ssz.Contract.ChildLevel.Args) (slot : Nat) (changed : Address → Prop),
    Ssz.Contract.ChildLevel.entry m a →
    childGap (Ssz.Contract.ChildLevel.D m a) (Ssz.Contract.ChildLevel.L m a) (Ssz.Contract.ChildLevel.idx m a) = false →
    (∀ p, changed p → ¬sharedReads m a.ctx a.desc p ∧
      ¬slotSpan (Ssz.Contract.ChildLevel.D m a) m a.node a.slot p ∧ ¬Within a.child levelSize p) →
    (∀ p, ¬changed p → mc p = m p) →
    (∀ p, Within slot 32 p → changed p) →
    slot % 8 = 0 → Fits slot 32 →
    let D := Ssz.Contract.ChildLevel.D m a
    let c := csOf D m (Ssz.Contract.ChildLevel.L m a) (Ssz.Contract.ChildLevel.idx m a)
    slotAt mc slot = c.2 →
    let b := Frame.calleeArgs a (D.nodeAddr c.1) slot
    Ssz.Contract.ValueLevel.entry mc b ∧
      valueLevel (Ssz.Contract.ValueLevel.D mc b) mc (Ssz.Contract.ValueLevel.nodeIndex mc b)
          (Ssz.Contract.ValueLevel.slotRef mc b) =
        (childLevel D m (Ssz.Contract.ChildLevel.L m a) (Ssz.Contract.ChildLevel.idx m a)).1 ∧
      ∀ p, Ssz.Contract.ValueLevel.readable mc b p →
        Ssz.Contract.ChildLevel.readable m a p ∨ Within slot 32 p

theorem calleeFrameC : CalleeFrameC := by
  intro m mc a slot changed he hng hch hun hsl h8 hf
  dsimp only
  intro hslot
  have hsh : Frame.AgreeOn (sharedReads m a.ctx a.desc) m mc := fun p hp => hun p fun hc => (hch p hc).1 hp
  have hsp : Frame.AgreeOn (slotSpan (Ssz.Contract.ChildLevel.D m a) m a.node a.slot) m mc :=
    fun p hp => hun p fun hc => (hch p hc).2.1 hp
  obtain ⟨hx, hL, _, _, _, _, hmode, hk, hc8, hcf, _, _, hcS, _, hcV, _⟩ := he
  have hA : Frame.SlotAgree m mc a.desc a.node a.slot := ⟨hx.1, hL.1, hsh.mono fun p hp => Or.inl hp, hsp⟩
  generalize hD : Ssz.Contract.ChildLevel.D m a = D at *
  have hDe : D = descriptorAt m a.desc := hD.symm
  subst hDe
  generalize Ssz.Contract.ChildLevel.L m a = L at *
  generalize Ssz.Contract.ChildLevel.idx m a = k at *
  obtain ⟨hcl, hcv, hcs⟩ := child_slot_all m a.desc a.node a.slot L k hx.1 hL hmode hk hng
  have hC : Frame.SlotAgree m mc a.desc (csOf (descriptorAt m a.desc) m L k).1
      (csOf (descriptorAt m a.desc) m L k).2 := hA.sub _ _ hcv hcs
  have hS := hA.same
  have hni : (descriptorAt mc a.desc).nodeIndex ((descriptorAt m a.desc).nodeAddr
      (csOf (descriptorAt m a.desc) m L k).1) = (csOf (descriptorAt m a.desc) m L k).1 := by
    rw [Frame.nodeIndex_same hS, nodeIndex_addr]
  have hni' : Ssz.Contract.ValueLevel.nodeIndex mc (Frame.calleeArgs a ((descriptorAt m a.desc).nodeAddr
      (csOf (descriptorAt m a.desc) m L k).1) slot) = (csOf (descriptorAt m a.desc) m L k).1 := hni
  have hsr : Ssz.Contract.ValueLevel.slotRef mc (Frame.calleeArgs a ((descriptorAt m a.desc).nodeAddr
      (csOf (descriptorAt m a.desc) m L k).1) slot) = (csOf (descriptorAt m a.desc) m L k).2 := hslot
  have hDc : Ssz.Contract.ValueLevel.D mc (Frame.calleeArgs a ((descriptorAt m a.desc).nodeAddr
      (csOf (descriptorAt m a.desc) m L k).1) slot) = descriptorAt mc a.desc := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Frame.context_frame hx hsh, ?_, h8, hf, ?_, hc8, hcf, ?_, ?_, ?_⟩
    · show (descriptorAt mc a.desc).IsNodeAddr _
      rw [Frame.isNodeAddr_same hS]
      exact ⟨_, hcv.1, rfl⟩
    · rw [hni', hsr, hDc]
      exact Frame.slotValid_frame_at hC.valid hC.desc hC.slot hC.span
    · exact (Frame.apartFromShared_frame hx.1 hx.2 hsh _ _).mpr hcS
    · show Apart a.child levelSize slot 32
      exact Frame.apart_of_disjoint hcf hf (by unfold levelSize; omega) (by omega)
        fun p hp hq => (hch p (hsl p hq)).2.2 hp
    · rw [hni', hsr, hDc]
      unfold ApartFromValue
      rw [hC.slotSame.span]
      exact child_apart_all m a.desc a.node a.slot L k hx.1 hL hmode hk hng _ _ hcV
  · rw [hni', hsr, hDc, Frame.valueLevel_frame hC, hcl]
  · intro p hp
    rcases hp with hp | hp | hp
    · left; left
      change sharedReads mc a.ctx a.desc p at hp
      rw [Frame.sharedReads_frame hx.1 hx.2 hsh] at hp; exact hp
    · right; exact hp
    · left; right; right; right
      rw [hni', hsr, hDc, hC.slotSame.span] at hp
      exact hcs p hp

end Ssz.RISCV64.ssz_child_level
