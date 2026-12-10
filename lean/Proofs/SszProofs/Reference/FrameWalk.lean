import SszProofs.Reference.FrameRoot
import SszProofs.Reference.ValueLevelWalk
import SszProofs.Reference.LevelWalk
import SszProofs.Reference.SubtreeWalk
import SszReference.Reference.HashTreeRootWalk

/-!
Frame lemmas, part 3c: the branch-level and loop-level references, and the caller's value.

The walk references equal the references on a valid descriptor (`valueLevelWalk_eq`,
`childLevelWalk_eq`, `leafWalk_eq`, `packedLeafWalk_eq`, `subtreeWalk_eq_u64`,
`levelRootWalk_eq`), so their frame lemmas follow from part 3a and 3b. The caller's value
at `SSZ_FORM_TOP` is the slot `MerkleLinks.topSlot` (`readTop_eq_slot`, `topSpan_eq`),
which gives `readTop_frame`, `valueValid_frame` and `hashTreeRootWalk_frame`.
-/
namespace Ssz.Proofs.Reference.Frame

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L0

theorem noKindZero_of {m : Memory} {d : Nat} (hv : DescriptorValid m d) :
    ValueLevelWalk.NoKindZero (descriptorAt m d) := ValueLevelWalk.kind_ne_zero m d hv

theorem SlotAgree.valid' {m m' : Memory} {d i : Nat} {s : SlotRef} (h : SlotAgree m m' d i s) :
    DescriptorValid m' d := descriptorValid_frame h.valid h.desc

/-! ## Branch-level references of the merkleization helpers -/

theorem valueLevelWalk_frame {m m' : Memory} {d i : Nat} {s : SlotRef} (h : SlotAgree m m' d i s) :
    valueLevelWalk (descriptorAt m' d) m' i s = valueLevelWalk (descriptorAt m d) m i s := by
  rw [ValueLevelWalk.valueLevelWalk_eq _ (noKindZero_of h.valid') (ValueLevelWalk.spineOk m' d h.valid') m' i s,
    ValueLevelWalk.valueLevelWalk_eq _ (noKindZero_of h.valid) (ValueLevelWalk.spineOk m d h.valid) m i s]
  exact valueLevel_frame h

theorem childLevelWalk_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} {k : Nat}
    (h : SlotAgree m m' d i s) (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked)
    (hk : k < L.count) :
    childLevelWalk (descriptorAt m' d) m' L k = childLevelWalk (descriptorAt m d) m L k := by
  rw [ValueLevelWalk.childLevelWalk_eq _ (noKindZero_of h.valid') (ValueLevelWalk.spineOk m' d h.valid') m' L k,
    ValueLevelWalk.childLevelWalk_eq _ (noKindZero_of h.valid) (ValueLevelWalk.spineOk m d h.valid) m L k]
  exact childLevel_frame h hL hmode hk

/-- The walk loop of `ssz_child_level` reads only the size headers it steps over. -/
theorem walkScan_congr {m m' : Memory} (target i v : Nat) (hi : i ≤ target)
    (h : walkFrom m' (target - i) v = walkFrom m (target - i) v) : walkScan m' target i v = walkScan m target i v := by
  rw [ValueLevelWalk.walkScan_eq m' target _ i v rfl hi, ValueLevelWalk.walkScan_eq m target _ i v rfl hi, h]

theorem packedLeafWalk_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} {k : Nat}
    (h : SlotAgree m m' d i s) (hL : LevelOf (descriptorAt m d) m i s L) (hk : k < L.count)
    (hm : L.mode = modePacked) : packedLeafWalk m' L k = packedLeafWalk m L k := by
  have e := leafRoot_frame h hL (valueFuel (descriptorAt m d)) (Nat.le_of_succ_le (valueFuel_ge _)) k hk
  rw [leafRoot_eq, leafRoot_eq, if_pos hm, if_pos hm] at e
  rw [LevelWalk.packedLeafWalk_eq, LevelWalk.packedLeafWalk_eq, e]

theorem leafWalk_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (f : Nat) (hf : (descriptorAt m d).nodesCount ≤ f) (k : Nat)
    (hk : k < L.count) : leafWalk (descriptorAt m' d) m' f L k = leafWalk (descriptorAt m d) m f L k := by
  rw [LevelWalk.leafWalk_eq _ (noKindZero_of h.valid') (ValueLevelWalk.spineOk m' d h.valid') m' f L k, LevelWalk.leafWalk_eq _ (noKindZero_of h.valid) (ValueLevelWalk.spineOk m d h.valid) m f L k]
  exact leafRoot_frame h hL f hf k hk

theorem leafWalkFields_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} {k : Nat}
    (h : SlotAgree m m' d i s) (hL : LevelOf (descriptorAt m d) m i s L) (hk : k < L.count) :
    leafWalkFields (descriptorAt m' d) m' L k = leafWalkFields (descriptorAt m d) m L k := by
  rw [LevelWalk.leafWalkFields_eq _ (noKindZero_of h.valid') (ValueLevelWalk.spineOk m' d h.valid') m' L k,
    LevelWalk.leafWalkFields_eq _ (noKindZero_of h.valid) (ValueLevelWalk.spineOk m d h.valid) m L k]
  by_cases hm : L.mode = modePacked
  · simp only [hm, if_true]
  · simp only [hm, if_false]; rw [childLevel_frame h hL hm hk]

/-- `subtreeWalk` over the leaves of an accepted level, with a leaf count below 2^64. -/
theorem subtreeWalk_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (f : Nat) (hf : (descriptorAt m d).nodesCount ≤ f)
    (hc : L.count < 2 ^ 64) (lo depth : Nat) (F0 F0' : Frontier) (h0 h0' : ByteArray) :
    subtreeWalk (leafWalk (descriptorAt m' d) m' f L) L.count lo depth F0' h0' =
      subtreeWalk (leafWalk (descriptorAt m d) m f L) L.count lo depth F0 h0 := by
  rw [SubtreeWalk.subtreeWalk_eq_u64 _ _ lo depth F0' h0' hc, SubtreeWalk.subtreeWalk_eq_u64 _ _ lo depth F0 h0 hc]
  exact MerkleLinks.subtreeWith_congr _ _ L.count (fun k hk => leafWalk_frame h hL f hf k hk) depth lo

theorem levelRootWalk_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (f : Nat) (hf : (descriptorAt m d).nodesCount ≤ f)
    (prog : Nat → Nat → ByteArray) (act : ByteArray) :
    levelRootWalk (Reference.subtreeRoot (descriptorAt m' d) m' f L) prog act L =
      levelRootWalk (Reference.subtreeRoot (descriptorAt m d) m f L) prog act L := by
  have : Reference.subtreeRoot (descriptorAt m' d) m' f L = Reference.subtreeRoot (descriptorAt m d) m f L :=
    funext fun lo => funext fun depth => subtreeRoot_frame h hL f hf lo depth
  rw [this]

/-! ## The caller's value -/

theorem topSlotRef_eq (m : Memory) (d v : Nat) : topSlotRef m d v = MerkleLinks.topSlot m d v := rfl

/-- `readTop` is `slotValue` of the caller's slot. -/
theorem readTop_eq_slot (D : Descriptor) (m : Memory) (i v : Nat) :
    readTop D m i v = slotValue D m i ⟨v, v, if ((D.node? i).getD default).sszSize ≠ 0 then formPlace else formTop⟩ := by
  cases hn : D.node? i with
  | none => simp [readTop, slotValue, hn]
  | some n =>
    by_cases hs : n.sszSize ≠ 0
    · simp [readTop, slotValue, hn, hs, formPlace]
    · simp [readTop, slotValue, hn, show n.sszSize = 0 by omega, formPlace, formTop, formNested]

/-- The bytes of the caller's slot are the bytes of the caller's value. -/
theorem topSpan_eq (m : Memory) (d v : Nat) (hr : (descriptorAt m d).root < (descriptorAt m d).nodesCount) :
    slotSpan (descriptorAt m d) m (descriptorAt m d).root (MerkleLinks.topSlot m d v) = valueBytes m d v := by
  funext p
  obtain ⟨n, hn⟩ := MerkleLinks.node_some _ _ hr
  unfold MerkleLinks.topSlot valueBytes topExtent
  by_cases hs : n.sszSize ≠ 0
  · simp [slotSpan, hn, hs, formPlace]
  · simp [slotSpan, hn, show n.sszSize = 0 by omega, formPlace, formTop]

/-- The slot agreement of the caller's valid value. -/
theorem topAgree {m m' : Memory} {d v : Nat} {x : Value} (hdv : DescriptorValid m d) (hval : ValueValid m d v x)
    (hda : AgreeOn (descriptorBytes m d) m m') (hva : AgreeOn (valueBytes m d v) m m') :
    SlotAgree m m' d (descriptorAt m d).root (MerkleLinks.topSlot m d v) :=
  ⟨hdv, MerkleLinks.slotValid_root m d v x hdv hval, hda, by rw [topSpan_eq m d v hdv.2.2.2.2.2.2.2.1]; exact hva⟩

theorem topSlot_frame {m m' : Memory} {d v : Nat} (hdv : DescriptorValid m d) (hda : AgreeOn (descriptorBytes m d) m m') :
    MerkleLinks.topSlot m' d v = MerkleLinks.topSlot m d v := by
  have hS := descSame_of_agree hdv hda
  unfold MerkleLinks.topSlot; simp only [hS.root, hS.node]

/-- `readTop` of the caller's valid value is the same in `m'`. -/
theorem readTop_frame {m m' : Memory} {d v : Nat} {x : Value} (hdv : DescriptorValid m d) (hval : ValueValid m d v x)
    (hda : AgreeOn (descriptorBytes m d) m m') (hva : AgreeOn (valueBytes m d v) m m') :
    readTop (descriptorAt m' d) m' (descriptorAt m' d).root v = readTop (descriptorAt m d) m (descriptorAt m d).root v := by
  have hA := topAgree hdv hval hda hva
  have hS := hA.same
  rw [readTop_eq_slot, readTop_eq_slot, hS.root, hS.node]
  exact hA.slotSame.value

/-- A valid caller's value stays valid, with the same EthLib value, in `m'`. -/
theorem valueValid_frame {m m' : Memory} {d v : Nat} {x : Value} (hdv : DescriptorValid m d) (hval : ValueValid m d v x)
    (hda : AgreeOn (descriptorBytes m d) m m') (hva : AgreeOn (valueBytes m d v) m m') : ValueValid m' d v x := by
  have hA := topAgree hdv hval hda hva
  have hS := hA.same
  have hr := readTop_frame hdv hval hda hva
  obtain ⟨h8, hfit, hread⟩ := hval
  refine ⟨h8, ?_, by rw [hr]; exact hread⟩
  have hext : topExtent (descriptorAt m' d) m' (descriptorAt m' d).root v =
      topExtent (descriptorAt m d) m (descriptorAt m d).root v := by
    unfold topExtent
    rw [hS.root, hS.node]
    cases hn : (descriptorAt m d).node? (descriptorAt m d).root with
    | none => rfl
    | some n =>
      by_cases hs : n.sszSize ≠ 0
      · simp [hs]
      · simp only [hs, if_false]
        have hf : (MerkleLinks.topSlot m d v).form ≠ formPlace := by
          simp [MerkleLinks.topSlot, hn, show n.sszSize = 0 by omega, formTop, formPlace]
        obtain ⟨h8', hft, hsp, _⟩ := nested_header _ (allValid_of hdv) m _ _ hf hA.slot
        have hp : (MerkleLinks.topSlot m d v).p = v := rfl
        rw [hp] at h8' hft hsp
        have hb := sameBytes_of_agree (hA.span.mono fun q hq => by rw [hsp]; exact hq) (by omega)
        exact u64At_same (sb_sub hb (Nat.le_refl v) (by omega))
  rw [hext]; exact hfit

theorem valueOf_frame {m m' : Memory} {d v : Nat} {x : Value} (hdv : DescriptorValid m d) (hval : ValueValid m d v x)
    (hda : AgreeOn (descriptorBytes m d) m m') (hva : AgreeOn (valueBytes m d v) m m') :
    valueOf m' d v = valueOf m d v := by
  unfold valueOf; simp only []; exact readTop_frame hdv hval hda hva

/-- `ssz_hash_tree_root`'s step-level reference is the same in `m'`, for a valid
descriptor and value, when `m'` agrees on the descriptor's bytes and the value's bytes. -/
theorem hashTreeRootWalk_frame {m m' : Memory} {d v : Nat} {x : Value} (hdv : DescriptorValid m d)
    (hval : ValueValid m d v x) (hda : AgreeOn (descriptorBytes m d) m m') (hva : AgreeOn (valueBytes m d v) m m')
    (ss : Nat) : hashTreeRootWalk m' d v ss = hashTreeRootWalk m d v ss := by
  have hA := topAgree hdv hval hda hva
  have hS := hA.same
  have hL : LevelOf (descriptorAt m d) m (descriptorAt m d).root (MerkleLinks.topSlot m d v)
      (valueLevel (descriptorAt m d) m (descriptorAt m d).root (MerkleLinks.topSlot m d v)) := ⟨hA.slot, Or.inl rfl⟩
  have e1 : valueLevelWalk (descriptorAt m' d) m' (descriptorAt m' d).root (topSlotRef m' d v) =
      valueLevel (descriptorAt m d) m (descriptorAt m d).root (MerkleLinks.topSlot m d v) := by
    rw [topSlotRef_eq, topSlot_frame hdv hda, hS.root, valueLevelWalk_frame hA,
      ValueLevelWalk.valueLevelWalk_eq _ (noKindZero_of hdv) (ValueLevelWalk.spineOk m d hdv)]
  unfold hashTreeRootWalk
  simp only
  rw [rootNode_frame hdv hda, e1, valueFuel_same hS,
    levelRoot_frame hA hL _ (valueFuel_ge _), topSlotRef_eq, ValueLevelWalk.valueLevelWalk_eq _ (noKindZero_of hdv) (ValueLevelWalk.spineOk m d hdv)]

end Ssz.Proofs.Reference.Frame
