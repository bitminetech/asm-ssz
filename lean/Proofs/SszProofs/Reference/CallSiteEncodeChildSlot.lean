import SszProofs.Reference.CallSiteEncodeChildMain
import SszProofs.Reference.ChildMain

/-!
Call-site lemmas, part 7j: the child slot of every call of the encode walk is a valid slot
whose bytes lie inside the parent's bytes (the `hcv` and `hsub` hypotheses of
`EncodeCall.encode_call`).

The walk's `encBody` takes the same branches as `valueLevel` (`body_elems_level`,
`body_fields_level`), so the child of call `k` is leaf `k` of the parent's `valueLevel`
(`childSlot`), and `ChildMain.child_of_slot` gives the two facts.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.EncodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleBase
  Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerklePart
  Ssz.Proofs.Reference.ChildSlot Ssz.Contract.L0 EthLib.Serialization.Ssz

section
variable {D : Descriptor} {m : Memory}

theorem node_of_encode {j : Nat} {t : SlotRef} {cb : ByteArray} {ok : Bool}
    (h : encodeValue D m j t = EncodeComposes.verdict ok cb) : ∃ c, D.node? j = some c := by
  unfold encodeValue at h
  cases hc : D.node? j with
  | some c => exact ⟨c, rfl⟩
  | none =>
    have hv : slotValue D m j t = none := by unfold slotValue; rw [hc]
    rw [hv] at h
    have hne : noCode ≠ Status.RANGE := by decide
    generalize D.descOf j = o at h
    cases o <;> cases ok <;> simp [EncodeComposes.verdict] at h <;> exact absurd h hne

theorem part_level_elems {n : TypeNode} {r b e c a depth i : Nat} (hn : D.node? i = some n)
    (h : EncodeChild.partBody m n r b = .elems e c a) :
    ∃ mix len, partLevel D depth i (b + partOffset m r) (partCount m r) = elementsLevel D depth e a c mix len := by
  unfold partBody at h
  rw [partLevel_eq D depth i _ _ n hn]
  by_cases h1 : n.kind = kindContainer
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h ⊢
  by_cases h4 : n.kind = kindByteList
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h ⊢
  by_cases h6 : n.kind = kindBitList
  · rw [if_pos h6] at h; cases h
  rw [if_neg h6] at h ⊢
  cases h
  by_cases h8 : n.kind = kindList
  · rw [if_pos h8]; exact ⟨1, _, rfl⟩
  · rw [if_neg h8]; exact ⟨0, 0, rfl⟩

theorem part_level_fields {n : TypeNode} {r b v depth i : Nat} (hn : D.node? i = some n)
    (h : EncodeChild.partBody m n r b = .fields v) :
    partLevel D depth i (b + partOffset m r) (partCount m r) = fieldsLevel D depth i v := by
  unfold partBody at h
  rw [partLevel_eq D depth i _ _ n hn]
  by_cases h1 : n.kind = kindContainer
  · rw [if_pos h1] at h; cases h; rw [if_pos h1]
  rw [if_neg h1] at h
  by_cases h4 : n.kind = kindByteList
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h
  by_cases h6 : n.kind = kindBitList
  · rw [if_pos h6] at h; cases h
  rw [if_neg h6] at h
  cases h

theorem body_elems_level {i : Nat} {s : SlotRef} {n : TypeNode} {e c a : Nat} (hn : D.node? i = some n)
    (h : encBody D m i s = .elems e c a) :
    ∃ depth mix len, valueLevel D m i s = elementsLevel D depth e a c mix len := by
  obtain ⟨p, b, form⟩ := s
  unfold encBody at h
  rw [EncodeComposes.nodeRec_of hn] at h
  simp only at h
  by_cases hf : form = formPlace
  · subst hf
    rw [if_neg (by decide)] at h
    have hv : valueLevel D m i ⟨p, b, formPlace⟩ =
        if n.sszSize ≠ 0 then
          (if n.kind = kindContainer then fieldsLevel D (depthFor n.chunks) i p
          else if n.kind = kindVector then elementsLevel D (depthFor n.chunks) n.element p n.length 0 0
          else packedLevel (depthFor n.chunks) p n.sszSize 0 0)
        else partLevel D (depthFor n.chunks) i (b + partOffset m p) (partCount m p) := by
      simp [valueLevel, hn]
    rw [hv]
    by_cases hs : n.sszSize = 0
    · rw [if_pos hs] at h
      rw [if_neg (by simp [hs])]
      obtain ⟨mix, len, hl⟩ := part_level_elems (depth := depthFor n.chunks) hn h
      exact ⟨_, mix, len, hl⟩
    · rw [if_neg hs] at h
      rw [if_pos hs]
      by_cases k9 : n.kind = kindContainer
      · rw [if_pos k9] at h; cases h
      rw [if_neg k9] at h ⊢
      by_cases kv : n.kind = kindVector
      · rw [if_pos kv] at h; cases h; rw [if_pos kv]; exact ⟨_, 0, 0, rfl⟩
      · rw [if_neg kv] at h; cases h
  · rw [if_pos hf] at h
    rw [MerkleVar.valueLevel_top D m i p b form n hn hf]
    by_cases k9 : n.kind = kindContainer
    · rw [if_pos k9] at h; cases h
    rw [if_neg k9] at h ⊢
    obtain ⟨mix, len, hl⟩ := part_level_elems (depth := depthFor n.chunks) hn h
    exact ⟨_, mix, len, hl⟩

theorem body_fields_level {i : Nat} {s : SlotRef} {n : TypeNode} {v : Nat} (hn : D.node? i = some n)
    (h : encBody D m i s = .fields v) : ∃ depth, valueLevel D m i s = fieldsLevel D depth i v := by
  obtain ⟨p, b, form⟩ := s
  unfold encBody at h
  rw [EncodeComposes.nodeRec_of hn] at h
  simp only at h
  by_cases hf : form = formPlace
  · subst hf
    rw [if_neg (by decide)] at h
    have hv : valueLevel D m i ⟨p, b, formPlace⟩ =
        if n.sszSize ≠ 0 then
          (if n.kind = kindContainer then fieldsLevel D (depthFor n.chunks) i p
          else if n.kind = kindVector then elementsLevel D (depthFor n.chunks) n.element p n.length 0 0
          else packedLevel (depthFor n.chunks) p n.sszSize 0 0)
        else partLevel D (depthFor n.chunks) i (b + partOffset m p) (partCount m p) := by
      simp [valueLevel, hn]
    rw [hv]
    by_cases hs : n.sszSize = 0
    · rw [if_pos hs] at h
      rw [if_neg (by simp [hs])]
      exact ⟨_, part_level_fields hn h⟩
    · rw [if_neg hs] at h
      rw [if_pos hs]
      by_cases k9 : n.kind = kindContainer
      · rw [if_pos k9] at h; cases h; rw [if_pos k9]; exact ⟨_, rfl⟩
      rw [if_neg k9] at h
      by_cases kv : n.kind = kindVector
      · rw [if_pos kv] at h; cases h
      · rw [if_neg kv] at h; cases h
  · rw [if_pos hf] at h
    rw [MerkleVar.valueLevel_top D m i p b form n hn hf]
    by_cases k9 : n.kind = kindContainer
    · rw [if_pos k9] at h; cases h; rw [if_pos k9]; exact ⟨_, rfl⟩
    rw [if_neg k9] at h ⊢
    exact ⟨_, part_level_fields hn h⟩
/-- A slot the reference gives a verdict for holds a value. -/
theorem value_of_encode {j : Nat} {t : SlotRef} {cb : ByteArray} {ok : Bool}
    (h : encodeValue D m j t = EncodeComposes.verdict ok cb) : (slotValue D m j t).isSome := by
  unfold encodeValue at h
  cases hv : slotValue D m j t with
  | some x => rfl
  | none =>
    rw [hv] at h
    have hne : noCode ≠ Status.RANGE := by decide
    generalize D.descOf j = o at h
    cases o <;> cases ok <;> simp [EncodeComposes.verdict] at h <;> exact absurd h hne

end

/-- The child slot of every call of the walk: valid, and inside the parent's bytes. -/
theorem call_slot {m : Memory} {d : Nat} (hv : DescriptorValid m d) {i : Nat} {s : SlotRef}
    (hsv : SlotValid (descriptorAt m d) m i s)
    {child : EncChild} {out : ByteArray} {j : Nat} {t : SlotRef} {pre : ByteArray}
    (hc : EncCall (descriptorAt m d) m child i s out j t pre) :
    SlotValid (descriptorAt m d) m j t ∧
      ∀ p, slotSpan (descriptorAt m d) m j t p → slotSpan (descriptorAt m d) m i s p := by
  have hN : AllValid (descriptorAt m d) := hv.2.2.2.2.2.2.2.2.1
  have hne : (descriptorAt m d).NoEmptyVector := hv.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨n, hn⟩ := MerkleLinks.node_some _ i hsv.1
  have hrec : nodeRec (descriptorAt m d) i = n := EncodeComposes.nodeRec_of hn
  cases hc with
  | elemFixed hb hs hbk hk =>
    rename_i c a k
    obtain ⟨cb, hcb, _⟩ := (elems_ok hN hne hsv hb hk).2.2.1 hs
    obtain ⟨en, hen⟩ := node_of_encode hcb
    have hre := EncodeComposes.nodeRec_of hen
    rw [hre] at hs hbk
    have hnb : ¬(en.sszSize ≠ 0 ∧ Descriptor.isBasicKind en.kind = true) := by
      intro ⟨_, hb2⟩
      simp only [Descriptor.isBasicKind, Bool.or_eq_true, beq_iff_eq] at hb2
      rcases hb2 with h | h <;> rw [h] at hbk <;> exact hbk (by decide)
    obtain ⟨depth, mix, len, hvl⟩ := body_elems_level hn hb
    have hL : elementsLevel (descriptorAt m d) depth j a c mix len =
        ⟨modeFixed, c, (descriptorAt m d).nodeAddr j, a, en.memSize, depth, mix, len, 0, 0⟩ := by
      unfold elementsLevel; simp only [hen, Option.getD_some]; rw [if_neg hnb, if_pos hs]
    have h := ChildMain.child_of_slot m d i s k hv hsv (by rw [hvl, hL]; show modeFixed ≠ modePacked; decide) (by rw [hvl, hL]; exact hk)
    rw [hvl, hL, childSlot_fixed _ m _ k rfl] at h
    simp only [MerkleLevels.nodeIndex_nodeAddr] at h
    unfold elemSlot; rw [hre]; exact h
  | elemVar hb hs hk =>
    rename_i c a k
    obtain ⟨cb, ok, hcb, _⟩ := (elems_ok hN hne hsv hb hk).2.2.2 hs
    obtain ⟨en, hen⟩ := node_of_encode hcb
    have hre := EncodeComposes.nodeRec_of hen
    rw [hre] at hs
    obtain ⟨depth, mix, len, hvl⟩ := body_elems_level hn hb
    have hL : elementsLevel (descriptorAt m d) depth j a c mix len =
        ⟨modeVariable, c, (descriptorAt m d).nodeAddr j, a, 0, depth, mix, len, 0, a⟩ := by
      unfold elementsLevel; simp only [hen, Option.getD_some]; rw [if_neg (by simp [hs]), if_neg (by simp [hs])]
    have h := ChildMain.child_of_slot m d i s k hv hsv (by rw [hvl, hL]; show modeVariable ≠ modePacked; decide) (by rw [hvl, hL]; exact hk)
    rw [hvl, hL, childSlot_var _ m _ k rfl] at h
    simp only [MerkleLevels.nodeIndex_nodeAddr] at h
    exact h
  | fieldFixed hb hk hv' =>
    rename_i v k
    have hco := (step_fields (child := fun _ _ o => o) hb .empty).2
    rw [hrec] at hco
    obtain ⟨fs, hfs, _⟩ := EncodeComposes.container_facts _ hN i n hn hco
    obtain ⟨depth, hvl⟩ := body_fields_level hn hb
    have hk' : k < fs.length := by rw [← EncodeComposes.fieldRecs_eq _ n fs hfs, ← hrec]; exact hk
    have hL := MerkleFixed.fieldsLevel_count (descriptorAt m d) depth i v n hn
    have h : SlotValid (descriptorAt m d) m (childSlot (descriptorAt m d) m (valueLevel (descriptorAt m d) m i s) k).1
        (childSlot (descriptorAt m d) m (valueLevel (descriptorAt m d) m i s) k).2 ∧
        ∀ p, slotSpan (descriptorAt m d) m (childSlot (descriptorAt m d) m (valueLevel (descriptorAt m d) m i s) k).1
          (childSlot (descriptorAt m d) m (valueLevel (descriptorAt m d) m i s) k).2 p →
          slotSpan (descriptorAt m d) m i s p :=
      ChildMain.child_of_slot m d i s k hv hsv (by rw [hvl, hL]; show modeFields ≠ modePacked; decide)
        (by rw [hvl, hL]; show k < n.length; rw [← fieldsOf_length _ n fs hfs]; exact hk')
    rw [hvl, childSlot_container _ m depth i v k n hn fs hfs hk'] at h
    have heq : fieldRecs (descriptorAt m d) (nodeRec (descriptorAt m d) i) = fs := by
      rw [hrec]; exact EncodeComposes.fieldRecs_eq _ n fs hfs
    rw [List.getElem_of_eq heq hk]
    exact h
  | fieldVar hb hk hv' =>
    rename_i v k
    have hco := (step_fields (child := fun _ _ o => o) hb .empty).2
    rw [hrec] at hco
    obtain ⟨fs, hfs, _⟩ := EncodeComposes.container_facts _ hN i n hn hco
    obtain ⟨depth, hvl⟩ := body_fields_level hn hb
    have hk' : k < fs.length := by rw [← EncodeComposes.fieldRecs_eq _ n fs hfs, ← hrec]; exact hk
    have hL := MerkleFixed.fieldsLevel_count (descriptorAt m d) depth i v n hn
    have h : SlotValid (descriptorAt m d) m (childSlot (descriptorAt m d) m (valueLevel (descriptorAt m d) m i s) k).1
        (childSlot (descriptorAt m d) m (valueLevel (descriptorAt m d) m i s) k).2 ∧
        ∀ p, slotSpan (descriptorAt m d) m (childSlot (descriptorAt m d) m (valueLevel (descriptorAt m d) m i s) k).1
          (childSlot (descriptorAt m d) m (valueLevel (descriptorAt m d) m i s) k).2 p →
          slotSpan (descriptorAt m d) m i s p :=
      ChildMain.child_of_slot m d i s k hv hsv (by rw [hvl, hL]; show modeFields ≠ modePacked; decide)
        (by rw [hvl, hL]; show k < n.length; rw [← fieldsOf_length _ n fs hfs]; exact hk')
    rw [hvl, childSlot_container _ m depth i v k n hn fs hfs hk'] at h
    have heq : fieldRecs (descriptorAt m d) (nodeRec (descriptorAt m d) i) = fs := by
      rw [hrec]; exact EncodeComposes.fieldRecs_eq _ n fs hfs
    rw [List.getElem_of_eq heq hk]
    exact h

end Ssz.Proofs.Reference.CallSite.EncodeChild
