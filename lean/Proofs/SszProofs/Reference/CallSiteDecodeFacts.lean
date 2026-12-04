import SszProofs.Reference.CallSiteDecodeRel
import SszProofs.Reference.CallSiteEncodeLevels

/-!
Call-site lemmas, decode part 3: two facts of each child call of `DecCall`.

- `call_levels`: the child's node has fewer levels of nested types than the caller's, except
  at label 30, where a variable-size container in place calls itself as a nested value (same
  node; the caller's slot `SSZ_FORM_PLACE`, the child's `SSZ_FORM_NESTED`). So the calls
  form at most two frames for each level (the bound of `CallSiteDecodeBounds`).
- `call_var`: a variable-size child has a variable-size caller.
-/

namespace Ssz.Proofs.Reference.CallSite.DecodeRel

open Crypto.Baseline Ssz.Layout Ssz.Reference
  Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.EncodeLevels

variable {D : Descriptor} {m : Memory} {e pos0 F i : Nat} {s : SlotRef} {scope : Nat} {st : DState}

/-- A caller that reaches label 30 has a variable-size vector or list node there, unless the
node is a container, a `ByteList` or a `BitList`. -/
theorem part_seq (hN : MerkleSeq.AllValid D) (hp : CallOk D e pos0 (F + 1) i s scope st) {r b : Nat} {st0 : DState}
    (hP : PartAt D i s st r b st0) (hk1 : (nodeRec D i).kind ≠ kindContainer)
    (hk2 : (nodeRec D i).kind ≠ kindByteList) (hk3 : (nodeRec D i).kind ≠ kindBitList) :
    (nodeRec D i).kind = kindVector ∨ (nodeRec D i).kind = kindList := by
  obtain ⟨⟨⟨hi, hform, ⟨dd, hdd, hwd⟩, _, _⟩, _⟩, _⟩ := hp
  have hs : (nodeRec D i).sszSize = 0 := by
    rcases hP with ⟨hpl, _⟩ | ⟨_, hs, _⟩
    · rcases hform with h | ⟨h, _⟩
      · exact absurd h hpl
      · exact h
    · exact hs
  rcases DecodeComposes.var_kinds hN D.fuel i dd hdd hwd _ (node_of_lt hi) hs with h | h | h | h | h
  · exact absurd h hk2
  · exact absurd h hk3
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h hk1

theorem fields_node (hp : CallOk D e pos0 (F + 1) i s scope st) {v : Nat} {st0 : DState}
    (hF : FieldsAt D i s st v st0) : D.node? i = some (nodeRec D i) ∧ (nodeRec D i).kind = kindContainer :=
  ⟨node_of_lt hp.1.1.1, hF.1⟩

/-- Fewer levels for the child, except at label 30. -/
theorem call_levels (hN : MerkleSeq.AllValid D) (hp : CallOk D e pos0 (F + 1) i s scope st) {j : Nat} {t : SlotRef}
    {sc : Nat} {st' : DState} (h : DecCall D m e F i s scope st j t sc st') :
    (j = i ∧ s.form = formPlace ∧ (nodeRec D i).sszSize = 0 ∧ (nodeRec D i).kind = kindContainer ∧
        t.form = formNested) ∨
      levelsOf D j + 1 ≤ levelsOf D i := by
  have hn := node_of_lt hp.1.1.1
  cases h with
  | vec hpl hs hk hv hsc k hkl _ hpre => exact Or.inr (elem_levels_lt D hN i _ hn (Or.inl hv))
  | contPart hpl hs hk => exact Or.inl ⟨rfl, hpl, hs, hk, rfl⟩
  | fixedField v st0 hF k hkl hfv _ hpre =>
    exact Or.inr (field_levels_lt D hN i _ hn hF.1 _ (List.getElem_mem hkl))
  | varField v st0 st1 hF hpass f0 rest hfl hfirst hchk k hkl _ hpre =>
    have hmem := List.getElem_mem hkl
    generalize (varSpans m st0.pos scope (f0 :: rest))[k] = x at hmem ⊢
    have h1 := (varSpans_mem m st0.pos scope (f0 :: rest) x hmem).1
    rw [← hfl] at h1
    exact Or.inr (field_levels_lt D hN i _ hn hF.1 _ (List.mem_filter.mp h1).1)
  | elemFixed r b st0 hP hk1 hk2 hk3 hes hsc0 hdiv hlen k hkl _ hpre =>
    exact Or.inr (elem_levels_lt D hN i _ hn (part_seq hN hp hP hk1 hk2 hk3))
  | elemNested r b st0 hP hk1 hk2 hk3 hes hne count htab hchk k hkl _ hpre =>
    exact Or.inr (elem_levels_lt D hN i _ hn (part_seq hN hp hP hk1 hk2 hk3))

/-- A variable-size child has a variable-size caller. -/
theorem call_var (hN : MerkleSeq.AllValid D) (hp : CallOk D e pos0 (F + 1) i s scope st) {j : Nat} {t : SlotRef}
    {sc : Nat} {st' : DState} (h : DecCall D m e F i s scope st j t sc st') (hj : (nodeRec D j).sszSize = 0) :
    (nodeRec D i).sszSize = 0 := by
  have hn := node_of_lt hp.1.1.1
  have hform := hp.1.1.2.1
  have hpart : ∀ {r b : Nat} {st0 : DState}, PartAt D i s st r b st0 → (nodeRec D i).sszSize = 0 := by
    intro r b st0 hP
    rcases hP with ⟨hpl, _⟩ | ⟨_, hs, _⟩
    · rcases hform with h | ⟨h, _⟩
      · exact absurd h hpl
      · exact h
    · exact hs
  have hcont : ∀ f, f ∈ fieldRecs D (nodeRec D i) → (nodeRec D f.node).sszSize = 0 →
      (nodeRec D i).kind = kindContainer → (nodeRec D i).sszSize = 0 := by
    intro f hf h0 hkc
    obtain ⟨fs, hfs, _, _, _, hvar⟩ := EncodeComposes.container_facts D hN i _ hn hkc
    rw [EncodeComposes.fieldRecs_eq D _ fs hfs] at hf
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
    exact hvar ⟨k, hk, h0⟩
  cases h with
  | vec hpl hs hk hv hsc k hkl _ hpre =>
    obtain ⟨en, hen, _, hsz⟩ := EncodeComposes.vector_facts D hN i _ hn hv
    rw [EncodeComposes.nodeRec_of hen] at hj
    rw [hsz, if_neg (by simpa using hj)]
  | contPart hpl hs hk => exact hs
  | fixedField v st0 hF k hkl hfv _ hpre => exact hcont _ (List.getElem_mem hkl) hj hF.1
  | varField v st0 st1 hF hpass f0 rest hfl hfirst hchk k hkl _ hpre =>
    have hmem := List.getElem_mem hkl
    generalize (varSpans m st0.pos scope (f0 :: rest))[k] = x at hmem hj
    have h1 := (varSpans_mem m st0.pos scope (f0 :: rest) x hmem).1
    rw [← hfl] at h1
    exact hcont _ (List.mem_filter.mp h1).1 hj hF.1
  | elemFixed r b st0 hP _ _ _ _ _ _ _ _ _ _ _ => exact hpart hP
  | elemNested r b st0 hP _ _ _ _ _ _ _ _ _ _ _ _ => exact hpart hP

end Ssz.Proofs.Reference.CallSite.DecodeRel
