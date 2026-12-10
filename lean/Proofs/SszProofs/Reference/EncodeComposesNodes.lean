import SszProofs.Reference.ChildBuild
import SszReference.Reference.EncodeWalk

/-!
Descriptor facts of `EncodeComposes`: a container's field records (flag and SSZ
offset of each field, its SSZ size) and a vector's SSZ size, read off the builder's
numbers.
-/
namespace Ssz.Proofs.Reference.EncodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.ChildBuild

/-- The bytes a type takes in the fixed part: its SSZ size, or 4 for an offset. -/
def headOf (ssz : Nat) : Nat := if ssz = 0 then 4 else ssz

def wsum (l : List Builder.Info) : Nat := (l.map fun f => headOf f.ssz).sum

/-- The fixed-part width of a field record. -/
def fw (D : Descriptor) (f : TypeField) : Nat := headOf (nodeRec D f.node).sszSize

theorem nodeRec_of {D : Descriptor} {i : Nat} {n : TypeNode} (hn : D.node? i = some n) : nodeRec D i = n := by
  unfold Descriptor.node? at hn
  split at hn
  · cases hn; rfl
  · cases hn

theorem cf_prefix : ∀ (infos : List Builder.Info) acc, ∃ nr, (infos.foldl cfStep acc).1 = acc.1 ++ nr
  | [], acc => ⟨[], by simp⟩
  | f :: rest, acc => by
    obtain ⟨nr, h⟩ := cf_prefix rest (cfStep acc f)
    obtain ⟨r, a, s, l⟩ := acc
    refine ⟨[(Builder.roundUp a f.align, s, if f.ssz = 0 then 1 else 0)] ++ nr, ?_⟩
    rw [List.foldl_cons, h]
    simp [cfStep]

theorem cf_total : ∀ (infos : List Builder.Info) acc, (infos.foldl cfStep acc).2.2.1 = acc.2.2.1 + wsum infos
  | [], acc => by simp [wsum]
  | f :: rest, acc => by
    rw [List.foldl_cons, cf_total rest]
    obtain ⟨r, a, s, l⟩ := acc
    simp [cfStep, wsum, headOf]
    omega

theorem cf_rec : ∀ (infos : List Builder.Info) acc k (hk : k < infos.length),
    ∃ a, ((infos.foldl cfStep acc).1)[acc.1.length + k]? =
      some (a, acc.2.2.1 + wsum (infos.take k), if infos[k].ssz = 0 then 1 else 0)
  | [], _, k, hk => by simp at hk
  | f :: rest, acc, 0, _ => by
    obtain ⟨nr, h⟩ := cf_prefix rest (cfStep acc f)
    rw [List.foldl_cons, h]
    obtain ⟨r, a, s, l⟩ := acc
    refine ⟨Builder.roundUp a f.align, ?_⟩
    simp [cfStep, wsum, List.getElem?_append_right]
  | f :: rest, acc, k + 1, hk => by
    obtain ⟨a', h⟩ := cf_rec rest (cfStep acc f) k (by simpa using hk)
    refine ⟨a', ?_⟩
    rw [List.foldl_cons]
    obtain ⟨r, a, s, l⟩ := acc
    have hl : (cfStep (r, a, s, l) f).1.length = r.length + 1 := by simp [cfStep]
    rw [hl, show r.length + 1 + k = r.length + (k + 1) by omega] at h
    rw [h]
    simp [cfStep, wsum, headOf]
    omega

/-- The records of the fields of a container: offsets as the builder computes them, bit 0 of
the flags too (a progressive container only adds its layout positions in bits 8 and up). -/
theorem fields_rec (fs : List TypeField) (recs : List (Nat × Nat × Nat)) (spine : Prop) [Decidable spine]
    (hmap : fs.map (fun f => (f.memOffset, f.sszOffset, f.flags)) =
      if spine then Builder.placeFlags recs (fs.map TypeField.position) else recs)
    (k : Nat) (hk : k < fs.length) (hrk : k < recs.length) :
    fs[k].memOffset = recs[k].1 ∧ fs[k].sszOffset = recs[k].2.1 ∧ fs[k].flags % 2 = recs[k].2.2 % 2 := by
  have h1 := congrArg (fun l => l[k]?) hmap
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk] at h1
  by_cases hsp : spine
  · rw [if_pos hsp, placeFlags_get recs _ k hrk (by rw [List.length_map]; exact hk)] at h1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨h2, h3, h4⟩ := h1
    refine ⟨h2, h3, ?_⟩
    rw [h4]
    simp only [fieldPositionShift]
    omega
  · rw [if_neg hsp, List.getElem?_eq_getElem hrk] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    exact ⟨by rw [← h1], by rw [← h1], by rw [← h1]⟩

/-- The facts of a container node: its field records, each field's flag and SSZ
offset, and its SSZ size. -/
theorem container_facts (D : Descriptor) (hN : MerkleSeq.AllValid D) (i : Nat) (n : TypeNode)
    (hn : D.node? i = some n) (hk : n.kind = kindContainer) :
    ∃ fs, D.fieldsOf n = some fs ∧ fs ≠ [] ∧
      (∀ k (hk : k < fs.length), ∃ c, D.node? fs[k].node = some c ∧ i < fs[k].node ∧
        fieldVariable fs[k] = decide (c.sszSize = 0) ∧ fs[k].sszOffset = ((fs.take k).map (fw D)).sum) ∧
      ((∀ k (hk : k < fs.length), (nodeRec D fs[k].node).sszSize ≠ 0) → n.sszSize = (fs.map (fw D)).sum) ∧
      ((∃ k, ∃ hk : k < fs.length, (nodeRec D fs[k].node).sszSize = 0) → n.sszSize = 0) := by
  obtain ⟨n', x, hn', hx, hs, _, _, _, _, _, _, hcont, _, _, _⟩ := hN i (node_lt hn)
  rw [hn] at hn'; cases hn'
  obtain ⟨_, fs, hfs, hlt, hmap⟩ := hcont hk
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn] at hx'
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kind_ne_basic (Or.inr (Or.inr hk))
  have k7 : ¬(n.kind = kindVector ∨ n.kind = kindList) := by rw [hk]; decide
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_neg k7, if_pos hk] at hx'
  simp only [hfs, bind, Option.bind_some] at hx'
  split at hx'; · cases hx'
  rename_i hne
  cases hinf : fs.mapM (fun f => Builder.info D D.nodesCount f.node) with
  | none => simp [hinf] at hx'
  | some infos =>
  simp only [hinf, Option.bind_some, pure] at hx'
  obtain ⟨hil, higet⟩ := option_mapM_spec _ _ infos hinf
  -- each info's size is its node's
  have hsz : ∀ k (h₁ : k < fs.length) (h₂ : k < infos.length), infos[k].ssz = (nodeRec D fs[k].node).sszSize := by
    intro k h₁ h₂
    have hy := higet k h₁ h₂
    obtain ⟨hl1, hl2⟩ := hlt fs[k] (List.getElem_mem h₁)
    cases hc : D.node? fs[k].node with
    | none => simp [Descriptor.node?, hl2] at hc
    | some c => rw [nodeRec_of hc]; exact (child_info D hN _ c _ hc hy).1.symm
  have hws : ∀ j, j ≤ fs.length → wsum (infos.take j) = ((fs.take j).map (fw D)).sum := by
    intro j hj
    induction j with
    | zero => simp [wsum]
    | succ j ih =>
      rw [List.take_succ, List.take_succ, List.map_append, List.sum_append, ← ih (by omega)]
      simp only [wsum, List.map_append, List.sum_append]
      congr 1
      simp only [List.getElem?_eq_getElem (show j < infos.length by omega),
        List.getElem?_eq_getElem (show j < fs.length by omega)]
      simp [fw, hsz j (by omega) (by omega)]
  generalize hcf : Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at hx'
  obtain ⟨recs, at_, sz, lg⟩ := cf
  have htot := cf_total infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1)
  rw [← containerFields_eq, hcf] at htot
  simp only [Nat.zero_add] at htot
  have hrecs : fs.map (fun f => (f.memOffset, f.sszOffset, f.flags)) =
      if n.chunks = chunksSpine then Builder.placeFlags recs (fs.map TypeField.position) else recs := by
    split at hx' <;> (cases hx'; simpa [Builder.finish] using hmap)
  refine ⟨fs, hfs, by simpa using hne, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨hl1, hl2⟩ := hlt fs[k] (List.getElem_mem hk)
    cases hc : D.node? fs[k].node with
    | none => simp [Descriptor.node?, hl2] at hc
    | some c =>
    refine ⟨c, rfl, hl1, ?_⟩
    obtain ⟨a, ha⟩ := cf_rec infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1) k (by omega)
    rw [← containerFields_eq, hcf] at ha
    simp only [List.length_nil, Nat.zero_add] at ha
    have hrk : k < recs.length := (List.getElem?_eq_some_iff.mp ha).1
    obtain ⟨_, h2, h3⟩ := fields_rec fs recs _ hrecs k hk hrk
    have hrv := Option.some.inj ((List.getElem?_eq_getElem hrk).symm.trans ha)
    rw [hrv] at h2 h3
    have hck := hsz k hk (by omega)
    rw [nodeRec_of hc] at hck
    refine ⟨?_, ?_⟩
    · unfold fieldVariable; rw [h3, ← hck]
      by_cases h0 : infos[k].ssz = 0 <;> simp [h0]
    · rw [h2, hws k (by omega)]
  · intro hall
    have hnv : (infos.any fun f => f.ssz = 0) = false := by
      rw [Bool.eq_false_iff]; intro h
      obtain ⟨f, hf, h0⟩ := List.any_eq_true.mp h
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
      exact hall j (by omega) (by rw [← hsz j (by omega) hj]; simpa using h0)
    rw [hnv] at hx'
    simp only [Bool.false_eq_true, if_false] at hx'
    cases hx'
    simp only [Builder.finish] at hs
    have h1 := hws fs.length (Nat.le_refl _)
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h1
    rw [hs, htot, h1]
  · rintro ⟨k, hk, h0⟩
    have hv : (infos.any fun f => f.ssz = 0) = true :=
      List.any_eq_true.mpr ⟨infos[k]'(by omega), List.getElem_mem _, by simp [hsz k hk (by omega), h0]⟩
    rw [hv] at hx'
    simp only [if_true] at hx'
    cases hx'
    simpa [Builder.finish] using hs

/-- The SSZ size of a vector node. -/
theorem vector_facts (D : Descriptor) (hN : MerkleSeq.AllValid D) (i : Nat) (n : TypeNode)
    (hn : D.node? i = some n) (hk : n.kind = kindVector) :
    ∃ en, D.node? n.element = some en ∧ i < n.element ∧
      n.sszSize = if en.sszSize ≠ 0 then n.length * en.sszSize else 0 := by
  obtain ⟨n', x, hn', hx, hs', _, _, _, _, _, hseq, _⟩ := hN i (node_lt hn)
  rw [hn] at hn'; cases hn'
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn] at hx'
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kind_ne_basic (Or.inl hk)
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_pos (Or.inl hk)] at hx'
  cases hen : D.node? n.element with
  | none => simp [hen, bind] at hx'
  | some en =>
  cases he : Builder.info D D.nodesCount n.element with
  | none => simp [hen, he, bind] at hx'
  | some e =>
  simp only [hen, he, bind, Option.bind_some, pure] at hx'
  obtain ⟨cs, _⟩ := child_info D hN _ en e hen he
  refine ⟨en, rfl, (hseq (Or.inl hk)).1, ?_⟩
  split at hx'
  · rename_i h; cases hx'; simp only [Builder.finish] at hs'; rw [hs', cs, if_pos h.2]
  · rename_i h; cases hx'; simp only [Builder.finish] at hs'; rw [hs']
    by_cases h0 : en.sszSize = 0
    · simp [h0]
    · exact absurd ⟨hk, by rw [← cs]; exact h0⟩ h

/-- The walk's field records are the descriptor's. -/
theorem fieldRecs_eq (D : Descriptor) (n : TypeNode) (fs : List TypeField) (h : D.fieldsOf n = some fs) :
    fieldRecs D n = fs := by
  obtain ⟨hl, hg⟩ := option_mapM_spec _ _ fs h
  simp only [List.length_range] at hl
  apply List.ext_getElem
  · simp [fieldRecs, hl]
  · intro k h₁ h₂
    have := hg k (by simpa [fieldRecs] using h₁) h₂
    simp only [List.getElem_range] at this
    simp only [fieldRecs, List.getElem_map, List.getElem_range]
    unfold Descriptor.field? at this
    split at this
    · exact Option.some.inj this
    · cases this

end Ssz.Proofs.Reference.EncodeComposes
