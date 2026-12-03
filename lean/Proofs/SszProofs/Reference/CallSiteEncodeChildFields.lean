import SszProofs.Reference.CallSiteEncodeChildReads2

/-!
Call-site lemmas, part 7n: the two container passes of label 40.

For a call whose step walks the fields of a container at `v` (`encBody = .fields v`), with
`fs := fieldRecs D (nodeRec D i)` and `child := encWalk D m (fuelC D)`:
- `fields_count`: `fs.length = (nodeRec D i).length` and
  `(nodeRec D i).element + fs.length ≤ D.fieldsCount`;
- `pass1_offset`: pass 1 puts field `k` at its `ssz_offset`:
  `(fixedPre child v fs k .empty).size = fs[k].sszOffset` (a fixed field encodes to exactly
  its `ssz_size` bytes, `fixed_size`; a variable field leaves a 4-byte hole);
- `pass1_hole`: a variable field's hole lies inside pass 1's bytes:
  `fs[k].sszOffset + 4 ≤ (encFixedPass child v fs .empty).size`, so pass 2's patch at the
  container's start plus `ssz_offset` lands exactly on it.
`*_entry` give the same from `EncodeValue.entry m a` alone.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.EncodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleBase
  Ssz.Contract.L0

theorem fold_sizes {α : Type} (g : ByteArray → α → ByteArray) (w : α → Nat) :
    ∀ (l : List α) (o : ByteArray), (∀ f ∈ l, ∀ o, (g o f).size = o.size + w f) →
      (l.foldl g o).size = o.size + (l.map w).sum
  | [], o, _ => by simp
  | f :: l, o, h => by
    rw [List.foldl_cons, fold_sizes g w l (g o f) (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      h f (List.mem_cons_self) o]
    simp; omega

section
variable {D : Descriptor} {m : Memory}

theorem fieldRecs_length (n : TypeNode) : (fieldRecs D n).length = n.length := by
  simp [fieldRecs]

/-- The field records of a valid container node lie in the descriptor's field table. -/
theorem fields_count (hN : AllValid D) {i v : Nat} {s : SlotRef} (hi : i < D.nodesCount)
    (hb : encBody D m i s = .fields v) :
    (fieldRecs D (nodeRec D i)).length = (nodeRec D i).length ∧
      (nodeRec D i).element + (fieldRecs D (nodeRec D i)).length ≤ D.fieldsCount := by
  refine ⟨fieldRecs_length _, ?_⟩
  rw [fieldRecs_length]
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
  have hrec : nodeRec D i = n := EncodeComposes.nodeRec_of hn
  have hco := (step_fields (child := fun _ _ o => o) hb .empty).2
  rw [hrec] at hco ⊢
  obtain ⟨fs, hfs, hne, _⟩ := EncodeComposes.container_facts D hN i n hn hco
  have hfl := MerkleNodes.fieldsOf_length D n fs hfs
  have hpos : 1 ≤ n.length := by
    cases fs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hfl; omega
  obtain ⟨hl, hget⟩ := option_mapM_spec _ _ fs hfs
  have h := hget (n.length - 1) (by simp; omega) (by omega)
  simp only [List.getElem_range] at h
  unfold Descriptor.field? at h
  split at h
  · omega
  · cases h

/-- One field of pass 1 adds the field's fixed-part width `fw`. -/
theorem fixedStep_size (hN : AllValid D) (hne : D.NoEmptyVector) {i v j : Nat} {s : SlotRef} {bytes : ByteArray}
    (hsv : SlotValid D m i s) (hp : encodeValue D m i s = .ok bytes) (hb : encBody D m i s = .fields v)
    (hj : j < (fieldRecs D (nodeRec D i)).length) (o : ByteArray) :
    (fixedStep (encWalk D m (fuelC D)) v o ((fieldRecs D (nodeRec D i))[j])).size =
      o.size + EncodeComposes.fw D ((fieldRecs D (nodeRec D i))[j]) := by
  obtain ⟨c, hcn, hvar⟩ := field_node hN hsv.1 hb hj
  unfold fixedStep EncodeComposes.fw EncodeComposes.headOf
  rw [EncodeComposes.nodeRec_of hcn]
  by_cases h0 : c.sszSize = 0
  · rw [if_pos (by rw [hvar]; simp [h0]), if_pos h0]
    simp [EncodeComposes.holeBytes_size]
  · rw [if_neg (by rw [hvar]; simp [h0]), if_neg h0]
    obtain ⟨cb, hcb, hw⟩ := fields_ok hN hne hsv hp hb j hj
    unfold fieldSlot at hcb
    rw [hw o, ByteArray.size_append, fixed_size hN hne hcn h0 hcb]

theorem offset_sum (hN : AllValid D) {i v k : Nat} {s : SlotRef} (hi : i < D.nodesCount)
    (hb : encBody D m i s = .fields v) (hk : k < (fieldRecs D (nodeRec D i)).length) :
    ((fieldRecs D (nodeRec D i))[k]).sszOffset =
      (((fieldRecs D (nodeRec D i)).take k).map (EncodeComposes.fw D)).sum := by
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
  have hrec : nodeRec D i = n := EncodeComposes.nodeRec_of hn
  have hco := (step_fields (child := fun _ _ o => o) hb .empty).2
  rw [hrec] at hco
  obtain ⟨fs, hfs, _, hrecs, _⟩ := EncodeComposes.container_facts D hN i n hn hco
  have heq : fieldRecs D (nodeRec D i) = fs := by rw [hrec]; exact EncodeComposes.fieldRecs_eq D n fs hfs
  have key : ∀ (l : List TypeField) (hl : l = fs) (hk : k < l.length),
      l[k].sszOffset = ((l.take k).map (EncodeComposes.fw D)).sum := by
    intro l hl hk; subst hl
    obtain ⟨_, _, _, _, hoff⟩ := hrecs k hk
    exact hoff
  exact key _ heq hk

/-- Pass 1 puts field `k` at its `ssz_offset`. -/
theorem pass1_offset (hN : AllValid D) (hne : D.NoEmptyVector) {i v k : Nat} {s : SlotRef} {bytes : ByteArray}
    (hsv : SlotValid D m i s) (hp : encodeValue D m i s = .ok bytes) (hb : encBody D m i s = .fields v)
    (hk : k < (fieldRecs D (nodeRec D i)).length) :
    (fixedPre (encWalk D m (fuelC D)) v (fieldRecs D (nodeRec D i)) k .empty).size =
      ((fieldRecs D (nodeRec D i))[k]).sszOffset := by
  rw [offset_sum hN hsv.1 hb hk]
  unfold fixedPre
  rw [fold_sizes _ (EncodeComposes.fw D) _ _ (fun f hf o => ?_)]
  · simp
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take hf)
    exact fixedStep_size hN hne hsv hp hb hj o

set_option maxHeartbeats 2000000 in
/-- A variable field's 4-byte hole lies inside pass 1's bytes. -/
theorem pass1_hole (hN : AllValid D) (hne : D.NoEmptyVector) {i v k : Nat} {s : SlotRef} {bytes : ByteArray}
    (hsv : SlotValid D m i s) (hp : encodeValue D m i s = .ok bytes) (hb : encBody D m i s = .fields v)
    (hk : k < (fieldRecs D (nodeRec D i)).length) (hv : fieldVariable ((fieldRecs D (nodeRec D i))[k]) = true) :
    ((fieldRecs D (nodeRec D i))[k]).sszOffset + 4 ≤
      (encFixedPass (encWalk D m (fuelC D)) v (fieldRecs D (nodeRec D i)) .empty).size := by
  have hg : ∀ o x, o.size ≤ (fixedStep (encWalk D m (fuelC D)) v o x).size := by
    intro o x; unfold fixedStep; split
    · simp
    · exact walk_size D m _ _ _ _
  have h1 := fold_at (fixedStep (encWalk D m (fuelC D)) v) hg _ k hk .empty
  rw [fixedStep_size hN hne hsv hp hb hk] at h1
  have h2 := pass1_offset hN hne hsv hp hb hk
  unfold fixedPre at h2
  rw [h2] at h1
  obtain ⟨c, hcn, hvar⟩ := field_node hN hsv.1 hb hk
  have h0 : c.sszSize = 0 := by rw [hvar] at hv; simpa using hv
  have hfw : EncodeComposes.fw D ((fieldRecs D (nodeRec D i))[k]'hk) = 4 := by
    generalize (fieldRecs D (nodeRec D i))[k]'hk = f at hcn ⊢
    have hz : (nodeRec D f.node).sszSize = 0 := by rw [EncodeComposes.nodeRec_of hcn]; exact h0
    unfold EncodeComposes.fw EncodeComposes.headOf
    rw [if_pos hz]
  rw [hfw] at h1
  unfold encFixedPass
  exact h1

end

/-! ## From the entry -/

section
variable {m : Memory} {a : EncodeCall.EArgs}
local notation "Ei" => Ssz.Contract.EncodeValue.nodeIndex
local notation "Es" => Ssz.Contract.EncodeValue.slotRef

theorem fields_count_entry (he : Ssz.Contract.EncodeValue.entry m a) {v : Nat}
    (hb : encBody (descriptorAt m a.desc) m (Ei m a) (Es m a) = .fields v) :
    (fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a))).length =
        (nodeRec (descriptorAt m a.desc) (Ei m a)).length ∧
      (nodeRec (descriptorAt m a.desc) (Ei m a)).element +
        (fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a))).length ≤
          (descriptorAt m a.desc).fieldsCount := by
  obtain ⟨hv, hsv, _⟩ := entry_parts he
  exact fields_count hv.2.2.2.2.2.2.2.2.1 hsv.1 hb

theorem pass1_offset_entry (he : Ssz.Contract.EncodeValue.entry m a) {v k : Nat}
    (hb : encBody (descriptorAt m a.desc) m (Ei m a) (Es m a) = .fields v)
    (hk : k < (fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a))).length) :
    (fixedPre (encWalk (descriptorAt m a.desc) m (fuelC (descriptorAt m a.desc))) v
        (fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a))) k .empty).size =
      ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]).sszOffset := by
  obtain ⟨hv, hsv, pb, hpb⟩ := entry_parts he
  exact pass1_offset hv.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.1 hsv hpb hb hk

theorem pass1_hole_entry (he : Ssz.Contract.EncodeValue.entry m a) {v k : Nat}
    (hb : encBody (descriptorAt m a.desc) m (Ei m a) (Es m a) = .fields v)
    (hk : k < (fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a))).length)
    (hvar : fieldVariable ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]) = true) :
    ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]).sszOffset + 4 ≤
      (encFixedPass (encWalk (descriptorAt m a.desc) m (fuelC (descriptorAt m a.desc))) v
        (fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a))) .empty).size := by
  obtain ⟨hv, hsv, pb, hpb⟩ := entry_parts he
  exact pass1_hole hv.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.1 hsv hpb hb hk hvar

end

end Ssz.Proofs.Reference.CallSite.EncodeChild
