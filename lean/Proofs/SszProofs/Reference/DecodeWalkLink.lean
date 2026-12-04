import SszReference.Reference.DecodeWalk
import SszReference.Contract.ssz_decode_value
import SszReference.Contract.ssz_deserialize
import SszReference.Contract.ssz_deserialize_size
import SszProofs.Reference.MerkleLevels

/-!
Links of the decode walk (`Reference.DecodeWalk`):

- the recursive result link: one call of `ssz_decode_value` is one `decStep` whose
  recursive calls are the walk one level down (`decWalk_succ`); a refusal of a child
  is the parent's refusal, and the cursor of the parent goes on from the child's
  (`fixedEntries_cons`, `fixedEntries_error`);
- the meaning of the stores (`lastStore`, `HoldsStores`);
- `DecodeComposes` and `TopComposes`: the walk agrees with `Reference.decodeValue`, and
  `DE_TOP` with `Reference.decode`;
- the contract results of `ssz_decode_value`, `ssz_deserialize_size` and
  `ssz_deserialize` stated through the walk, given those statements.
-/
namespace Ssz.Proofs.Reference.DecodeWalk

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

/-! ## The recursive result link -/

theorem decWalk_succ (D : Descriptor) (m : Memory) (e fuel i : Nat) (s : SlotRef) (scope : Nat) (st : DState) :
    decWalk D m e (fuel + 1) i s scope st = decStep D m (decWalk D m e fuel) e i s scope st := rfl

/-- Entries in place: the first entry's call, then the rest from its state. -/
theorem fixedEntries_succ (child : DecChild) (e count a stride b esz : Nat) (st : DState) :
    decFixedEntries child e (count + 1) a stride b esz st =
      (decFixedEntries child e count a stride b esz st).bind
        (fun st' => child e ⟨a + count * stride, b, formPlace⟩ esz st') := by
  unfold decFixedEntries
  rw [List.range_succ, List.foldlM_append]
  simp only [List.foldlM_cons, List.foldlM_nil]
  cases (List.range count).foldlM (fun st k => child e ⟨a + k * stride, b, formPlace⟩ esz st) st with
  | error c => rfl
  | ok st' =>
    show (child e ⟨a + count * stride, b, formPlace⟩ esz st' >>= pure) =
      child e ⟨a + count * stride, b, formPlace⟩ esz st'
    cases child e ⟨a + count * stride, b, formPlace⟩ esz st' <;> rfl

/-- A refusal of a child is the refusal of the loop. -/
theorem fixedEntries_error (child : DecChild) (e count a stride b esz : Nat) (st : DState) (c : Nat)
    (h : decFixedEntries child e count a stride b esz st = .error c) :
    decFixedEntries child e (count + 1) a stride b esz st = .error c := by
  rw [fixedEntries_succ, h]; rfl

/-- Label 288 keeps a refusal. -/
theorem finish_error (s : SlotRef) (c : Nat) : decFinish s (.error c) = .error c := rfl

/-- Label 288 on acceptance: the size store of a nested value. -/
theorem finish_ok (s : SlotRef) (st : DState) :
    decFinish s (.ok st) = .ok (if s.form = formNested then st.store (s.p, u64Bytes (st.next - s.p)) else st) := by
  unfold decFinish; by_cases h : s.form = formNested <;> simp [h]

/-! ## Stores -/

/-- The byte the stores leave at `p`: that of the last store covering `p`. -/
def lastStore : List (Nat × ByteArray) → Nat → Option UInt8
  | [], _ => none
  | (a, b) :: rest, p =>
    match lastStore rest p with
    | some x => some x
    | none => if a ≤ p ∧ p < a + b.size then some b[p - a]! else none

/-- Memory after the stores: each stored byte is the last store's. -/
def HoldsStores (m' : Memory) (ws : List (Nat × ByteArray)) : Prop :=
  ∀ p x, lastStore ws p = some x → byteAt m' p = x

/-! ## The composition statements -/

/-- The walk agrees with `Reference.decodeValue` on every node of a valid descriptor
whose EthLib type is well formed, for a slot form the contract allows, from a cursor
inside the encoding, when a `PartRef` slot lies below the parts: the same refusal, or
on acceptance the same cursor, and memory after the stores holds each written byte of
each image.

As first stated it had neither the slot form nor the well-formed type (finding F3):
a fixed-size node at `SSZ_FORM_NESTED` or `SSZ_FORM_TOP`, and a `ByteVector[0]` or
`BitVector[0]` node the root does not reach, made it false. The contract entry of
`ssz_decode_value` gives both. -/
def DecodeComposes : Prop :=
  ∀ (m : Memory) (d i : Nat) (s : SlotRef) (scope pos next e : Nat), DescriptorValid m d →
    i < (descriptorAt m d).nodesCount → pos ≤ e →
    (s.form = formPlace ∨
      ((nodeRec (descriptorAt m d) i).sszSize = 0 ∧ (s.form = formNested ∨ s.form = formTop))) →
    (∃ dd, (descriptorAt m d).descOf i = some dd ∧ dd.wellFormed = .ok ()) →
    (s.form = formPlace → (nodeRec (descriptorAt m d) i).sszSize = 0 → s.p + 16 ≤ next) →
    (∀ c, decodeValue (descriptorAt m d) m i s scope pos next e = .error c ↔
      decWalk (descriptorAt m d) m e (valueFuel (descriptorAt m d)) i s scope ⟨pos, next, []⟩ = .error c) ∧
    (∀ r, decodeValue (descriptorAt m d) m i s scope pos next e = .ok r →
      ∃ st, decWalk (descriptorAt m d) m e (valueFuel (descriptorAt m d)) i s scope ⟨pos, next, []⟩ = .ok st ∧
        st.pos = r.pos ∧ st.next = r.next ∧
        ∀ m', HoldsStores m' st.writes → ∀ w ∈ r.writes, HoldsWritten m' w.1 w.2)

/-- `DE_TOP` agrees with `Reference.decode`: the same refusal; on acceptance the same
size, and after a write pass at `v` into memory zeroed from `v` (from `v + 8` for a
variable-size root) up to the size, the bytes there are those of the top image. -/
def TopComposes : Prop :=
  ∀ (m : Memory) (d v start count : Nat), DescriptorValid m d → Fits start count →
    (∀ c, Reference.decode (descriptorAt m d) (bytesAt m start count) = .error c ↔
      deTopWalk (descriptorAt m d) m v start count = .error c) ∧
    (∀ val size, Reference.decode (descriptorAt m d) (bytesAt m start count) = .ok (val, size) →
      ∃ st img, deTopWalk (descriptorAt m d) m v start count = .ok (st, size) ∧
        topImage (descriptorAt m d) (descriptorAt m d).root val = some img ∧ img.size = size ∧
        let z := if (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize = 0 then 8 else 0
        ∀ k, z ≤ k → k < size → ((lastStore st.writes (v + k)).getD 0) = img.bytes[k]!)

/-! ## Contract results through the walk -/

theorem nodeIndex_lt (D : Descriptor) (a : Nat) (h : D.IsNodeAddr a) : D.nodeIndex a < D.nodesCount := by
  obtain ⟨i, hi, rfl⟩ := h
  rw [Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]; exact hi

/-- `ssz_decode_value`: from the walk's verdict, cursor and stores to the contract
result. -/
theorem result_of_walk_decodeValue (hc : DecodeComposes) (m : Memory) (a : Contract.DecodeValue.Args)
    (he : Contract.DecodeValue.entry m a)
    (status : Nat) (m' : Memory)
    (hw : match decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ with
      | .ok st => status = Status.OK ∧ HoldsU64 m' a.cursor st.pos ∧ HoldsU64 m' (a.cursor + 8) st.next ∧
          (Contract.DecodeValue.writes m a = true → HoldsStores m' st.writes)
      | .error c => status = c) :
    Contract.DecodeValue.spec.result m a status m' := by
  obtain ⟨⟨hdv, _⟩, hnode, _, _, _, _, hpe, _, hform, _, _, _, hpart, _, hwf, _⟩ := he
  have hi := nodeIndex_lt _ _ hnode
  have hnr : (((descriptorAt m a.desc).node? (Contract.DecodeValue.nodeIndex m a)).getD default) =
      nodeRec (descriptorAt m a.desc) (Contract.DecodeValue.nodeIndex m a) := by
    have h : (descriptorAt m a.desc).node? (Contract.DecodeValue.nodeIndex m a) =
        some (nodeRec (descriptorAt m a.desc) (Contract.DecodeValue.nodeIndex m a)) := by
      unfold Descriptor.node?; exact if_pos hi
    rw [h]; rfl
  obtain ⟨herr, hok⟩ := hc m a.desc _ _ _ _ _ _ hdv hi hpe
    (by simp only [Contract.DecodeValue.D] at hform; rw [hnr] at hform; exact hform) hwf (by
    intro h1 h2; apply hpart h1; simp only [Contract.DecodeValue.D] at h2 ⊢; rw [hnr]; exact h2)
  show Contract.DecodeValue.result m a status m'
  unfold Contract.DecodeValue.result Contract.DecodeValue.reference
  simp only [Contract.DecodeValue.D] at herr hok hw ⊢
  cases hr : decodeValue (descriptorAt m a.desc) m (Contract.DecodeValue.nodeIndex m a)
      (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a) (Contract.DecodeValue.pos m a)
      (Contract.DecodeValue.next m a) (Contract.DecodeValue.endAddr m a) with
  | error c =>
    have this : decWalk (descriptorAt m a.desc) m (Contract.DecodeValue.endAddr m a) (valueFuel (descriptorAt m a.desc)) (Contract.DecodeValue.nodeIndex m a) (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a) ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .error c := (herr c).mp hr
    rw [this] at hw
    exact hw
  | ok r =>
    obtain ⟨st, hst, hpos, hnext, hstores⟩ := hok r hr
    have hst' : decWalk (descriptorAt m a.desc) m (Contract.DecodeValue.endAddr m a) (valueFuel (descriptorAt m a.desc)) (Contract.DecodeValue.nodeIndex m a) (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a) ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st := hst
    rw [hst'] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    refine ⟨h1, hpos ▸ h2, hnext ▸ h3, fun hwr => hstores m' (h4 hwr)⟩

theorem scratchNeed_eq (m : Memory) (type : Nat) (hr : (descriptorAt m type).root < (descriptorAt m type).nodesCount) :
    Contract.L2.scratchNeed m type = (nodeRec (descriptorAt m type) (descriptorAt m type).root).scratch := by
  simp [Contract.L2.scratchNeed, rootNode, Descriptor.node?, hr, nodeRec]

theorem fits_bytes (m : Memory) (a : Nat) (h : ByteListHeader m a) :
    Fits (a + byteListOffset m a) (byteListCount m a) := by
  obtain ⟨_, _, _, h1, h2⟩ := h
  unfold Fits at *; omega

/-- `ssz_deserialize_size` through the walk. -/
theorem result_iff_walk_deserializeSize (hc : TopComposes) (m : Memory) (a : Contract.DeserializeSize.Args)
    (he : Contract.DeserializeSize.entry m a) (status : Nat) (m' : Memory) :
    Contract.DeserializeSize.spec.result m a status m' ↔
      match deserializeSizeWalk (descriptorAt m a.type) m (a.serialized + byteListOffset m a.serialized)
          (byteListCount m a.serialized) (scratchSize m a.scratch) with
      | .ok n => status = Status.OK ∧ HoldsU64 m' a.size n
      | .error c => status = c := by
  obtain ⟨hdv, hbl, _⟩ := he
  have hr : (descriptorAt m a.type).root < (descriptorAt m a.type).nodesCount := hdv.2.2.2.2.2.2.2.1
  obtain ⟨herr, hok⟩ := hc m a.type 0 _ _ hdv (fits_bytes m a.serialized hbl)
  show Contract.DeserializeSize.result m a status m' ↔ _
  unfold Contract.DeserializeSize.result Contract.DeserializeSize.reference deserializeSizeWalk
  rw [scratchNeed_eq m a.type hr]
  by_cases h1 : scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch
  · simp only [h1, if_true]
  · simp only [h1, if_false, Contract.DeserializeSize.D, Contract.DeserializeSize.encoding, byteListBytes]
    cases hd : Reference.decode (descriptorAt m a.type)
        (bytesAt m (a.serialized + byteListOffset m a.serialized) (byteListCount m a.serialized)) with
    | error c =>
      rw [(herr c).mp hd]; exact Iff.rfl
    | ok r =>
      obtain ⟨val, size⟩ := r
      obtain ⟨st, img, hst, _⟩ := hok val size hd
      rw [hst]; exact Iff.rfl

/-- What memory holds after `ssz_deserialize` by the walk: the stores of the write pass
over the zeroed range, and for a variable-size root the caller's `size` field. -/
def DeserializeHolds (fixedRoot : Bool) (m m' : Memory) (v status : Nat) : Except Nat DeserializeRun → Prop
  | .ok run => status = Status.OK ∧
      (∀ k, run.zeroFrom ≤ k → k < v + run.size → byteAt m' k = (lastStore run.writes k).getD 0) ∧
      (fixedRoot = false → u64At m' v = u64At m v)
  | .error c => status = c

theorem deserializeWalk_small (D : Descriptor) (m : Memory) (v vs start count ss : Nat)
    (h : ss < (nodeRec D D.root).scratch) : deserializeWalk D m v vs start count ss = .error Status.BUFFER_TOO_SMALL := by
  unfold deserializeWalk; rw [if_pos h]

theorem deserializeWalk_refuse (D : Descriptor) (m : Memory) (v vs start count ss c : Nat)
    (h : ¬ss < (nodeRec D D.root).scratch) (hc : deTopWalk D m 0 start count = .error c) :
    deserializeWalk D m v vs start count ss = .error c := by
  unfold deserializeWalk; rw [if_neg h, hc]

theorem deserializeWalk_room (D : Descriptor) (m : Memory) (v vs start count ss size : Nat) (st0 : DState)
    (h : ¬ss < (nodeRec D D.root).scratch) (h0 : deTopWalk D m 0 start count = .ok (st0, size))
    (hv : (nodeRec D D.root).sszSize = 0 ∧ vs < size) :
    deserializeWalk D m v vs start count ss = .error Status.BUFFER_TOO_SMALL := by
  unfold deserializeWalk; rw [if_neg h, h0]
  simp only
  rw [if_pos (by simpa using hv)]

theorem deserializeWalk_ok (D : Descriptor) (m : Memory) (v vs start count ss size size' : Nat) (st0 st : DState)
    (h : ¬ss < (nodeRec D D.root).scratch) (h0 : deTopWalk D m 0 start count = .ok (st0, size))
    (hv : ¬((nodeRec D D.root).sszSize = 0 ∧ vs < size)) (h1 : deTopWalk D m v start count = .ok (st, size')) :
    deserializeWalk D m v vs start count ss =
      .ok ⟨size, if (nodeRec D D.root).sszSize ≠ 0 then v else v + 8,
        v + size - (if (nodeRec D D.root).sszSize ≠ 0 then v else v + 8), st.writes⟩ := by
  unfold deserializeWalk; rw [if_neg h, h0]
  simp only
  rw [if_neg (by simpa using hv), h1]

/-- `ssz_deserialize`: from the walk's verdict and the memory after the zero fill and
the write pass to the contract result. -/
theorem result_of_walk_deserialize (hc : TopComposes) (m : Memory) (a : Contract.Deserialize.Args)
    (he : Contract.Deserialize.entry m a) (status : Nat) (m' : Memory)
    (hw : DeserializeHolds ((nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0) m m'
      a.value status (deserializeWalk (descriptorAt m a.type) m a.value (u64At m a.value)
        (a.serialized + byteListOffset m a.serialized) (byteListCount m a.serialized) (scratchSize m a.scratch))) :
    Contract.Deserialize.spec.result m a status m' := by
  obtain ⟨hdv, hbl, _⟩ := he
  have hr : (descriptorAt m a.type).root < (descriptorAt m a.type).nodesCount := hdv.2.2.2.2.2.2.2.1
  have hroot : Contract.Deserialize.root m a = nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root := by
    simp [Contract.Deserialize.root, rootNode, Descriptor.node?, hr, nodeRec]
  obtain ⟨herr, hok⟩ := hc m a.type 0 _ _ hdv (fits_bytes m a.serialized hbl)
  obtain ⟨_, hok'⟩ := hc m a.type a.value _ _ hdv (fits_bytes m a.serialized hbl)
  generalize hD : descriptorAt m a.type = D at hw herr hok hok' hroot hr
  generalize hN : nodeRec D D.root = N at hw hroot
  show Contract.Deserialize.result m a status m'
  unfold Contract.Deserialize.result Contract.Deserialize.reference
  rw [scratchNeed_eq m a.type (hD ▸ hr)]
  simp only [Contract.Deserialize.D, Contract.Deserialize.encoding, byteListBytes, hroot, hD, hN]
  by_cases h1 : scratchSize m a.scratch < N.scratch
  · rw [if_pos h1]
    rw [deserializeWalk_small D m _ _ _ _ _ (hN ▸ h1)] at hw; exact hw
  rw [if_neg h1]
  have h1' : ¬scratchSize m a.scratch < (nodeRec D D.root).scratch := hN ▸ h1
  cases hd : Reference.decode D (bytesAt m (a.serialized + byteListOffset m a.serialized) (byteListCount m a.serialized)) with
  | error c =>
    rw [deserializeWalk_refuse D m _ _ _ _ _ c h1' ((herr c).mp hd)] at hw; exact hw
  | ok r =>
    obtain ⟨val, size⟩ := r
    obtain ⟨st0, img0, hst0, _⟩ := hok val size hd
    obtain ⟨st, img, hst, himg, hsize, hbytes⟩ := hok' val size hd
    show (if N.sszSize = 0 ∧ u64At m a.value < size then status = Status.BUFFER_TOO_SMALL else _)
    by_cases hv : N.sszSize = 0 ∧ u64At m a.value < size
    · rw [if_pos hv]
      rw [deserializeWalk_room D m _ _ _ _ _ _ st0 h1' hst0 (hN ▸ hv)] at hw; exact hw
    rw [if_neg hv]
    have hrun := deserializeWalk_ok D m a.value _ _ _ _ _ _ st0 st h1' hst0 (hN ▸ hv) hst
    rw [hrun] at hw
    obtain ⟨hs, hz, hhead⟩ := hw
    rw [hN] at hz hbytes
    refine ⟨hs, img, himg, ?_⟩
    unfold Contract.Deserialize.HoldsValue
    rw [hroot]
    by_cases hfix : N.sszSize = 0
    · rw [if_pos hfix]
      refine ⟨hhead (by simp [hfix]), fun k hk8 hk => ?_⟩
      have hks : k < size := by rw [← hsize]; exact hk
      have := hz (a.value + k) (show (if N.sszSize ≠ 0 then a.value else a.value + 8) ≤ a.value + k by
        simp only [hfix, ne_eq, not_true_eq_false, if_false]; omega) (show a.value + k < a.value + size by omega)
      rw [this, hbytes k (by simp [hfix]; exact hk8) hks]
    · rw [if_neg hfix]
      intro k hk
      have hks : k < size := by rw [← hsize]; exact hk
      have := hz (a.value + k) (show (if N.sszSize ≠ 0 then a.value else a.value + 8) ≤ a.value + k by
        simp only [hfix, ne_eq, not_false_eq_true, if_true]; omega) (show a.value + k < a.value + size by omega)
      rw [this, hbytes k (by simp [hfix]) hks]

end Ssz.Proofs.Reference.DecodeWalk
