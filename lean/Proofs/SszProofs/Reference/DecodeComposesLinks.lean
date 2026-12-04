import SszProofs.Reference.TopComposesFinal

/-!
The contract links of the decode walk with no `DecodeComposes`/`TopComposes`
hypothesis:

- `ssz_deserialize_size`: the contract result is exactly the walk's verdict and size.
- `ssz_decode_value` when `ctx.write` is 0 (the measure pass): the contract result is
  exactly the walk's verdict and cursor, given that the node's EthLib type is well
  formed (finding F3: the entry does not ask it for a node the root does not reach).

The `ssz_decode_value` link with `ctx.write` 1 and the `ssz_deserialize` link need what
the stores write (the images), which is not proved here.
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.TopComposes

/-- `ssz_deserialize_size` through the walk, for every entry. -/
theorem deserializeSize_link (m : Memory) (a : Contract.DeserializeSize.Args)
    (he : Contract.DeserializeSize.entry m a) (status : Nat) (m' : Memory) :
    Contract.DeserializeSize.spec.result m a status m' ↔
      match deserializeSizeWalk (descriptorAt m a.type) m (a.serialized + byteListOffset m a.serialized)
          (byteListCount m a.serialized) (scratchSize m a.scratch) with
      | .ok n => status = Status.OK ∧ HoldsU64 m' a.size n
      | .error c => status = c := by
  obtain ⟨hdv, _, _⟩ := he
  have hr : (descriptorAt m a.type).root < (descriptorAt m a.type).nodesCount := hdv.2.2.2.2.2.2.2.1
  obtain ⟨herr, hok⟩ := top_composes m a.type 0 (a.serialized + byteListOffset m a.serialized)
    (byteListCount m a.serialized) hdv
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
      obtain ⟨st, hst⟩ := hok val size hd
      rw [hst]; exact Iff.rfl

/-- `ssz_decode_value` with `ctx.write` 0 through the walk: the contract result is the
walk's verdict and cursor. -/
theorem decodeValue_link_measure (m : Memory) (a : Contract.DecodeValue.Args)
    (he : Contract.DecodeValue.entry m a) (hw0 : Contract.DecodeValue.writes m a = false)
    (hwf : ∃ dd, (Contract.DecodeValue.D m a).descOf (Contract.DecodeValue.nodeIndex m a) = some dd ∧
      dd.wellFormed = .ok ())
    (status : Nat) (m' : Memory) :
    Contract.DecodeValue.spec.result m a status m' ↔
      match decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
          (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
          (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
          ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ with
      | .ok st => status = Status.OK ∧ HoldsU64 m' a.cursor st.pos ∧ HoldsU64 m' (a.cursor + 8) st.next
      | .error c => status = c := by
  obtain ⟨⟨hdv, _⟩, hnode, _, _, _, _, hpe, _, hform, _⟩ := he
  have hi := nodeIndex_lt _ _ hnode
  have hnr : (((descriptorAt m a.desc).node? (Contract.DecodeValue.nodeIndex m a)).getD default) =
      nodeRec (descriptorAt m a.desc) (Contract.DecodeValue.nodeIndex m a) := by
    have h : (descriptorAt m a.desc).node? (Contract.DecodeValue.nodeIndex m a) =
        some (nodeRec (descriptorAt m a.desc) (Contract.DecodeValue.nodeIndex m a)) := by
      unfold Descriptor.node?; exact if_pos hi
    rw [h]; rfl
  have hform' : FormOk (descriptorAt m a.desc) (Contract.DecodeValue.nodeIndex m a)
      (Contract.DecodeValue.slotRef m a) := by
    simp only [Contract.DecodeValue.D] at hform
    rw [hnr] at hform
    exact hform
  obtain ⟨herr, hok⟩ := decode_composes m a.desc _ _ _ _ _ _ hdv hi hpe hform' hwf
  show Contract.DecodeValue.result m a status m' ↔ _
  unfold Contract.DecodeValue.result Contract.DecodeValue.reference
  simp only [Contract.DecodeValue.D] at herr hok hw0 ⊢
  cases hr : decodeValue (descriptorAt m a.desc) m (Contract.DecodeValue.nodeIndex m a)
      (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a) (Contract.DecodeValue.pos m a)
      (Contract.DecodeValue.next m a) (Contract.DecodeValue.endAddr m a) with
  | error c =>
    have h1 : decWalk (descriptorAt m a.desc) m (Contract.DecodeValue.endAddr m a) (valueFuel (descriptorAt m a.desc))
        (Contract.DecodeValue.nodeIndex m a) (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .error c := (herr c).mp hr
    rw [h1]
  | ok r =>
    obtain ⟨st, hst, hpos, hnext⟩ := hok r hr
    have h1 : decWalk (descriptorAt m a.desc) m (Contract.DecodeValue.endAddr m a) (valueFuel (descriptorAt m a.desc))
        (Contract.DecodeValue.nodeIndex m a) (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st := hst
    rw [h1]
    simp only [hpos, hnext, hw0, Bool.false_eq_true, false_implies, and_true]

end Ssz.Proofs.Reference.DecodeComposes
