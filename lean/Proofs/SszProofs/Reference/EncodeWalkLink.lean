import SszReference.Reference.EncodeWalk
import SszReference.Contract.ssz_encode_value
import SszReference.Contract.ssz_serialize
import SszReference.Contract.ssz_serialize_size
import SszProofs.Reference.Composition

/-!
Links of the encode walk (`Reference.EncodeWalk`):

- the recursive result link: one call of `ssz_encode_value` is one `encStep` whose
  recursive calls are the walk one level down (`encWalk_succ`), branch by branch
  (`step_*`);
- `EncodeComposes`: the walk gives the bytes of `Reference.encodeValue` whenever the
  reference gives them, for every valid descriptor;
- the contract results of `ssz_encode_value`, `ssz_serialize` and
  `ssz_serialize_size` stated through the walk, given `EncodeComposes`
  (`result_iff_walk_*`).
-/
namespace Ssz.Proofs.Reference.EncodeWalk

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

/-! ## The recursive result link -/

/-- One call is one step; its recursive calls are the walk with one level less. -/
theorem encWalk_succ (D : Descriptor) (m : Memory) (fuel i : Nat) (s : SlotRef) (out : ByteArray) :
    encWalk D m (fuel + 1) i s out = encStep D m (encWalk D m fuel) i s out := rfl

theorem step_top_container (D : Descriptor) (m : Memory) (child : EncChild) (i : Nat) (s : SlotRef)
    (out : ByteArray) (hf : s.form ≠ formPlace) (hk : (nodeRec D i).kind = kindContainer) :
    encStep D m child i s out = encFields D child (nodeRec D i) s.p out := by
  simp [encStep, hf, hk]

theorem step_top_part (D : Descriptor) (m : Memory) (child : EncChild) (i : Nat) (s : SlotRef)
    (out : ByteArray) (hf : s.form ≠ formPlace) (hk : (nodeRec D i).kind ≠ kindContainer) :
    encStep D m child i s out = encPart D m child (nodeRec D i) (s.p + 8) s.p out := by
  simp [encStep, hf, hk]

theorem step_place_part (D : Descriptor) (m : Memory) (child : EncChild) (i : Nat) (s : SlotRef)
    (out : ByteArray) (hf : s.form = formPlace) (hs : (nodeRec D i).sszSize = 0) :
    encStep D m child i s out = encPart D m child (nodeRec D i) s.p s.b out := by
  simp [encStep, hf, hs]

theorem step_place_container (D : Descriptor) (m : Memory) (child : EncChild) (i : Nat) (s : SlotRef)
    (out : ByteArray) (hf : s.form = formPlace) (hs : (nodeRec D i).sszSize ≠ 0)
    (hk : (nodeRec D i).kind = kindContainer) :
    encStep D m child i s out = encFields D child (nodeRec D i) s.p out := by
  simp [encStep, hf, hs, hk]

theorem step_place_vector (D : Descriptor) (m : Memory) (child : EncChild) (i : Nat) (s : SlotRef)
    (out : ByteArray) (hf : s.form = formPlace) (hs : (nodeRec D i).sszSize ≠ 0)
    (hk : (nodeRec D i).kind = kindVector) :
    encStep D m child i s out = encElems D m child (nodeRec D i).element (nodeRec D i).length s.p out := by
  have h2 : (kindVector = kindContainer) ↔ False := by decide
  simp [encStep, hf, hs, hk, h2]

theorem step_place_bytes (D : Descriptor) (m : Memory) (child : EncChild) (i : Nat) (s : SlotRef)
    (out : ByteArray) (hf : s.form = formPlace) (hs : (nodeRec D i).sszSize ≠ 0)
    (hc : (nodeRec D i).kind ≠ kindContainer) (hv : (nodeRec D i).kind ≠ kindVector) :
    encStep D m child i s out = out ++ bytesAt m s.p (nodeRec D i).sszSize := by
  simp [encStep, hf, hs, hc, hv]

/-- The container's two passes: pass 1 from the bytes so far, pass 2 from its result
with the container's start. -/
theorem fields_passes (D : Descriptor) (child : EncChild) (n : TypeNode) (v : Nat) (out : ByteArray) :
    encFields D child n v out =
      encVarPass child v out.size (fieldRecs D n) (encFixedPass child v (fieldRecs D n) out) := rfl

/-! ## The composition statement -/

/-- The walk gives the reference's bytes for every node of every valid descriptor and
every slot whose value the reference encodes. -/
def EncodeComposes : Prop :=
  ∀ (m : Memory) (d i : Nat) (s : SlotRef) (bytes : ByteArray), DescriptorValid m d →
    encodeValue (descriptorAt m d) m i s = .ok bytes → encodeWalk (descriptorAt m d) m i s = bytes

/-! ## Contract results through the walk -/

/-- `ssz_encode_value`: status 0, `cursor.out` moved by the walk's length, and the
walk's bytes at the old `cursor.out` when `ctx.write` is 1. -/
theorem result_iff_walk_encodeValue (hc : EncodeComposes) (m : Memory) (a : Contract.EncodeValue.Args)
    (he : Contract.EncodeValue.entry m a) (status : Nat) (m' : Memory) :
    Contract.EncodeValue.spec.result m a status m' ↔
      let bytes := encodeWalk (Contract.EncodeValue.D m a) m (Contract.EncodeValue.nodeIndex m a)
        (Contract.EncodeValue.slotRef m a)
      status = Status.OK ∧ HoldsU64 m' a.cursor (Contract.EncodeValue.out m a + bytes.size) ∧
        (Contract.EncodeValue.writes m a = true → HoldsBytes m' (Contract.EncodeValue.out m a) bytes) := by
  obtain ⟨⟨hdv, _⟩, _, _, _, _, _, _, _, _, _, ⟨bytes, hb, _⟩, _⟩ := he
  have hw := hc m a.desc _ _ bytes hdv hb
  show Contract.EncodeValue.result m a status m' ↔ _
  unfold Contract.EncodeValue.result
  simp only [Contract.EncodeValue.D] at hw hb ⊢
  rw [hw]
  constructor
  · rintro ⟨b', hb', h⟩
    rw [hb] at hb'; cases hb'; exact h
  · intro h; exact ⟨bytes, hb, h⟩

/-- The value slot of the L2 entries reads the caller's value. -/
theorem slotValue_top (D : Descriptor) (m : Memory) (v : Nat) (hr : D.root < D.nodesCount) :
    Contract.L0.slotValue D m D.root (topSlot D v) = readTop D m D.root v := by
  have hn : D.node? D.root = some (nodeRec D D.root) := by
    simp [Descriptor.node?, hr, nodeRec]
  unfold Contract.L0.slotValue readTop
  rw [hn]
  by_cases hs : (nodeRec D D.root).sszSize = 0
  · have hf : (topSlot D v).form = formTop := by simp only [topSlot, if_pos hs]
    have hp : (topSlot D v).p = v := rfl
    have h1 : formTop ≠ formPlace := by decide
    rw [hf, hp]; dsimp only
    simp only [h1, hs, ne_eq, not_true_eq_false, if_false, true_and, or_true, if_true]
  · have hf : (topSlot D v).form = formPlace := by simp only [topSlot, if_neg hs]
    have hp : (topSlot D v).p = v := rfl
    rw [hf, hp]; dsimp only
    simp only [hs, ne_eq, not_false_eq_true, if_true]

theorem scratchNeed_eq (m : Memory) (type : Nat) (hr : (descriptorAt m type).root < (descriptorAt m type).nodesCount) :
    Contract.L2.scratchNeed m type = (nodeRec (descriptorAt m type) (descriptorAt m type).root).scratch := by
  simp [Contract.L2.scratchNeed, rootNode, Descriptor.node?, hr, nodeRec]

/-- At the root, the walk's bytes are EthLib's encoding of the caller's value. -/
theorem walk_top (hc : EncodeComposes) (m : Memory) (type value : Nat) (hdv : DescriptorValid m type)
    (desc : Desc) (v : Value) (bytes : ByteArray)
    (ht : Contract.L2.typedValue m type value = some (desc, v))
    (hs : EthLib.Serialization.Ssz.serialize desc v = .ok bytes) :
    encodeWalk (descriptorAt m type) m (descriptorAt m type).root (topSlot (descriptorAt m type) value) = bytes := by
  unfold Contract.L2.typedValue at ht
  cases hd : (descriptorAt m type).rootDesc with
  | none => simp [hd] at ht
  | some d =>
  cases hw : valueOf m type value with
  | none => simp [hd, hw] at ht
  | some w =>
  simp only [hd, hw, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl⟩ := ht
  have hr : (descriptorAt m type).root < (descriptorAt m type).nodesCount := hdv.2.2.2.2.2.2.2.1
  have hsv : Contract.L0.slotValue (descriptorAt m type) m (descriptorAt m type).root
      (topSlot (descriptorAt m type) value) = some w := by
    rw [slotValue_top _ _ _ hr]; exact hw
  have he := Ssz.Proofs.Reference.encode_composes _ m _ d w hd hsv
  have hok : Ssz.Reference.serialize d w = .ok bytes := by
    unfold Ssz.Reference.serialize; rw [hs]; rfl
  exact hc m type _ _ bytes hdv (he.trans hok)

/-- `ssz_serialize` through the walk. -/
theorem result_iff_walk_serialize (hc : EncodeComposes) (m : Memory) (a : Contract.Serialize.Args)
    (he : Contract.Serialize.entry m a) (status : Nat) (m' : Memory) :
    Contract.Serialize.spec.result m a status m' ↔
      match serializeWalk (descriptorAt m a.type) m a.value (scratchSize m a.scratch)
          (Contract.Serialize.outSize m a) with
      | .ok bytes => status = Status.OK ∧ u64At m' a.serialized = Contract.Serialize.outSize m a ∧
          HoldsU64 m' (a.serialized + 8) 24 ∧ HoldsU64 m' (a.serialized + 16) bytes.size ∧
          HoldsBytes m' (a.serialized + 24) bytes
      | .error c => status = c := by
  obtain ⟨⟨hdv, _⟩, ⟨desc, v, bytes, ht, hs, _⟩, _⟩ := he
  have hr : (descriptorAt m a.type).root < (descriptorAt m a.type).nodesCount := hdv.2.2.2.2.2.2.2.1
  have hw := walk_top hc m a.type a.value hdv desc v bytes ht hs
  have href : Contract.Serialize.reference m a = .ok bytes := by
    unfold Contract.Serialize.reference; rw [ht]
    show withCodes (EthLib.Serialization.Ssz.serialize desc v) = _
    rw [hs]; rfl
  show Contract.Serialize.result m a status m' ↔ _
  unfold Contract.Serialize.result serializeWalk
  rw [scratchNeed_eq m a.type hr, hw]
  by_cases h1 : scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch
  · simp only [h1, if_true]
  · simp only [h1, if_false]
    by_cases h2 : Contract.Serialize.outSize m a < 24 + bytes.size
    · simp only [h2, if_true]
      constructor
      · rintro ⟨b', hb', h⟩; rw [href] at hb'; cases hb'; simpa [h2] using h
      · intro h; exact ⟨bytes, href, by simpa [h2] using h⟩
    · simp only [h2, if_false]
      constructor
      · rintro ⟨b', hb', h⟩; rw [href] at hb'; cases hb'; simpa [h2] using h
      · intro h; exact ⟨bytes, href, by simpa [h2] using h⟩

/-- `ssz_serialize_size` through the walk. -/
theorem result_iff_walk_serializeSize (hc : EncodeComposes) (m : Memory) (a : Contract.SerializeSize.Args)
    (he : Contract.SerializeSize.entry m a) (status : Nat) (m' : Memory) :
    Contract.SerializeSize.spec.result m a status m' ↔
      match serializeSizeWalk (descriptorAt m a.type) m a.value (scratchSize m a.scratch) with
      | .ok n => status = Status.OK ∧ HoldsU64 m' a.size n
      | .error c => status = c := by
  obtain ⟨⟨hdv, _⟩, ⟨desc, v, bytes, ht, hs, _⟩, _⟩ := he
  have hr : (descriptorAt m a.type).root < (descriptorAt m a.type).nodesCount := hdv.2.2.2.2.2.2.2.1
  have hw := walk_top hc m a.type a.value hdv desc v bytes ht hs
  have href : Contract.SerializeSize.reference m a = .ok (24 + bytes.size) := by
    unfold Contract.SerializeSize.reference; rw [ht]
    show Except.map _ (withCodes (EthLib.Serialization.Ssz.serialize desc v)) = _
    rw [hs]; rfl
  show Contract.SerializeSize.result m a status m' ↔ _
  unfold Contract.SerializeSize.result serializeSizeWalk
  rw [scratchNeed_eq m a.type hr, hw]
  by_cases h1 : scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch
  · simp only [h1, if_true]
  · simp only [h1, if_false]
    constructor
    · rintro ⟨n, hn, h⟩; rw [href] at hn; cases hn; exact h
    · intro h; exact ⟨_, href, h⟩

end Ssz.Proofs.Reference.EncodeWalk
