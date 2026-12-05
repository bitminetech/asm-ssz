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
- `EncodeComposes`: for every valid descriptor and every slot that holds a value, the
  walk with its refusals (`encodeWalkC`) is `Reference.encodeValue`, an accepted value
  has the bytes of the walk (`encodeWalk`), and the one refusal is `RANGE`;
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

theorem encWalkC_succ (D : Descriptor) (m : Memory) (fuel i : Nat) (s : SlotRef) (out : ByteArray) :
    encWalkC D m (fuel + 1) i s out = encStepC D m (encWalkC D m fuel) i s out := rfl

/-! ## The composition statement -/

/-- For every node of every valid descriptor and every slot that holds a value of it, the
walk with its refusals is the reference, an accepted value has the walk's bytes, and a
refusal is `RANGE`. -/
def EncodeComposes : Prop :=
  ∀ (m : Memory) (d i : Nat) (s : SlotRef), DescriptorValid m d → i < (descriptorAt m d).nodesCount →
    (Contract.L0.slotValue (descriptorAt m d) m i s).isSome →
    encodeWalkC (descriptorAt m d) m i s = encodeValue (descriptorAt m d) m i s ∧
    (∀ bytes, encodeValue (descriptorAt m d) m i s = .ok bytes → encodeWalk (descriptorAt m d) m i s = bytes) ∧
    (∀ c, encodeValue (descriptorAt m d) m i s = .error c → c = Status.RANGE)

/-! ## Contract results through the walk -/

/-- `ssz_encode_value`: on acceptance status 0, `cursor.out` moved by the walk's length,
and the walk's bytes at the old `cursor.out` when `ctx.write` is 1; else the walk's refusal. -/
theorem result_iff_walk_encodeValue (hc : EncodeComposes) (m : Memory) (a : Contract.EncodeValue.Args)
    (he : Contract.EncodeValue.entry m a) (status : Nat) (m' : Memory) :
    Contract.EncodeValue.spec.result m a status m' ↔
      match encodeWalkC (Contract.EncodeValue.D m a) m (Contract.EncodeValue.nodeIndex m a)
          (Contract.EncodeValue.slotRef m a) with
      | .ok bytes => status = Status.OK ∧ HoldsU64 m' a.cursor (Contract.EncodeValue.out m a + bytes.size) ∧
          (Contract.EncodeValue.writes m a = true → HoldsBytes m' (Contract.EncodeValue.out m a) bytes)
      | .error c => status = c := by
  obtain ⟨⟨hdv, _⟩, _, _, _, hsv, _⟩ := he
  have hw := (hc m a.desc _ _ hdv hsv.1 hsv.2.1).1
  show Contract.EncodeValue.result m a status m' ↔ _
  unfold Contract.EncodeValue.result
  simp only [Contract.EncodeValue.D] at hw ⊢
  rw [hw]
  cases encodeValue (descriptorAt m a.desc) m (Contract.EncodeValue.nodeIndex m a)
    (Contract.EncodeValue.slotRef m a) <;> exact Iff.rfl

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

/-- At the root, the walk with its refusals is the v0.1.0 encoding of the caller's value,
or its refusal. -/
theorem walk_top (hc : EncodeComposes) (m : Memory) (type value : Nat) (hdv : DescriptorValid m type)
    (desc : Desc) (v : Value) (ht : Contract.L2.typedValue m type value = some (desc, v)) :
    encodeWalkC (descriptorAt m type) m (descriptorAt m type).root (topSlot (descriptorAt m type) value) =
      Ssz.Reference.serialize desc v := by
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
  rw [(hc m type _ _ hdv hr (by rw [hsv]; rfl)).1, he]

/-- The caller's typed value, from the entry's `TypedValue`. -/
theorem typedValue_some (m : Memory) (type value : Nat) (h : Contract.L2.TypedValue m type value) :
    ∃ desc v, Contract.L2.typedValue m type value = some (desc, v) := by
  obtain ⟨hdv, v, hv⟩ := h
  obtain ⟨desc, hd, _⟩ : ∃ desc, (descriptorAt m type).rootDesc = some desc ∧ desc.wellFormed = .ok () :=
    hdv.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨desc, v, ?_⟩
  unfold Contract.L2.typedValue valueOf
  rw [hd, hv.2.2]; rfl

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
  obtain ⟨htv, _⟩ := he
  have hdv := htv.1
  obtain ⟨desc, v, ht⟩ := typedValue_some m a.type a.value htv
  have hr : (descriptorAt m a.type).root < (descriptorAt m a.type).nodesCount := hdv.2.2.2.2.2.2.2.1
  have hw := walk_top hc m a.type a.value hdv desc v ht
  have href : Contract.Serialize.reference m a = Ssz.Reference.serialize desc v := by
    unfold Contract.Serialize.reference; rw [ht]
  show Contract.Serialize.result m a status m' ↔ _
  unfold Contract.Serialize.result serializeWalk
  rw [scratchNeed_eq m a.type hr, hw, href]
  by_cases h1 : scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch
  · simp only [h1, if_true]
  · simp only [h1, if_false]
    cases Ssz.Reference.serialize desc v with
    | error c => exact Iff.rfl
    | ok bytes =>
      dsimp only
      by_cases h2 : Contract.Serialize.outSize m a < 24 + bytes.size
      · simp only [h2, if_true]
      · simp only [h2, if_false]

/-- `ssz_serialize_size` through the walk. -/
theorem result_iff_walk_serializeSize (hc : EncodeComposes) (m : Memory) (a : Contract.SerializeSize.Args)
    (he : Contract.SerializeSize.entry m a) (status : Nat) (m' : Memory) :
    Contract.SerializeSize.spec.result m a status m' ↔
      match serializeSizeWalk (descriptorAt m a.type) m a.value (scratchSize m a.scratch) with
      | .ok n => status = Status.OK ∧ HoldsU64 m' a.size n
      | .error c => status = c := by
  obtain ⟨htv, _⟩ := he
  have hdv := htv.1
  obtain ⟨desc, v, ht⟩ := typedValue_some m a.type a.value htv
  have hr : (descriptorAt m a.type).root < (descriptorAt m a.type).nodesCount := hdv.2.2.2.2.2.2.2.1
  have hw := walk_top hc m a.type a.value hdv desc v ht
  have href : Contract.SerializeSize.reference m a = Ssz.Reference.serializeSize desc v := by
    unfold Contract.SerializeSize.reference; rw [ht]
  show Contract.SerializeSize.result m a status m' ↔ _
  unfold Contract.SerializeSize.result serializeSizeWalk
  rw [scratchNeed_eq m a.type hr, hw, href]
  unfold Ssz.Reference.serializeSize
  by_cases h1 : scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch
  · simp only [h1, if_true]
  · simp only [h1, if_false]
    cases Ssz.Reference.serialize desc v <;> exact Iff.rfl

end Ssz.Proofs.Reference.EncodeWalk
