import SszProofs.Reference.EncodeComposesVar
import SszProofs.Reference.EncodeWalkLink

/-!
`EncodeComposes` (stated in `EncodeWalkLink`) proved: for every valid descriptor, every
node and every slot that holds a value of it, the encode walk with its refusals is the
reference `Reference.encodeValue` (the v0.1.0 encoder: the bytes, or `RANGE`), and an
accepted value has the bytes of the walk. The walk does not depend on `ctx.write`, so
this holds in write mode and in measure mode alike.

- `encode_all`: the bytes of the walk, the verdict, and the bound of the length by the
  memory of the value, for each slot form.
- `desc_exists`: every node of a valid descriptor has an EthLib type.
- The contract results of `ssz_encode_value`, `ssz_serialize` and `ssz_serialize_size`
  through the walk then hold with no hypothesis.
-/
namespace Ssz.Proofs.Reference.EncodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleNodes

theorem valueFuel_pos (D : Descriptor) : 1 ≤ valueFuel D := by unfold valueFuel; omega

theorem mapM_some {α β : Type} (f : α → Option β) : ∀ (l : List α), (∀ x ∈ l, ∃ y, f x = some y) →
    ∃ ys, l.mapM f = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hys⟩ := mapM_some f l (fun z hz => h z (by simp [hz]))
    exact ⟨y :: ys, by rw [List.mapM_cons, hy, hys]; rfl⟩

/-- Every node of a valid descriptor has an EthLib type, with fuel for the nodes after it. -/
theorem desc_exists (D : Descriptor) (hN : AllValid D) : ∀ g i, i < D.nodesCount → D.nodesCount - i ≤ g →
    ∃ d, D.desc g i = some d := by
  intro g
  induction g with
  | zero => intro i hi hg; omega
  | succ g ih =>
    intro i hi hg
    have hlow : ∀ j, i < j → D.nodesCount - j ≤ g := fun j hj => by omega
    have hn : D.node? i = some (nodeRec D i) := by unfold Descriptor.node?; rw [if_pos hi]; rfl
    generalize nodeRec D i = n at hn
    obtain ⟨n', x, hn', hx, _, _, _, _, _, _, hseq, hcont, _, _, _⟩ := hN i hi
    rw [hn] at hn'; cases hn'
    rw [desc_succ D g i n hn]
    by_cases k1 : n.kind = kindUint
    · exact ⟨.uint n.length, by rw [if_pos k1]⟩
    rw [if_neg k1]
    by_cases k2 : n.kind = kindBoolean
    · exact ⟨.bool, by rw [if_pos k2]⟩
    rw [if_neg k2]
    by_cases k3 : n.kind = kindByteVector
    · exact ⟨.byteVector n.length, by rw [if_pos k3]⟩
    rw [if_neg k3]
    by_cases k4 : n.kind = kindByteList
    · exact ⟨.byteList n.length, by rw [if_pos k4]⟩
    rw [if_neg k4]
    by_cases k5 : n.kind = kindBitVector
    · exact ⟨.bitVector n.length, by rw [if_pos k5]⟩
    rw [if_neg k5]
    by_cases k6 : n.kind = kindBitList
    · exact ⟨if n.chunks = chunksSpine then .progressiveBitList none else .bitList n.length, by rw [if_pos k6]⟩
    rw [if_neg k6]
    by_cases k7 : n.kind = kindVector
    · obtain ⟨hlt, hlt2⟩ := hseq (Or.inl k7)
      obtain ⟨e, he⟩ := ih n.element hlt2 (hlow _ hlt)
      exact ⟨.vector e n.length, by rw [if_pos k7, he, Option.map_some]⟩
    rw [if_neg k7]
    by_cases k8 : n.kind = kindList
    · obtain ⟨hlt, hlt2⟩ := hseq (Or.inr k8)
      obtain ⟨e, he⟩ := ih n.element hlt2 (hlow _ hlt)
      exact ⟨if n.chunks = chunksSpine then .progressiveList e none else .list e n.length, by rw [if_pos k8, he, Option.map_some]⟩
    rw [if_neg k8]
    by_cases k9 : n.kind = kindContainer
    · obtain ⟨_, fs, hfs, hlt, _⟩ := hcont k9
      have hall : ∀ f ∈ fs, ∃ y, D.desc g f.node = some y := by
        intro f hf
        have h1 : i < f.node := (hlt f hf).1
        have h2 : f.node < D.nodesCount := (hlt f hf).2
        exact ih f.node h2 (hlow _ h1)
      obtain ⟨ds, hds⟩ := mapM_some (fun f => D.desc g f.node) fs hall
      exact ⟨if n.chunks = chunksSpine then
        .progressiveContainer (activeBits (fs.map TypeField.position)) (fieldNames n.length) ds
        else .container (fieldNames n.length) ds, by rw [if_pos k9, hfs, Option.bind_some, hds, Option.map_some]⟩
    · exfalso
      have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
      rw [info_succ D _ i n hn] at hx'
      simp [k1, k2, k3, k4, k5, k6, k7, k8, k9] at hx'

theorem descOf_exists (D : Descriptor) (hN : AllValid D) (i : Nat) (hi : i < D.nodesCount) :
    ∃ d, D.descOf i = some d :=
  desc_exists D hN D.fuel i hi (by unfold Descriptor.fuel; omega)

/-- The walk, the verdict and the length of a slot that holds a value: `bytes` are the
walk's bytes, the reference and the walk with its refusals give `verdict ok bytes`, `bytes` is the layout of the
value with no offset check, and the length is the node's `ssz_size` (a fixed-size value in place) or at most the value's
size header less 7 (a value with a size header). -/
theorem encode_all (D : Descriptor) (m : Memory) (hN : AllValid D) (hne : D.NoEmptyVector) (i : Nat)
    (hi : i < D.nodesCount) (s : SlotRef) (hv : (Contract.L0.slotValue D m i s).isSome) :
    ∃ bytes ok, encodeValue D m i s = verdict ok bytes ∧
      (∃ dd v, D.descOf i = some dd ∧ Contract.L0.slotValue D m i s = some v ∧ raw dd v = some bytes) ∧
      encodeWalk D m i s = bytes ∧
      encodeWalkC D m i s = verdict ok bytes ∧
      (s.form = formPlace → (nodeRec D i).sszSize ≠ 0 → ok = true ∧ bytes.size = (nodeRec D i).sszSize) ∧
      (s.form ≠ formPlace → bytes.size + 7 ≤ u64At m s.p) := by
  obtain ⟨hF, hP, hV, _, _⟩ := all_ok D m hN hne (valueFuel D)
  obtain ⟨dd, hdd⟩ := descOf_exists D hN i hi
  have hdd' : D.desc D.fuel i = some dd := hdd
  obtain ⟨v, hsv⟩ := Option.isSome_iff_exists.mp hv
  have hev : encodeValue D m i s = V010Encode.serialize dd v := by
    unfold encodeValue; rw [hdd, hsv]; rfl
  have hsv0 := hsv
  obtain ⟨p, b, form⟩ := s
  unfold encodeWalk encodeWalkC
  unfold Contract.L0.slotValue at hsv
  have hn : D.node? i = some (nodeRec D i) := by unfold Descriptor.node?; rw [if_pos hi]; rfl
  rw [hn] at hsv
  simp only at hsv
  split at hsv
  · rename_i hform
    subst hform
    split at hsv
    · rename_i hs
      obtain ⟨_, bytes, hser, hsz, hw⟩ := hF i p v _ dd hsv hdd'
      obtain ⟨h1, h2⟩ := hw _ (Nat.le_refl _) b .empty
      rw [empty_append] at h1 h2
      exact ⟨bytes, true, by rw [hev, hser.1], ⟨dd, v, hdd, hsv0, hser.2⟩, h1, h2, fun _ _ => ⟨rfl, hsz⟩,
        fun h => absurd rfl h⟩
    · rename_i hs
      simp only [ne_eq, Decidable.not_not] at hs
      obtain ⟨_, bytes, ok, hser, _, hw⟩ := hP i _ _ _ v _ dd hsv hdd'
      obtain ⟨f, hf⟩ : ∃ f, valueFuel D = f + 1 := ⟨valueFuel D - 1, by have := valueFuel_pos D; omega⟩
      obtain ⟨h1, h2⟩ := hw f (by omega) p b .empty rfl rfl
      rw [empty_append] at h1 h2
      rw [hf, walk_place_part D m f i p b _ hs, walkC_place_part D m f i p b _ hs]
      exact ⟨bytes, ok, by rw [hev, hser.1], ⟨dd, v, hdd, hsv0, hser.2⟩, h1, h2, fun _ h => absurd hs h,
        fun h => absurd rfl h⟩
  · rename_i hform
    split at hsv
    · split at hsv
      · obtain ⟨_, bytes, ok, hser, hsz, hw⟩ := hV i p _ v _ dd hsv hdd'
        obtain ⟨h1, h2⟩ := hw _ (Nat.le_refl _) b form .empty hform
        rw [empty_append] at h1 h2
        exact ⟨bytes, ok, by rw [hev, hser.1], ⟨dd, v, hdd, hsv0, hser.2⟩, h1, h2, fun h => absurd h hform,
          fun _ => hsz⟩
      · cases hsv
    · cases hsv

theorem verdict_error {ok : Bool} {b : ByteArray} {c : Nat} (h : verdict ok b = .error c) : c = Status.RANGE := by
  cases ok
  · simp only [verdict, Bool.false_eq_true, if_false, Except.error.injEq] at h; exact h.symm
  · cases h

/-- The walk with its refusals is the reference; an accepted value has the walk's bytes;
a refusal is `RANGE`. -/
theorem encodeComposes : EncodeWalk.EncodeComposes := by
  intro m d i s hdv hi hv
  have hN : AllValid (descriptorAt m d) := hdv.2.2.2.2.2.2.2.2.1
  have hne : (descriptorAt m d).NoEmptyVector := hdv.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨bytes, ok, h1, _, h2, h3, _⟩ := encode_all _ m hN hne i hi s hv
  refine ⟨by rw [h1, h3], fun b hb => ?_, fun c hc => ?_⟩
  · rw [h1] at hb; rw [h2]; exact (verdict_ok_inj hb).2
  · rw [h1] at hc; exact verdict_error hc

/-! ## Contract results through the walk, with no hypothesis -/

/-- `ssz_encode_value`: on acceptance status 0, `cursor.out` moved by the walk's length,
and the walk's bytes at the old `cursor.out` when `ctx.write` is 1; else the refusal. -/
theorem encodeValue_iff_walk (m : Memory) (a : Contract.EncodeValue.Args)
    (he : Contract.EncodeValue.entry m a) (status : Nat) (m' : Memory) :
    Contract.EncodeValue.spec.result m a status m' ↔
      match encodeWalkC (Contract.EncodeValue.D m a) m (Contract.EncodeValue.nodeIndex m a)
          (Contract.EncodeValue.slotRef m a) with
      | .ok bytes => status = Status.OK ∧ HoldsU64 m' a.cursor (Contract.EncodeValue.out m a + bytes.size) ∧
          (Contract.EncodeValue.writes m a = true → HoldsBytes m' (Contract.EncodeValue.out m a) bytes)
      | .error c => status = c := by
  rw [EncodeWalk.result_iff_walk_encodeValue encodeComposes m a he status m']
  generalize encodeWalkC (Contract.EncodeValue.D m a) m (Contract.EncodeValue.nodeIndex m a)
    (Contract.EncodeValue.slotRef m a) = w
  cases w <;> exact Iff.rfl

/-- `ssz_serialize` through the walk. -/
theorem serialize_iff_walk (m : Memory) (a : Contract.Serialize.Args)
    (he : Contract.Serialize.entry m a) (status : Nat) (m' : Memory) :
    Contract.Serialize.spec.result m a status m' ↔
      match serializeWalk (descriptorAt m a.type) m a.value (scratchSize m a.scratch)
          (Contract.Serialize.outSize m a) with
      | .ok bytes => status = Status.OK ∧ u64At m' a.serialized = Contract.Serialize.outSize m a ∧
          HoldsU64 m' (a.serialized + 8) 24 ∧ HoldsU64 m' (a.serialized + 16) bytes.size ∧
          HoldsBytes m' (a.serialized + 24) bytes
      | .error c => status = c := by
  rw [EncodeWalk.result_iff_walk_serialize encodeComposes m a he status m']
  generalize serializeWalk (descriptorAt m a.type) m a.value (scratchSize m a.scratch)
    (Contract.Serialize.outSize m a) = w
  cases w <;> exact Iff.rfl

/-- `ssz_serialize_size` through the walk. -/
theorem serializeSize_iff_walk (m : Memory) (a : Contract.SerializeSize.Args)
    (he : Contract.SerializeSize.entry m a) (status : Nat) (m' : Memory) :
    Contract.SerializeSize.spec.result m a status m' ↔
      match serializeSizeWalk (descriptorAt m a.type) m a.value (scratchSize m a.scratch) with
      | .ok n => status = Status.OK ∧ HoldsU64 m' a.size n
      | .error c => status = c := by
  rw [EncodeWalk.result_iff_walk_serializeSize encodeComposes m a he status m']
  generalize serializeSizeWalk (descriptorAt m a.type) m a.value (scratchSize m a.scratch) = w
  cases w <;> exact Iff.rfl

/-- At the root, the walk with its refusals is the v0.1.0 encoding of the caller's value. -/
theorem walk_top_serialize (m : Memory) (type value : Nat) (hdv : DescriptorValid m type)
    (desc : Desc) (v : Value) (ht : Contract.L2.typedValue m type value = some (desc, v)) :
    encodeWalkC (descriptorAt m type) m (descriptorAt m type).root (topSlot (descriptorAt m type) value) =
      Ssz.Reference.serialize desc v :=
  EncodeWalk.walk_top encodeComposes m type value hdv desc v ht

end Ssz.Proofs.Reference.EncodeComposes
