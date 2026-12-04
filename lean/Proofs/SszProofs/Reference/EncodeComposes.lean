import SszProofs.Reference.EncodeComposesVar
import SszProofs.Reference.EncodeWalkLink

/-!
`EncodeComposes` (stated in `EncodeWalkLink`) proved: for every valid descriptor,
every node and every slot whose value the reference encodes, the encode walk gives
the reference's bytes. The walk does not depend on `ctx.write`, so this holds in
write mode and in measure mode alike.

The contract results of `ssz_encode_value`, `ssz_serialize` and `ssz_serialize_size`
through the walk then hold with no hypothesis.
-/
namespace Ssz.Proofs.Reference.EncodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleSeq

theorem valueFuel_pos (D : Descriptor) : 1 ≤ valueFuel D := by unfold valueFuel; omega

/-- The walk gives the bytes of `Reference.encodeValue`, which are EthLib's `serialize`. -/
theorem encodeComposes : EncodeWalk.EncodeComposes := by
  intro m d i s bytes hdv he
  have hN : AllValid (descriptorAt m d) := hdv.2.2.2.2.2.2.2.2.1
  have hne : (descriptorAt m d).NoEmptyVector := hdv.2.2.2.2.2.2.2.2.2.2.2.1
  generalize descriptorAt m d = D at hN hne he ⊢
  obtain ⟨hF, hP, hV, _, _⟩ := all_ok D m hN hne (valueFuel D)
  unfold encodeValue at he
  cases hdd : D.descOf i with
  | none => rw [hdd] at he; cases he
  | some dd =>
  cases hsv : Contract.L0.slotValue D m i s with
  | none => rw [hdd, hsv] at he; cases he
  | some v =>
  rw [hdd, hsv] at he
  have hser : EthLib.Serialization.Ssz.serialize dd v = .ok bytes := (withCodes_ok _ _).mp he
  have hdd' : D.desc D.fuel i = some dd := hdd
  obtain ⟨p, b, form⟩ := s
  unfold encodeWalk
  rw [← empty_append bytes]
  unfold Contract.L0.slotValue at hsv
  cases hn : D.node? i with
  | none => rw [hn] at hsv; cases hsv
  | some n =>
  rw [hn] at hsv
  simp only at hsv
  have hrec := EncodeComposes.nodeRec_of hn
  split at hsv
  · rename_i hform
    subst hform
    split at hsv
    · exact ((hF i p v _ dd hsv hdd').2 bytes hser).2 _ (Nat.le_refl _) b _
    · rename_i hs
      simp only [ne_eq, Decidable.not_not] at hs
      obtain ⟨_, hb⟩ := hP i _ _ _ v _ dd hsv hdd'
      obtain ⟨f, hf⟩ : ∃ f, valueFuel D = f + 1 := ⟨valueFuel D - 1, by have := valueFuel_pos D; omega⟩
      rw [hf, walk_place_part D m f i p b _ (by rw [hrec]; exact hs)]
      exact hb bytes hser f (by omega) p b _ rfl rfl
  · rename_i hform
    split at hsv
    · split at hsv
      · exact (hV i p _ v _ dd hsv hdd').2 bytes hser _ (Nat.le_refl _) b form _ hform
      · cases hsv
    · cases hsv

/-! ## Contract results through the walk, with no hypothesis -/

/-- `ssz_encode_value`: status 0, `cursor.out` moved by the walk's length, and the
walk's bytes at the old `cursor.out` when `ctx.write` is 1. -/
theorem encodeValue_iff_walk (m : Memory) (a : Contract.EncodeValue.Args)
    (he : Contract.EncodeValue.entry m a) (status : Nat) (m' : Memory) :
    Contract.EncodeValue.spec.result m a status m' ↔
      let bytes := encodeWalk (Contract.EncodeValue.D m a) m (Contract.EncodeValue.nodeIndex m a)
        (Contract.EncodeValue.slotRef m a)
      status = Status.OK ∧ HoldsU64 m' a.cursor (Contract.EncodeValue.out m a + bytes.size) ∧
        (Contract.EncodeValue.writes m a = true → HoldsBytes m' (Contract.EncodeValue.out m a) bytes) :=
  EncodeWalk.result_iff_walk_encodeValue encodeComposes m a he status m'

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

/-- At the root, the walk's bytes are EthLib's encoding of the caller's value. -/
theorem walk_top_serialize (m : Memory) (type value : Nat) (hdv : DescriptorValid m type)
    (desc : Desc) (v : Value) (bytes : ByteArray)
    (ht : Contract.L2.typedValue m type value = some (desc, v))
    (hs : EthLib.Serialization.Ssz.serialize desc v = .ok bytes) :
    encodeWalk (descriptorAt m type) m (descriptorAt m type).root (topSlot (descriptorAt m type) value) = bytes :=
  EncodeWalk.walk_top encodeComposes m type value hdv desc v bytes ht hs

end Ssz.Proofs.Reference.EncodeComposes
