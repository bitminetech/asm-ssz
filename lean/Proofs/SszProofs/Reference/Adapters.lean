import SszReference.Reference.Codec
import SszReference.Reference.GetGeneralizedIndex
import SszReference.Reference.VerifyMerkleProof
import SszReference.Reference.Decode
import SszReference.Reference.HashPair

/-!
The L2 adapters preserve EthLib's behaviour (ARCHITECTURE.md section 3), and
their status codes name EthLib's refusals (section 6).

Each theorem relates an adapter result to the unchanged EthLib definition:
the same value on success, and on a refusal the code of the same EthLib
refusal, whose v0.1.0 fault name `Err.reason` gives.
-/
namespace Ssz.Proofs.Reference

open EthLib.Serialization.Ssz Ssz.Reference

/-! ## Status meanings -/

/-- Every adapter refusal below 2^64 names EthLib's fault: `reasonOfStatus` of the
code is the `Err.reason` of the refusal. -/
theorem status_names_fault (e : Err) (h : codeOf e < 2 ^ 64) :
    Status.reasonOfStatus (codeOf e) = some e.reason :=
  codeOf_reason e h

/-! ## ssz_verify_merkle_proof -/

theorem verifyMerkleProof_ok (leaf : ByteArray) (branch : List ByteArray) (g : Nat) (root : ByteArray)
    (valid : Nat) :
    Ssz.Reference.verifyMerkleProof leaf branch g root = .ok valid ↔
      ∃ b, EthLib.Serialization.Ssz.verifyMerkleProof leaf branch g root = .ok b ∧
        valid = if b then 1 else 0 := by
  unfold Ssz.Reference.verifyMerkleProof
  cases h : EthLib.Serialization.Ssz.verifyMerkleProof leaf branch g root with
  | ok b => simp [withCodes, Except.map, eq_comm]
  | error e => simp [withCodes, Except.map]

theorem verifyMerkleProof_error (leaf : ByteArray) (branch : List ByteArray) (g : Nat) (root : ByteArray)
    (c : Nat) :
    Ssz.Reference.verifyMerkleProof leaf branch g root = .error c ↔
      ∃ e, EthLib.Serialization.Ssz.verifyMerkleProof leaf branch g root = .error e ∧ codeOf e = c := by
  unfold Ssz.Reference.verifyMerkleProof
  cases h : EthLib.Serialization.Ssz.verifyMerkleProof leaf branch g root with
  | ok b => simp [withCodes, Except.map]
  | error e => simp [withCodes, Except.map]

/-! ## ssz_get_generalized_index -/

theorem getGeneralizedIndex_ok (desc : Desc) (steps : List Nat) (index : Nat) :
    Ssz.Reference.getGeneralizedIndex desc steps = .ok index ↔
      EthLib.Serialization.Ssz.getGeneralizedIndex desc (steps.map toStep) = .ok index ∧
        index < 2 ^ 64 := by
  unfold Ssz.Reference.getGeneralizedIndex
  cases h : EthLib.Serialization.Ssz.getGeneralizedIndex desc (steps.map toStep) with
  | ok n =>
    simp only [withCodes]
    by_cases hn : n < 2 ^ 64
    · simp only [hn, if_true, Except.ok.injEq]
      constructor
      · intro h'; subst h'; exact ⟨rfl, hn⟩
      · rintro ⟨h1, _⟩; exact h1
    · simp only [hn, if_false]
      constructor
      · intro h'; cases h'
      · rintro ⟨h1, h2⟩; cases h1; exact absurd h2 hn
  | error e => simp [withCodes]

/-- The only status the adapter adds: an index of 64 bits or more, after every step is valid. -/
theorem getGeneralizedIndex_tooLarge (desc : Desc) (steps : List Nat) :
    Ssz.Reference.getGeneralizedIndex desc steps = .error Status.GINDEX_TOO_LARGE ↔
      ∃ n, EthLib.Serialization.Ssz.getGeneralizedIndex desc (steps.map toStep) = .ok n ∧ 2 ^ 64 ≤ n := by
  unfold Ssz.Reference.getGeneralizedIndex
  cases h : EthLib.Serialization.Ssz.getGeneralizedIndex desc (steps.map toStep) with
  | ok n =>
    simp only [withCodes]
    by_cases hn : n < 2 ^ 64
    · simp only [hn, if_true, reduceCtorEq, false_iff, not_exists, not_and, Except.ok.injEq]
      intro x hx; subst hx; omega
    · simp only [hn, if_false]
      first
        | exact ⟨n, rfl, by omega⟩
        | exact ⟨fun _ => ⟨n, rfl, by omega⟩, fun _ => rfl⟩
        | exact ⟨fun _ => ⟨n, rfl, by omega⟩, fun _ => trivial⟩
  | error e =>
    simp only [withCodes, Except.error.injEq, reduceCtorEq, false_and, exists_false, iff_false]
    unfold codeOf
    cases hs : Status.statusOfErr e with
    | none => simp [noCode, Status.GINDEX_TOO_LARGE]
    | some c =>
      simp only [Option.getD_some]
      intro hc
      subst hc
      cases e <;> simp_all [Status.statusOfErr, Status.GINDEX_TOO_LARGE, Status.SCOPE,
        Status.SCOPE_TOO_SMALL, Status.SCOPE_UNDIVIDED, Status.TRUNCATED, Status.FIRST_OFFSET,
        Status.OFFSET_UNORDERED, Status.OFFSET_PAST_SCOPE, Status.OFFSET_UNALIGNED,
        Status.OFFSET_BELOW_TABLE, Status.EMPTY_ENCODING, Status.NO_DELIMITER, Status.TRAILING_ZEROS,
        Status.PADDING_BITS, Status.NOT_A_BIT, Status.LIMIT, Status.NO_PARTS, Status.NO_MIXIN,
        Status.NO_PARTS_MIXIN, Status.NO_SUCH_FIELD, Status.NO_SUCH_POSITION, Status.NOT_A_GINDEX,
        Status.PATH_INTO_MIXIN, Status.PATH_INTO_PACKED, Status.PATH_INTO_GAP, Status.COUNT,
        Status.ROOT_HAS_NO_BRANCH, Status.BRANCH_LENGTH]

/-! ## ssz_serialize, ssz_serialize_size, ssz_hash_tree_root -/

theorem serialize_ok (desc : Desc) (v : Value) (bytes : ByteArray) :
    Ssz.Reference.serialize desc v = .ok bytes ↔ EthLib.Serialization.Ssz.serialize desc v = .ok bytes :=
  withCodes_ok _ _

theorem serialize_error (desc : Desc) (v : Value) (c : Nat) :
    Ssz.Reference.serialize desc v = .error c ↔
      ∃ e, EthLib.Serialization.Ssz.serialize desc v = .error e ∧ codeOf e = c :=
  withCodes_error _ _

theorem serializeSize_ok (desc : Desc) (v : Value) (n : Nat) :
    serializeSize desc v = .ok n ↔
      ∃ bytes, EthLib.Serialization.Ssz.serialize desc v = .ok bytes ∧ n = 24 + bytes.size := by
  unfold serializeSize Ssz.Reference.serialize
  cases h : EthLib.Serialization.Ssz.serialize desc v with
  | ok b => simp [withCodes, Except.map, eq_comm]
  | error e => simp [withCodes, Except.map]

theorem hashTreeRoot_ok (desc : Desc) (v : Value) (root : ByteArray) :
    Ssz.Reference.hashTreeRoot desc v = .ok root ↔ EthLib.Serialization.Ssz.hashTreeRoot desc v = .ok root :=
  withCodes_ok _ _

theorem hashTreeRoot_error (desc : Desc) (v : Value) (c : Nat) :
    Ssz.Reference.hashTreeRoot desc v = .error c ↔
      ∃ e, EthLib.Serialization.Ssz.hashTreeRoot desc v = .error e ∧ codeOf e = c :=
  withCodes_error _ _

/-! ## ssz_build_proof -/

/-- With enough `scratch` and `branch` room the adapter is EthLib's `buildProof`, with
refusals as codes. -/
theorem buildProof_preserves (desc : Desc) (v : Value) (index branchSize : Nat)
    (room : 24 + 32 * Nat.log2 index ≤ branchSize) :
    Ssz.Reference.buildProof desc v index true branchSize =
      withCodes (EthLib.Serialization.Ssz.buildProof desc v index) := by
  apply buildProof_eq
  intro nodes h
  rw [Ssz.Reference.buildProof_length desc v index nodes h]
  exact room

/-! ## ssz_deserialize (adapter only; see the report on refusal codes) -/

theorem deserialize_accepts (D : Ssz.Layout.Descriptor) (enc : ByteArray) (v : Value) (size : Nat)
    (h : Ssz.Reference.deserialize D enc = .ok (v, size)) :
    ∃ d, D.rootDesc = some d ∧ EthLib.Serialization.Ssz.deserialize d enc = .ok v :=
  deserialize_ok D enc v size h

/-! ## ssz_hash_pair -/

theorem hashPair_is_node_hash (left right : ByteArray) :
    Ssz.Reference.hashPair left right = combine left right :=
  hashPair_eq_combine left right

end Ssz.Proofs.Reference
