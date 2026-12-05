import SszReference.Reference.Adapter
import SszReference.Reference.V010Encode
import EthLib.Serialization.Ssz.Codec.Proof

/-!
References of the L2 functions `ssz_serialize`, `ssz_serialize_size`,
`ssz_hash_tree_root` and `ssz_build_proof`.

`serialize` is the local v0.1.0 encoder `V010Encode.serialize`;
`SszProofs.Reference.V010EncodeAgree` relates it to the unchanged EthLib
`serialize`. `hashTreeRoot` and `buildProof` are adapters onto the unchanged
EthLib definitions: each only turns EthLib refusals into asm-ssz status codes
(`withCodes`), and adds the capacity checks that the function requirements
place around the EthLib result, in the documented order.
-/
namespace Ssz.Reference

open EthLib.Serialization.Ssz

/-- `encode_bytes` of v0.1.0: the encoding of a value, or `RANGE` when an offset of the
encoding is 2^32 or more. -/
def serialize (desc : Desc) (value : Value) : Except Nat ByteArray :=
  V010Encode.serialize desc value

/-- serialization.md: `ssz_serialize_size` gives 24 plus the encoding length. -/
def serializeSize (desc : Desc) (value : Value) : Except Nat Nat :=
  (serialize desc value).map fun bytes => 24 + bytes.size

/-- The hash tree root of a value. -/
def hashTreeRoot (desc : Desc) (value : Value) : Except Nat ByteArray :=
  withCodes (EthLib.Serialization.Ssz.hashTreeRoot desc value)

/-- The branch of one generalized index, with the order of checks of proofs.md:
the index for 0 and 1, then `scratch` (`scratchOk`), then the path, then the
`branch` capacity of `branchSize` bytes. -/
def buildProof (desc : Desc) (value : Value) (index : Nat) (scratchOk : Bool) (branchSize : Nat) :
    Except Nat (List ByteArray) :=
  if index = 0 then .error Status.NOT_A_GINDEX
  else if index = 1 then .error Status.ROOT_HAS_NO_BRANCH
  else if !scratchOk then .error Status.BUFFER_TOO_SMALL
  else match withCodes (EthLib.Serialization.Ssz.buildProof desc value index) with
    | .error c => .error c
    | .ok nodes => if branchSize < 24 + 32 * nodes.length then .error Status.BUFFER_TOO_SMALL else .ok nodes

/-- The adapter keeps EthLib's index checks: index 0 and 1 give the codes of
EthLib's refusals `notAGindex` and `rootHasNoBranch`. -/
theorem buildProof_index_zero (desc : Desc) (value : Value) :
    withCodes (EthLib.Serialization.Ssz.buildProof desc value 0) = .error Status.NOT_A_GINDEX := by
  rfl

theorem buildProof_index_one (desc : Desc) (value : Value) :
    withCodes (EthLib.Serialization.Ssz.buildProof desc value 1) = .error Status.ROOT_HAS_NO_BRANCH := by
  rfl

/-- With enough scratch and branch room, the adapter is EthLib's `buildProof`. -/
theorem buildProof_eq (desc : Desc) (value : Value) (index : Nat) (branchSize : Nat)
    (room : ∀ nodes, EthLib.Serialization.Ssz.buildProof desc value index = .ok nodes →
      24 + 32 * nodes.length ≤ branchSize) :
    buildProof desc value index true branchSize = withCodes (EthLib.Serialization.Ssz.buildProof desc value index) := by
  unfold buildProof
  by_cases h0 : index = 0
  · subst h0; simp only [if_true]; rfl
  by_cases h1 : index = 1
  · subst h1; simp only [if_true]; rfl
  simp only [h0, h1, if_false, Bool.not_true, Bool.false_eq_true]
  cases h : EthLib.Serialization.Ssz.buildProof desc value index with
  | error e => simp [withCodes]
  | ok nodes =>
    have := room nodes h
    simp only [withCodes]
    rw [if_neg (by omega)]

theorem buildProof_error_ne (desc : Desc) (value : Value) (index : Nat) (branchSize : Nat) (c : Nat)
    (h : buildProof desc value index true branchSize = .error c)
    (room : ∀ nodes, EthLib.Serialization.Ssz.buildProof desc value index = .ok nodes →
      24 + 32 * nodes.length ≤ branchSize) :
    c ≠ Status.BUFFER_TOO_SMALL := by
  rw [buildProof_eq desc value index branchSize room] at h
  exact withCodes_error_ne_bufferTooSmall _ _ h

theorem mapM_ok_length {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → r.length = l.length
  | [], r, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    cases ha : f a with
    | error e => rw [ha] at h; simp at h
    | ok b =>
      rw [ha] at h
      simp only at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; simp at h
      | ok bs =>
        rw [hl] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [mapM_ok_length f l bs hl]

theorem getBranchIndices_length (k : Nat) (indices : List Nat)
    (h : getBranchIndices k = .ok indices) : indices.length = Nat.log2 k := by
  unfold getBranchIndices getPathIndices gindexLength gindexDepth at h
  by_cases h0 : k < 1
  · simp [h0, bind, Except.bind] at h
  · by_cases h1 : Nat.log2 k = 0
    · simp [h0, h1, bind, Except.bind] at h
    · simp only [h0, h1, if_false, bind, Except.bind, pure, Except.pure, beq_iff_eq,
        Except.ok.injEq] at h
      rw [← h]
      simp

/-- EthLib's branch of index k has floor(log2 k) nodes. -/
theorem buildProof_length (desc : Desc) (v : Value) (k : Nat) (nodes : List ByteArray)
    (h : EthLib.Serialization.Ssz.buildProof desc v k = .ok nodes) : nodes.length = Nat.log2 k := by
  unfold EthLib.Serialization.Ssz.buildProof at h
  simp only [bind, Except.bind] at h
  cases hi : getBranchIndices k with
  | error e => rw [hi] at h; simp at h
  | ok indices =>
    rw [hi] at h
    rw [mapM_ok_length _ _ _ h]
    exact getBranchIndices_length k indices hi

end Ssz.Reference
