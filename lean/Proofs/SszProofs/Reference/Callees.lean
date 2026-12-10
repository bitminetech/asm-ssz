import SszReference.Contract.ssz_serialize
import SszReference.Contract.ssz_serialize_size
import SszReference.Contract.ssz_deserialize
import SszReference.Contract.ssz_deserialize_size
import SszReference.Contract.ssz_hash_tree_root
import SszReference.Contract.ssz_get_generalized_index
import SszReference.Contract.ssz_build_proof
import SszReference.Contract.ssz_verify_merkle_proof
import SszReference.Contract.ssz_encode_value
import SszReference.Contract.ssz_decode_value
import SszReference.Contract.ssz_value_level
import SszReference.Contract.ssz_child_level
import SszReference.Contract.ssz_level_leaf
import SszReference.Contract.ssz_level_root
import SszReference.Contract.ssz_subtree_root
import SszReference.Contract.ssz_hash_pair
import SszReference.Contract.ssz_progressive_root
import SszReference.Contract.ssz_active_fields_word

/-!
The `callees` list of each contract is the set of functions a run can call, directly or
through its callees: the closure of the allowed-call graph of include/ssz.inc
("Allowed calls"). `Spec.Guarantees.calls` checks every call a run records, the callees'
own calls included, so a contract must list the closure, not only the direct callees.

- `allowed f`: the direct calls include/ssz.inc allows `f` (`crypto_sha256` calls none here);
- `reach f`: `allowed f` closed under `allowed` (`grow` applied 8 times; 18 functions);
- `reach_closed`: `reach f` holds `allowed f` and every `allowed g` of its members;
- `<contract>_callees`: `c ∈ spec.callees ↔ c ∈ reach name` for each of the 18 contracts.
-/
namespace Ssz.Proofs.Reference.Callees

/-- The allowed calls of include/ssz.inc. -/
def allowed : String → List String
  | "ssz_serialize" => ["ssz_encode_value"]
  | "ssz_serialize_size" => ["ssz_encode_value"]
  | "ssz_encode_value" => ["ssz_encode_value"]
  | "ssz_deserialize" => ["ssz_decode_value"]
  | "ssz_deserialize_size" => ["ssz_decode_value"]
  | "ssz_decode_value" => ["ssz_decode_value"]
  | "ssz_hash_tree_root" => ["ssz_value_level", "ssz_level_root"]
  | "ssz_build_proof" => ["ssz_value_level", "ssz_child_level", "ssz_subtree_root", "ssz_progressive_root",
      "ssz_active_fields_word"]
  | "ssz_level_root" => ["ssz_subtree_root", "ssz_progressive_root", "ssz_active_fields_word", "ssz_hash_pair"]
  | "ssz_progressive_root" => ["ssz_subtree_root", "ssz_hash_pair"]
  | "ssz_subtree_root" => ["ssz_level_leaf", "ssz_hash_pair"]
  | "ssz_level_leaf" => ["ssz_child_level", "ssz_level_root"]
  | "ssz_child_level" => ["ssz_value_level"]
  | "ssz_hash_pair" => ["crypto_sha256"]
  | "ssz_verify_merkle_proof" => ["crypto_sha256"]
  | _ => []

/-- One closure step: add the allowed calls of every member. -/
def grow (s : List String) : List String :=
  s ++ (s.flatMap allowed).filter (fun g => !s.contains g)

/-- `grow` applied `n` times. -/
def growN : Nat → List String → List String
  | 0, s => s
  | n + 1, s => growN n (grow s)

/-- The functions a run of `f` can call. -/
def reach (f : String) : List String := growN 8 (allowed f)

/-- `l` and `r` hold the same strings. -/
def SameSet (l r : List String) : Bool := l.all (r.contains ·) && r.all (l.contains ·)

theorem sameSet_iff {l r : List String} (h : SameSet l r = true) (c : String) : c ∈ l ↔ c ∈ r := by
  unfold SameSet at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨fun hc => h.1 c hc, fun hc => h.2 c hc⟩

/-- `reach f` is closed: it holds `allowed f` and the allowed calls of each member. -/
def Closed (f : String) : Bool :=
  (allowed f).all ((reach f).contains ·) && (reach f).all (fun g => (allowed g).all ((reach f).contains ·))

theorem reach_closed : [ "ssz_serialize", "ssz_serialize_size", "ssz_deserialize", "ssz_deserialize_size",
    "ssz_hash_tree_root", "ssz_get_generalized_index", "ssz_build_proof", "ssz_verify_merkle_proof",
    "ssz_encode_value", "ssz_decode_value", "ssz_value_level", "ssz_child_level", "ssz_level_leaf",
    "ssz_level_root", "ssz_subtree_root", "ssz_progressive_root", "ssz_active_fields_word",
    "ssz_hash_pair"].all Closed = true := by decide +kernel

open Ssz.Contract

theorem serialize_callees (c : String) : c ∈ Serialize.spec.callees ↔ c ∈ reach "ssz_serialize" :=
  sameSet_iff (by decide +kernel) c
theorem serializeSize_callees (c : String) : c ∈ SerializeSize.spec.callees ↔ c ∈ reach "ssz_serialize_size" :=
  sameSet_iff (by decide +kernel) c
theorem deserialize_callees (c : String) : c ∈ Deserialize.spec.callees ↔ c ∈ reach "ssz_deserialize" :=
  sameSet_iff (by decide +kernel) c
theorem deserializeSize_callees (c : String) :
    c ∈ DeserializeSize.spec.callees ↔ c ∈ reach "ssz_deserialize_size" :=
  sameSet_iff (by decide +kernel) c
theorem hashTreeRoot_callees (c : String) : c ∈ HashTreeRoot.spec.callees ↔ c ∈ reach "ssz_hash_tree_root" :=
  sameSet_iff (by decide +kernel) c
theorem getGeneralizedIndex_callees (c : String) :
    c ∈ GetGeneralizedIndex.spec.callees ↔ c ∈ reach "ssz_get_generalized_index" :=
  sameSet_iff (by decide +kernel) c
theorem buildProof_callees (c : String) : c ∈ BuildProof.spec.callees ↔ c ∈ reach "ssz_build_proof" :=
  sameSet_iff (by decide +kernel) c
theorem verifyMerkleProof_callees (c : String) :
    c ∈ VerifyMerkleProof.spec.callees ↔ c ∈ reach "ssz_verify_merkle_proof" :=
  sameSet_iff (by decide +kernel) c
theorem encodeValue_callees (c : String) : c ∈ EncodeValue.spec.callees ↔ c ∈ reach "ssz_encode_value" :=
  sameSet_iff (by decide +kernel) c
theorem decodeValue_callees (c : String) : c ∈ DecodeValue.spec.callees ↔ c ∈ reach "ssz_decode_value" :=
  sameSet_iff (by decide +kernel) c
theorem valueLevel_callees (c : String) : c ∈ ValueLevel.spec.callees ↔ c ∈ reach "ssz_value_level" :=
  sameSet_iff (by decide +kernel) c
theorem childLevel_callees (c : String) : c ∈ ChildLevel.spec.callees ↔ c ∈ reach "ssz_child_level" :=
  sameSet_iff (by decide +kernel) c
theorem levelLeaf_callees (c : String) : c ∈ LevelLeaf.spec.callees ↔ c ∈ reach "ssz_level_leaf" :=
  sameSet_iff (by decide +kernel) c
theorem levelRoot_callees (c : String) : c ∈ LevelRoot.spec.callees ↔ c ∈ reach "ssz_level_root" :=
  sameSet_iff (by decide +kernel) c
theorem subtreeRoot_callees (c : String) : c ∈ SubtreeRoot.spec.callees ↔ c ∈ reach "ssz_subtree_root" :=
  sameSet_iff (by decide +kernel) c
theorem hashPair_callees (c : String) : c ∈ HashPair.spec.callees ↔ c ∈ reach "ssz_hash_pair" :=
  sameSet_iff (by decide +kernel) c

theorem progressiveRoot_callees (c : String) :
    c ∈ ProgressiveRoot.spec.callees ↔ c ∈ reach "ssz_progressive_root" :=
  sameSet_iff (by decide +kernel) c
theorem activeFieldsWord_callees (c : String) :
    c ∈ ActiveFieldsWord.spec.callees ↔ c ∈ reach "ssz_active_fields_word" :=
  sameSet_iff (by decide +kernel) c

end Ssz.Proofs.Reference.Callees
