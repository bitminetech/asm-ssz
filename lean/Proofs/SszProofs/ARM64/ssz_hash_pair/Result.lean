import SszProofs.ARM64.ssz_hash_pair.Entry

/-!
The result bridge of `ssz_hash_pair`: asm-crypto's reference digest of the 64
bytes `left || right`, written at `out`, is `Ssz.Reference.hashPair` of the
contract roots (EthLib SHA-256).
-/

namespace Ssz.ARM64.ssz_hash_pair

open Arm64 Ssz.ARM64 Ssz.ARM64.Bridge Crypto.ARM64.Imported Ssz.Layout

/-- The message bytes are `left ++ right` of the contract memory. -/
theorem message_roots (m : Crypto.Baseline.Memory) (mem : Arm64.Memory) (h : ∀ p, mem.read8 p = m p)
    (left right : Nat) :
    (pairMessage mem (BitVec.ofNat 64 left) (BitVec.ofNat 64 right)).bytes = rootAt m left ++ rootAt m right := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  simp only [pairMessage, rootAt, bytesAt]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_ofFn] at h1
    rw [Array.getElem_ofFn]
    by_cases hi : i < 32
    · rw [Array.getElem_append_left (by simp; exact hi)]
      simp only [if_pos hi, List.getElem_toArray, List.getElem_map, List.getElem_range, byteAt, addr, h,
        BitVec.ofNat_add]
    · rw [Array.getElem_append_right (by simp; omega)]
      simp only [if_neg hi, List.getElem_toArray, List.getElem_map, List.getElem_range, byteAt, addr, h,
        BitVec.ofNat_add, List.size_toArray, List.length_map, List.length_range]

/-- `out` holds `hashPair` of the roots. -/
theorem result_bridge (m : Crypto.Baseline.Memory) (mem t : Arm64.Memory) (h : ∀ p, mem.read8 p = m p)
    (left right out : Nat)
    (digest : memoryBytes32 t (BitVec.ofNat 64 out) =
      (Crypto.Reference.sha256 (pairMessage mem (BitVec.ofNat 64 left) (BitVec.ofNat 64 right))).2.map
        UInt8.toBitVec) :
    rootAt (fun p => t.read8 p) out = Ssz.Reference.hashPair (rootAt m left) (rootAt m right) := by
  have size : (pairMessage mem (BitVec.ofNat 64 left) (BitVec.ofNat 64 right)).bytes.size = 64 :=
    msg_size _ _ _
  have dig : (Crypto.Reference.sha256 (pairMessage mem (BitVec.ofNat 64 left) (BitVec.ofNat 64 right))).2 =
      EthLib.Cryptography.Hash.Sha256.hash32 (rootAt m left ++ rootAt m right) := by
    simp only [Crypto.Reference.sha256, Crypto.Reference.digest, size]
    rw [if_neg (by norm_num), message_roots m mem h]
  rw [dig] at digest
  rw [Ssz.Reference.hashPair, ← Ssz.Reference.packBytes_hash32]
  apply ByteArray.ext
  simp only [rootAt, bytesAt, EthLib.Base.packBytes]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [List.size_toArray, List.length_map, List.length_range] at h1
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, byteAt, addr]
    have e := congrArg (fun v : Vector (BitVec 8) 32 => v[i]'h1) digest
    simp only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map] at e
    rw [← BitVec.ofNat_add] at e
    apply UInt8.toBitVec_inj.mp
    rw [e]
    rfl

end Ssz.ARM64.ssz_hash_pair
