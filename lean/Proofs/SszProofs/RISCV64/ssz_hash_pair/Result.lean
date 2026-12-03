import SszProofs.RISCV64.ssz_hash_pair.Facts

/-! The 64-byte message of `ssz_hash_pair` and the bridge from asm-crypto's
digest in memory to the contract's `rootAt` and `Reference.hashPair`. -/

namespace Ssz.RISCV64.ssz_hash_pair

open Crypto.RISCV64
open Ssz.Contract.HashPair
open Ssz.Layout (rootAt bytesAt byteAt)

/-- `left || right` as read at entry. -/
def msgBytes (m : Bytes) (a : Args) : ByteArray := rootAt m a.left ++ rootAt m a.right

theorem bytesAt_data (m : Bytes) (x n : Nat) :
    (bytesAt m x n).data = ((List.range n).map fun i => byteAt m (x + i)).toArray := rfl

theorem msg_size (m : Bytes) (a : Args) : (msgBytes m a).size = 64 := by
  simp [msgBytes, rootAt, ByteArray.size_append, Ssz.Layout.bytesAt_size]

theorem msg_get (m : Bytes) (a : Args) {i : Nat} (hi : i < 64) :
    ((msgBytes m a).get! i).toBitVec =
      if i < 32 then m (BitVec.ofNat 64 (a.left + i)) else m (BitVec.ofNat 64 (a.right + (i - 32))) := by
  have hsz : i < (msgBytes m a).data.size := by
    have := msg_size m a; simp only [ByteArray.size] at this; omega
  rw [show (msgBytes m a).get! i = (msgBytes m a).data[i]! from rfl, getElem!_pos (msgBytes m a).data i hsz]
  simp only [msgBytes, rootAt, ByteArray.data_append, bytesAt_data, Array.getElem_append,
    List.size_toArray, List.length_map, List.length_range, List.getElem_toArray, List.getElem_map,
    List.getElem_range, byteAt]
  split <;> rfl

/-- The digest that asm-crypto's call result places at `out` is the contract's root. -/
theorem root_of_digest (mem : Memory) (m' : Bytes) (hm : ∀ p, mem.read8 p = m' p) (out : Nat)
    (msg : ByteArray) (hsize : msg.size < 2 ^ 61)
    (dig : Crypto.ARM64.Imported.memoryBytes32 mem (BitVec.ofNat 64 out) =
      (Crypto.Reference.digest msg).map UInt8.toBitVec) :
    rootAt m' out = EthLib.Cryptography.Hash.Sha256.hash msg := by
  have d : Crypto.Reference.digest msg = EthLib.Cryptography.Hash.Sha256.hash32 msg := by
    unfold Crypto.Reference.digest; rw [if_neg (by omega)]
  rw [d] at dig
  rw [← Ssz.Reference.packBytes_hash32]
  unfold rootAt bytesAt EthLib.Base.packBytes
  congr 1
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [List.size_toArray, List.length_map, List.length_range] at h1
    have := congrArg (fun v : Vector (BitVec 8) 32 => v[i]'h1) dig
    simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map] at this
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, byteAt]
    rw [Vector.getElem_toArray]
    apply UInt8.toBitVec_inj.mp
    rw [← this]
    show m' (BitVec.ofNat 64 (out + i)) = _
    rw [← hm]
    show mem.read8 (BitVec.ofNat 64 (out + i)) = _
    rw [BitVec.ofNat_add]

end Ssz.RISCV64.ssz_hash_pair
