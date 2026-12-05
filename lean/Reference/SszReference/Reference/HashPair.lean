import EthLib.Serialization.Ssz.Merkle.Tree

/-!
Local reference of the L0 helper `ssz_hash_pair`, written from its requirement
"Writes SHA-256(`left` || `right`) to `out`" (merkleization.md).
-/
namespace Ssz.Reference

open EthLib.Serialization.Ssz EthLib.Cryptography.Hash

/-- SHA-256 of the 64 bytes `left ++ right`. -/
def hashPair (left right : ByteArray) : ByteArray := Sha256.hash (left ++ right)

/-- The local reference is EthLib's SSZ node hash. -/
theorem hashPair_eq_combine (left right : ByteArray) : hashPair left right = combine left right := rfl

/-- The 32-byte digest that asm-crypto's `crypto_sha256` contract gives, as bytes. -/
theorem packBytes_hash32 (message : ByteArray) :
    EthLib.Base.packBytes (Sha256.hash32 message) = Sha256.hash message := rfl

end Ssz.Reference
