import SszReference.Reference.Merkle
import SszReference.Reference.DecodeValue
import SszReference.Reference.Codec
import SszReference.Contract.L0

/-!
Checked facts behind the four reference-layer findings of 2026-12-03. The
assembly and the requirements were changed for findings 1 to 4; these facts
stay as regression facts about the references.

1. `limit0_*`: a list type of limit 0 has `chunks` 0. The old assembly depth
   (the bit length of `chunks - 1` in 64 bits) is 64; the reference depth is 0. A
   level with no leaves has the zero root of its depth (`empty_level_root`), so
   the two depths give different roots exactly when the zero roots of depth 64
   and 0 differ. The patched `ssz_value_level` gives 0.
2. Padding: resolved in the assembly; no Lean fact is kept (its concrete
   descriptor check was too slow to evaluate in the kernel).
3. `overflow_*`: EthLib refuses an encoding of 2^32 bytes or more with
   `offsetOverflow`, which has no asm-ssz status; v0.1.0 accepts it. The
   requirements now exclude such values ("Caller must").
4. `callerGap_hashPair`: `left` and `right` of `ssz_hash_pair` must be apart
   from the `sha` ByteList (now in merkleization.md).
-/
namespace Ssz.Proofs.Reference.Findings

set_option maxRecDepth 200000

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

/-- Memory holding `bytes` from address 0, zero elsewhere. -/
def arena (bytes : ByteArray) : Memory := fun p => (bytes[p.toNat]?.getD 0).toBitVec

/-- The 8 little-endian bytes of each number, in order. -/
def words (ns : List Nat) : ByteArray := ns.foldl (fun acc n => acc ++ u64Bytes n) .empty

/-! ## 1. Limit 0 -/

/-- The depth the assembly computes from `chunks`: x86-64 `bsr` of `chunks - 1`
plus 1 (0 when `chunks - 1` is 0), ARM64 and RISC-V the bit length of
`chunks - 1`, all in 64-bit arithmetic. -/
def asmDepth (chunks : Nat) : Nat := bitLength 65 ((chunks + 2 ^ 64 - 1) % 2 ^ 64)
where
  /-- The bit length of `x`: shift right until zero and count, as the RISC-V loop does. -/
  bitLength : Nat → Nat → Nat
    | 0, _ => 0
    | fuel + 1, x => if x = 0 then 0 else 1 + bitLength fuel (x / 2)

theorem limit0_depth : asmDepth 0 = 64 ∧ depthFor 0 = 0 := by decide +kernel

/-- A level with no leaves and the length 0 mixed in has the root of the zero tree of
its depth, mixed with the length 0. -/
theorem empty_subtree (leaf : Nat → ByteArray) (d : Nat) : subtreeWith leaf 0 0 d = zeroSubtree d := by
  cases d with
  | zero => simp only [subtreeWith, Nat.le_refl, if_true]
  | succ d => simp only [subtreeWith, Nat.le_refl, if_true]

theorem mixIn_eq_hashPair (r w : ByteArray) : mixIn r w = hashPair r w := rfl

theorem empty_level_root (D : Descriptor) (m : Memory) (fuel : Nat) (L : Level)
    (hc : L.count = 0) (hm : L.mixin = 1) (hl : L.length = 0) (hd : L.depth ≠ depthSpine) :
    levelRoot D m (fuel + 1) L = mixIn (zeroSubtree L.depth) (lengthWord 0) := by
  rw [levelRoot_succ_of_ne_spine D m fuel L hd (by omega), if_pos hm, hl, mixIn_eq_hashPair]
  unfold Ssz.Reference.subtreeRoot
  rw [hc, empty_subtree]

/-! ## 3. Encodings of 2^32 bytes or more -/

/-- EthLib refuses to serialize a byte list of 2^32 bytes or more. -/
theorem overflow_serialize (limit : Nat) (data : ByteArray) (fits : data.size ≤ limit)
    (big : 2 ^ 32 ≤ data.size) :
    EthLib.Serialization.Ssz.serialize (.byteList limit) (.bytes data) = .error (.offsetOverflow data.size) := by
  have h1 : ¬data.size > limit := by omega
  have h2 : data.size ≥ 2 ^ (8 * bytesPerOffset) := big
  rw [EthLib.Serialization.Ssz.serialize]
  simp only [h1, h2, if_true, if_false]
  rfl

/-- That refusal has no asm-ssz status. The serialize contracts take the v0.1.0 encoder
`V010Encode.serialize` as their reference, which encodes such a value or refuses it with
`RANGE`; `V010EncodeAgree` relates the two for encodings shorter than 2^32 bytes. -/
theorem overflow_no_code (n : Nat) : Status.statusOfErr (.offsetOverflow n) = none := by
  simp [Status.statusOfErr]

/-- v0.1.0 accepts the same encoding as a byte list, EthLib refuses it. -/
theorem overflow_decode (limit : Nat) (data : ByteArray) (fits : data.size ≤ limit)
    (big : 2 ^ 32 ≤ data.size) :
    V010.decodeBytes (.byteList limit) data = .ok (.bytes data) ∧
      EthLib.Serialization.Ssz.deserialize (.byteList limit) data = .error (.offsetOverflow data.size) := by
  constructor
  · simp [V010.decodeBytes, Nat.not_lt.mpr fits]
  · have h2 : data.size ≥ 2 ^ (8 * bytesPerOffset) := big
    rw [EthLib.Serialization.Ssz.deserialize]
    simp only [h2, if_true]
    rfl

/-! ## 4. Caller conditions the requirements do not list -/

/-- `ssz_hash_pair` copies `left` and then `right` into the 64 input bytes of the `sha`
ByteList. merkleization.md does not keep `right` apart from those bytes. With `right`
at the start of them, the copy of `left` overwrites `right` before it is read, so the
hashed bytes are not `left ++ right`. -/
def copyLeft (m : Memory) (left dst : Nat) : Memory :=
  fun p => if dst ≤ p.toNat ∧ p.toNat < dst + 32 then m (addr (left + (p.toNat - dst))) else m p

theorem callerGap_hashPair :
    let m : Memory := arena (⟨Array.replicate 32 0⟩ ++ ⟨Array.replicate 32 1⟩)
    let left := 0
    let right := 32
    let shaInput := 32
    bytesAt (copyLeft m left shaInput) right 32 ≠ bytesAt m right 32 := by
  decide +kernel

end Ssz.Proofs.Reference.Findings
