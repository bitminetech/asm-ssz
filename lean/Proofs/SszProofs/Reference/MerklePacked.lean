import SszProofs.Reference.MerkleBits
import SszProofs.Reference.MerkleNodes

/-!
The packed kinds of `MerkleComposes`: a level of packed data and EthLib's
layout of a boolean, a uint, a byte or bit vector, a byte or bit list, and a
sequence of basic elements have the same root.
-/
namespace Ssz.Proofs.Reference.MerklePacked

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase

/-! ## Little-endian numbers -/

theorem readLE_succ (m : Memory) (p w : Nat) :
    readLE m p (w + 1) = (byteAt m p).toNat + 256 * readLE m (p + 1) w := rfl

theorem readLE_lt (m : Memory) : ∀ (w p : Nat), readLE m p w < 2 ^ (8 * w)
  | 0, p => by simp [readLE]
  | w + 1, p => by
    rw [readLE_succ]
    have ih := readLE_lt m w (p + 1)
    have hb := (byteAt m p).toNat_lt
    have hp : 2 ^ (8 * (w + 1)) = 256 * 2 ^ (8 * w) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    rw [hp]
    omega

theorem readLE_byte (m : Memory) : ∀ (w p i : Nat), i < w →
    (readLE m p w >>> (8 * i)) % 256 = (byteAt m (p + i)).toNat
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | w + 1, p, 0, _ => by
    rw [readLE_succ]
    have hb := (byteAt m p).toNat_lt
    simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero]
    omega
  | w + 1, p, i + 1, h => by
    rw [readLE_succ, Nat.mul_add, Nat.mul_one, Nat.add_comm (8 * i) 8, Nat.shiftRight_add]
    have hb := (byteAt m p).toNat_lt
    have hs : ((byteAt m p).toNat + 256 * readLE m (p + 1) w) >>> 8 = readLE m (p + 1) w := by
      rw [Nat.shiftRight_eq_div_pow]
      show _ / 256 = _
      omega
    rw [hs, readLE_byte m w (p + 1) i (by omega)]
    congr 2
    omega

theorem uintBytes_readLE (m : Memory) (p w : Nat) : uintBytes w (readLE m p w) = bytesAt m p w := by
  apply ba_ext
  · rw [bytesAt_size]; simp [uintBytes, ← ByteArray.size_data]
  · intro i h₁ h₂
    rw [bytesAt_getElem]
    have hi : i < w := by rw [bytesAt_size] at h₂; exact h₂
    simp only [uintBytes, ByteArray.getElem_eq_getElem_data, EthLib.Base.ByteOrder.toLE,
      Vector.toArray_ofFn, Array.getElem_ofFn]
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', show 2 ^ 8 = 256 from rfl, readLE_byte m w p i hi]

theorem serialize_uint (m : Memory) (p w : Nat) :
    EthLib.Serialization.Ssz.serialize (.uint w) (.uint (readLE m p w)) = .ok (bytesAt m p w) := by
  have h := readLE_lt m w p
  simp only [EthLib.Serialization.Ssz.serialize, h, uintFits_iff, if_true, uintBytes_readLE]

theorem serialize_bool (m : Memory) (p : Nat) (b : Bool) (h : byteAt m p = if b then 1 else 0) :
    EthLib.Serialization.Ssz.serialize .bool (.bool b) = .ok (bytesAt m p 1) := by
  simp only [EthLib.Serialization.Ssz.serialize]
  congr 1
  apply ba_ext
  · rw [bytesAt_size]; rfl
  · intro i h₁ h₂
    have : i = 0 := by rw [bytesAt_size] at h₂; omega
    subst this
    rw [bytesAt_getElem, Nat.add_zero, h]
    rfl

/-! ## A packed level against EthLib's packed layout -/

theorem root_packed (D : Descriptor) (m : Memory) (f b : Nat) (d : Desc) (v : Value)
    (a len mixin length cap : Nat) (mix : Option ByteArray)
    (hl : merkleLayout d v = .ok ⟨.packed (packBytes (bytesAt m a len)), some cap, mix⟩)
    (room : (packBytes (bytesAt m a len)).size ≤ cap) (hcap : cap ≤ 2 ^ 63)
    (hmix : MixOk (packedLevel (depthFor cap) a len mixin length) mix) :
    hashTreeRootAt (b + 1) d v = .ok (levelRoot D m (f + 1) (packedLevel (depthFor cap) a len mixin length)) := by
  rw [hashTreeRootAt_succ b d v _ cap mix _ hl (layoutChunksAt_packed _ _ _ _) room,
    levelRoot_packed D m f (depthFor cap) a len mixin length cap mix rfl hcap hmix]

theorem root_packed_spine (D : Descriptor) (m : Memory) (f b : Nat) (d : Desc) (v : Value)
    (a len mixin length : Nat) (mix : Option ByteArray)
    (hl : merkleLayout d v = .ok ⟨.packed (packBytes (bytesAt m a len)), none, mix⟩)
    (hmix : MixOk (packedLevel depthSpine a len mixin length) mix) :
    hashTreeRootAt (b + 1) d v = .ok (levelRoot D m (f + 1) (packedLevel depthSpine a len mixin length)) := by
  rw [hashTreeRootAt_succ_spine b d v _ mix _ hl (layoutChunksAt_packed _ _ _ _),
    levelRoot_spine D m f _ _ mix (by simp [packedLevel, packBytes_size, bytesAt_size]) rfl
      (packed_leaf D m f depthSpine a len mixin length) hmix]

theorem packBytes_bytesAt_size (m : Memory) (a len : Nat) :
    (packBytes (bytesAt m a len)).size = (len + 31) / 32 := by
  rw [packBytes_size, bytesAt_size]

end Ssz.Proofs.Reference.MerklePacked
