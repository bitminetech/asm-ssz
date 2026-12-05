import SszProofs.Reference.DecodeComposesMain

/-!
`TopComposes`: v0.1.0 `decode_bytes` (`V010.decodeBytes`) of each top type through
`deserialize(stream, len(data))` at position 0, and the size of the top image.
-/
namespace Ssz.Proofs.Reference.TopComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.DecodeComposes

macro "db_open" : tactic =>
  `(tactic| (unfold V010.decodeBytes; dsimp only; rw [V010.deser]; unfold V010.read; simp only [Nat.zero_add, Nat.le_refl, if_true, ByteArray.extract_zero_size]))

/-- `decode_bytes` of a byte list or bit list is its stream decode of the whole input. -/
theorem decodeBytes_byteList (l : Nat) (data : ByteArray) :
    V010.decodeBytes (.byteList l) data = (V010.deser (.byteList l) data 0 data.size).map (·.1) := by
  db_open
  by_cases h : l < data.size <;> simp [h, Except.map]

theorem decodeBytes_bitList (l : Nat) (data : ByteArray) :
    V010.decodeBytes (.bitList l) data = (V010.deser (.bitList l) data 0 data.size).map (·.1) := by
  db_open
  cases V010.bitListBytes l data <;> rfl

theorem decodeBytes_uint (w : Nat) (data : ByteArray) (h : data.size = w) :
    V010.decodeBytes (.uint w) data = (V010.deser (.uint w) data 0 data.size).map (·.1) := by
  subst h
  db_open
  simp [Except.map]

theorem decodeBytes_byteVector (w : Nat) (data : ByteArray) (h : data.size = w) :
    V010.decodeBytes (.byteVector w) data = (V010.deser (.byteVector w) data 0 data.size).map (·.1) := by
  subst h
  db_open
  simp [Except.map]

theorem decodeBytes_bitVector (w : Nat) (data : ByteArray) (h : data.size = (w + 7) / 8) :
    V010.decodeBytes (.bitVector w) data = (V010.deser (.bitVector w) data 0 data.size).map (·.1) := by
  db_open
  simp only [h, ne_eq, not_true_eq_false, if_false]
  cases V010.bitVectorBytes w data <;> rfl

theorem decodeBytes_bool (data : ByteArray) (h : data.size = 1) :
    V010.decodeBytes .bool data = (V010.deser .bool data 0 data.size).map (·.1) := by
  unfold V010.decodeBytes
  dsimp only
  rw [V010.deser]
  rw [if_neg (by omega)]
  simp only [Nat.zero_add, h, Nat.min_self]
  rw [show data.extract 0 1 = data by rw [← h]; exact ByteArray.extract_zero_size]
  cases V010.boolBytes data <;> rfl

/-- The size of the top image from the image of each form. -/
theorem topImageSize_fixed (D : Descriptor) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hs : n.sszSize ≠ 0) (v : Value) (img : Image) (h : fixedImage D (valueFuel D) i v = some img) :
    topImageSize D i v = some img.size := by
  simp [topImageSize, topImage, hn, hs, h]

theorem topImageSize_var (D : Descriptor) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hs : n.sszSize = 0) (v : Value) (img : Image) (h : varImage D (valueFuel D) i v = some img) :
    topImageSize D i v = some img.size := by
  simp [topImageSize, topImage, hn, hs, h, Image.size]

theorem topImage_fixed (D : Descriptor) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hs : n.sszSize ≠ 0) (v : Value) (img : Image) (h : fixedImage D (valueFuel D) i v = some img) :
    topImage D i v = some img := by
  simp [topImage, hn, hs, h]

end Ssz.Proofs.Reference.TopComposes
