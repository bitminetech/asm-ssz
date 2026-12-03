import SszProofs.Reference.DecodeComposesLeaf

/-!
`DecodeComposes`, label 30 for a `ByteList` and a `BitList`: the part checks
(LIMIT, TRUNCATED; TRUNCATED, EMPTY_ENCODING, NO_DELIMITER, TRAILING_ZEROS, LIMIT) in
the order of v0.1.0 `deserialize`, and the part the value adds.
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes

variable {D : Descriptor} {m : Memory} {e pos0 i : Nat} {n : TypeNode}

/-- The walk's result of a part (label 30) against the v0.1.0 result. -/
def PRes (D : Descriptor) (e pos0 i : Nat) (st : DState) :
    Except Nat (Value × Nat) → Except Nat DState → Prop
  | .error c, w => w = .error c
  | .ok (v, rel'), w => ∃ st', w = .ok st' ∧ st'.pos = pos0 + rel' ∧ rel' ≤ e - pos0 ∧
      ∃ pc : Image × Nat, ImgP D i v pc ∧ st'.next = st.next + roundUp8 pc.1.size

/-! ## The highest set bit -/

theorem bit_cond (x : UInt8) (k : Nat) (hk : k < 8) :
    ((x >>> UInt8.ofNat k) &&& 1 == 1) = decide (x.toNat / 2 ^ k % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  have h : ((x >>> UInt8.ofNat k) &&& 1).toNat = x.toNat / 2 ^ k % 2 := by
    have hk8 : (UInt8.ofNat k).toNat % 8 = k := by simp [UInt8.toNat_ofNat]; omega
    rw [UInt8.toNat_and, UInt8.toNat_shiftRight, hk8, show UInt8.toNat 1 = 1 from rfl, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow]
  constructor
  · intro h1; rw [← h, h1]; rfl
  · intro h1; apply UInt8.toNat_inj.mp; rw [h, h1]; rfl

theorem highestBit_log2 (x : UInt8) (hx : x.toNat ≠ 0) : highestBit x = Nat.log2 x.toNat := by
  have hlt : x.toNat < 256 := x.toNat_lt
  unfold highestBit
  rw [bit_cond x 7 (by decide), bit_cond x 6 (by decide), bit_cond x 5 (by decide), bit_cond x 4 (by decide),
    bit_cond x 3 (by decide), bit_cond x 2 (by decide), bit_cond x 1 (by decide)]
  symm
  rw [Nat.log2_eq_iff hx]
  simp only [decide_eq_true_eq, Nat.reducePow]
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    (constructor <;> simp only [Nat.reducePow, Nat.reduceAdd] <;> omega)

theorem beq0 (x : UInt8) : (x == 0) = decide (x.toNat = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact UInt8.toNat_inj.mp h

theorem all_zero_iff (m : Memory) (a k : Nat) :
    (bytesAt m a k).data.all (· == 0) = (List.range k).all (fun j => decide ((byteAt m (a + j)).toNat = 0)) := by
  simp [bytesAt, List.all_map, Function.comp_def, beq0]

/-! ## `ByteList` -/

theorem imgP_byteList (hn : D.node? i = some n) (hk : n.kind = kindByteList) (hs : n.sszSize = 0)
    (b : ByteArray) : ImgP D i (.bytes b) (.data b, b.size) := by
  intro G hG
  obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by split at hG <;> omega⟩
  simp [partImage, hn, hs, hk]

theorem part_byteList (hp : pos0 ≤ e) (hn : D.node? i = some n) (hk : n.kind = kindByteList)
    (hs : n.sszSize = 0) (child : DecChild) (r b scope rel : Nat) (st : DState)
    (hpos : st.pos = pos0 + rel) (hrel : rel ≤ e - pos0) :
    PRes D e pos0 i st (V010.deser (.byteList n.length) (dat m pos0 e) rel scope)
      (decPart D m child i n r b scope e st) := by
  rw [V010.deser]
  unfold decPart
  rw [if_neg (show ¬n.kind = kindContainer by rw [hk]; decide), if_pos hk]
  by_cases h1 : n.length < scope
  · rw [if_pos h1, if_pos h1]; rfl
  · rw [if_neg h1, if_neg h1, read_eq]
    by_cases h2 : rel + scope ≤ e - pos0
    · rw [if_pos h2, if_neg (by omega)]
      refine ⟨_, rfl, by simp only [DState.store]; omega, h2, _, imgP_byteList hn hk hs _, ?_⟩
      simp only [data_size, bytesAt_size]
    · rw [if_neg h2, if_pos (by omega)]; rfl

/-! ## `BitList` -/

theorem imgP_bitList (hn : D.node? i = some n) (hk : n.kind = kindBitList) (hs : n.sszSize = 0)
    (bs : Array Bool) : ImgP D i (.bits bs) (.data (packBits bs ((bs.size + 7) / 8)), bs.size) := by
  intro G hG
  obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by split at hG <;> omega⟩
  simp [partImage, hn, hs, hk, show ¬kindBitList = kindByteList by decide]

theorem unpackBits_size (data : ByteArray) (k : Nat) : (unpackBits data k).size = k := by
  simp [unpackBits]

theorem part_bitList (hp : pos0 ≤ e) (hn : D.node? i = some n) (hk : n.kind = kindBitList)
    (hs : n.sszSize = 0) (child : DecChild) (r b scope rel : Nat) (st : DState)
    (hpos : st.pos = pos0 + rel) (hrel : rel ≤ e - pos0) :
    PRes D e pos0 i st (V010.deser (.bitList n.length) (dat m pos0 e) rel scope)
      (decPart D m child i n r b scope e st) := by
  rw [V010.deser]
  unfold decPart
  rw [if_neg (show ¬n.kind = kindContainer by rw [hk]; decide),
    if_neg (show ¬n.kind = kindByteList by rw [hk]; decide), if_pos hk, read_eq]
  unfold decBitList
  by_cases h2 : rel + scope ≤ e - pos0
  · rw [if_pos h2, if_neg (by omega)]
    dsimp only
    unfold V010.bitListBytes
    rw [bytesAt_size]
    by_cases h0 : scope = 0
    · rw [if_pos h0, if_pos h0]; rfl
    rw [if_neg h0, if_neg h0]
    have hlast : (bytesAt m (pos0 + rel) scope)[scope - 1]! = byteAt m (st.pos + scope - 1) := by
      rw [getElem!_pos (bytesAt m (pos0 + rel) scope) (scope - 1) (by rw [bytesAt_size]; omega),
        bytesAt_getElem]
      congr 1; omega
    rw [hlast, all_zero_iff, ← hpos]
    by_cases h3 : (byteAt m (st.pos + scope - 1)).toNat = 0
    · by_cases h4 : (List.range scope).all (fun j => decide ((byteAt m (st.pos + j)).toNat = 0)) = true
      · simp only [h3, h4, if_true]; rfl
      · simp only [h3, h4, if_true, if_false, Bool.false_eq_true]; rfl
    · have h4 : ¬(List.range scope).all (fun j => decide ((byteAt m (st.pos + j)).toNat = 0)) = true := by
        intro h
        have := List.all_eq_true.mp h (scope - 1) (List.mem_range.mpr (by omega))
        simp only [decide_eq_true_eq] at this
        exact h3 (by rw [show st.pos + scope - 1 = st.pos + (scope - 1) by omega]; exact this)
      rw [if_neg h3, if_neg h4, if_neg h3]
      rw [highestBit_log2 _ h3]
      dsimp only
      by_cases h5 : n.length < 8 * (scope - 1) + Nat.log2 (byteAt m (st.pos + scope - 1)).toNat
      · rw [if_pos h5, if_pos (by omega)]; rfl
      · rw [if_neg h5, if_neg (by omega)]
        refine ⟨_, rfl, ?_, h2, _, imgP_bitList hn hk hs _, ?_⟩
        · simp only [DState.store]
          split <;> simp only [DState.store] <;> omega
        · simp only [data_size, packBits_size, unpackBits_size]
          congr 2
          omega
  · rw [if_neg h2, if_pos (by omega)]; rfl

end Ssz.Proofs.Reference.DecodeComposes
