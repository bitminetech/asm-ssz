import SszProofs.Reference.MerkleWalkBounds2

/-!
The bit count of a `BitVector` or `BitList` and its byte count `(bits + 7) / 8`, with
`DescriptorValid`'s rule `Descriptor.BitLengthFits` (length at most 2^64 − 8):

- `bits_nowrap`: any bit count at most the node's `length` meets `bits + 7 < 2^64`, so
  the machine's `bits + 7` and `(bits + 7) / 8` equal the whole numbers; this is the
  form the encode and decode proofs use;
- `bitList_count_le`: a `BitList` part that reads has at most `length` bits;
- `ValueLevel.bitList_nowrap`: on the entry of `ssz_value_level` for a `BitList`, the
  level's `length` (the count the assembly adds 7 to) is at most the node's `length`,
  so `count + 7 < 2^64`.
-/
namespace Ssz.Proofs.Reference.MerkleWalkBounds

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L0
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleReaders

theorem bitLengthFits_of_valid (m : Memory) (d : Nat) (hv : DescriptorValid m d) :
    (descriptorAt m d).BitLengthFits := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hb⟩ := hv
  exact hb

/-- A bit count at most the `length` of a `BitVector` or `BitList` node of a valid
descriptor: `bits + 7` and the byte count `(bits + 7) / 8` stay below 2^64. -/
theorem bits_nowrap (D : Descriptor) (hb : D.BitLengthFits) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindBitVector ∨ n.kind = kindBitList) (bits : Nat) (hbits : bits ≤ n.length) :
    bits + 7 < 2 ^ 64 ∧ (bits + 7) / 8 < 2 ^ 61 := by
  have := hb i n hn hk
  omega

theorem bitList_count_le (D : Descriptor) (m : Memory) (r i a cap cnt : Nat) (x : Value) (n : TypeNode)
    (hn : D.node? i = some n) (hk : n.kind = kindBitList) (h : readPart D m r i a cap cnt = some x) :
    cnt ≤ n.length := by
  cases r with
  | zero => simp [readPart] at h
  | succ r =>
  rw [readPart, hn] at h
  simp only [Option.bind_some, bind, pure] at h
  split at h; · cases h
  try rw [if_neg (by rw [hk]; decide)] at h
  try rw [if_pos hk] at h
  split at h
  · rename_i hc; exact hc.1
  · cases h

theorem bitList_ssz_zero (D : Descriptor) (hN : AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindBitList) : n.sszSize = 0 := by
  obtain ⟨x, hx, hs, _, _⟩ := node_info D hN i n hn
  rw [hs]
  rw [MerkleNodes.info_succ D _ i n hn] at hx
  rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide),
    if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hx
  cases hx
  rfl

theorem partLevel_bitList_length (D : Descriptor) (depth i part cnt : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindBitList) : (partLevel D depth i part cnt).length = cnt := by
  unfold partLevel
  simp [hn, hk, kindBitList, kindContainer, kindByteList, packedLevel]

/-- The level of a valid `BitList` slot has `length` (the bit count) at most the node's
`length`. -/
theorem bitList_level_le (D : Descriptor) (hN : AllValid D) (m : Memory) (i : Nat) (s : SlotRef)
    (hs : SlotValid D m i s) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindBitList) :
    (valueLevel D m i s).length ≤ n.length := by
  obtain ⟨_, hsome, _, _⟩ := hs
  have hz := bitList_ssz_zero D hN i n hn hk
  have hk9 : n.kind ≠ kindContainer := by rw [hk]; decide
  unfold slotValue at hsome
  rw [hn] at hsome
  dsimp only at hsome
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  by_cases hform : s.form = formPlace
  · rw [if_pos hform, if_neg (by omega)] at hx
    have hvl : valueLevel D m i s = partLevel D (depthFor n.chunks) i (s.b + partOffset m s.p) (partCount m s.p) := by
      unfold valueLevel; simp [hn, hform, hz]
    rw [hvl, partLevel_bitList_length D _ i _ _ n hn hk]
    exact bitList_count_le D m _ i _ _ _ x n hn hk hx
  · rw [if_neg hform] at hx
    split at hx
    rotate_left; · cases hx
    split at hx
    rotate_left; · cases hx
    have hvl : valueLevel D m i s =
        partLevel D (depthFor n.chunks) i (s.p + partOffset m (s.p + 8)) (partCount m (s.p + 8)) := by
      unfold valueLevel; simp [hn, hform, hk9]
    rw [hvl, partLevel_bitList_length D _ i _ _ n hn hk]
    have hr : valueFuel D = (4 * D.nodesCount + 7) + 1 := by unfold valueFuel; omega
    rw [hr, readVar, hn] at hx
    simp only [Option.bind_some, bind, pure] at hx
    split at hx; · cases hx
    try rw [if_neg hk9] at hx
    split at hx
    rotate_left; · cases hx
    exact bitList_count_le D m _ i _ _ _ x n hn hk hx

end Ssz.Proofs.Reference.MerkleWalkBounds

namespace Ssz.Proofs.Reference.MerkleWalkBounds.ValueLevel

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.ValueLevel
  Ssz.Proofs.Reference.MerkleWalkBounds

/- `ssz_value_level` for a `BitList`: the bit count `count` that the assembly adds 7 to
is the level's `length`, at most the node's `length`, so `count + 7 < 2^64`. -/
theorem bitList_nowrap (m : Memory) (a : Args) (he : spec.entry m a) (n : TypeNode)
    (hn : (D m a).node? (nodeIndex m a) = some n) (hk : n.kind = kindBitList) (W : Level)
    (hW : valueLevel (D m a) m (nodeIndex m a) (slotRef m a) = W) :
    W.length + 7 < 2 ^ 64 ∧ (W.length + 7) / 8 < 2 ^ 61 := by
  obtain ⟨⟨hv, _⟩, _, _, _, hsv, _⟩ := he
  have hN : MerkleSeq.AllValid (D m a) := by
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv; exact hN
  have hb : (D m a).BitLengthFits := bitLengthFits_of_valid m a.desc hv
  generalize D m a = DD at hN hsv hW hn hb
  generalize nodeIndex m a = ii at hsv hW hn
  generalize slotRef m a = ss at hsv hW
  have hle := bitList_level_le DD hN m ii ss hsv n hn hk
  rw [hW] at hle
  exact bits_nowrap DD hb ii n hn (Or.inr hk) _ hle

end Ssz.Proofs.Reference.MerkleWalkBounds.ValueLevel
