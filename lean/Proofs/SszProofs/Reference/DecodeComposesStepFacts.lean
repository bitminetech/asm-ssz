import SszProofs.Reference.DecodeComposesContainer

/-!
`DecodeComposes`: the images of a variable-size value from its part (a nested or top
value of a list, vector, byte list or bit list), and the part of a nested container.
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes

variable {D : Descriptor}

/-- A variable-size node that is not a container has a 24-byte fixed part: its size
header and its `PartRef`. -/
theorem var_vf24 (hN : MerkleSeq.AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hs : n.sszSize = 0)
    (hk : n.kind = kindByteList ∨ n.kind = kindBitList ∨ n.kind = kindVector ∨ n.kind = kindList) :
    n.valueFixed = 24 := by
  obtain ⟨n', info, hn', hi, hs', _, _, hvf, _⟩ := hN i (MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  have hi' : Builder.info D (D.nodesCount + 1) i = some info := hi
  rw [info_succ D _ i n hn] at hi'
  rw [hvf]
  rcases hk with hk | hk | hk | hk
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hi'
    cases hi'; rfl
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide),
      if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hi'
    cases hi'; rfl
  all_goals
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ChildBuild.kind_ne_basic (k := n.kind) (by omega)
    rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_pos (by omega)] at hi'
    simp only [bind, Option.bind_eq_some_iff] at hi'
    obtain ⟨en, _, x, _, hx⟩ := hi'
    split at hx
    · cases hx
      simp only [Builder.finish] at hs' ⊢
      rw [← hs']
      simp [hs]
    · cases hx; rfl

theorem imgP_of_imgV (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindContainer)
    (hs : n.sszSize = 0) (v : Value) (img : Image) (h : ImgV D i v img) : ImgP D i v (img, 1) := by
  intro G hG
  have hr := EncodeComposes.nodeRec_of hn
  rw [hr, if_pos hk] at hG
  obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
  have hv := h G' (by rw [hr, if_pos hk]; omega)
  simp [partImage, hn, hs, hk, hv, show ¬kindContainer = kindByteList by decide,
    show ¬kindContainer = kindBitList by decide, show ¬kindContainer = kindList by decide,
    show ¬kindContainer = kindVector by decide]

/-- The nested image of a value whose part is `part`. -/
def nestedOf (part : Image) (count : Nat) : Image :=
  let body := (((Image.zeros 24).place 8 (partRefBytes 24 count)).append part).pad8
  body.place 0 (u64Bytes body.size)

theorem nestedOf_size (part : Image) (count : Nat) : (nestedOf part count).size = 24 + roundUp8 part.size := by
  unfold nestedOf
  dsimp only
  rw [place_size _ _ _ (by rw [u64Bytes_size, pad8_size, append_size, place_size _ _ _
      (by rw [partRefBytes_size, zeros_size]; decide), zeros_size]; unfold roundUp8; omega),
    pad8_size, append_size, place_size _ _ _ (by rw [partRefBytes_size, zeros_size]; decide), zeros_size]
  unfold roundUp8; omega

theorem imgV_of_imgP (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind ≠ kindContainer)
    (hs : n.sszSize = 0) (hvf : n.valueFixed = 24) (v : Value) (part : Image) (count : Nat)
    (h : ImgP D i v (part, count)) : ImgV D i v (nestedOf part count) := by
  intro G hG
  have hr := EncodeComposes.nodeRec_of hn
  rw [hr, if_neg hk] at hG
  obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
  have hp := h G' (by rw [hr, if_neg hk]; omega)
  simp [varImage, hn, hs, hk, hp, hvf, nestedOf]

end Ssz.Proofs.Reference.DecodeComposes
