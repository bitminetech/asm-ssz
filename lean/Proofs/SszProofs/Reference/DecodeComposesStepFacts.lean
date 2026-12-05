import SszProofs.Reference.DecodeComposesContainer
import SszProofs.Reference.EncodeComposesSize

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
    n.valueFixed = 24 :=
  Ssz.Proofs.Reference.EncodeComposes.var_vf24 hN i n hn hs hk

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
