import SszProofs.RISCV64.ssz_encode_value.Fields
import SszProofs.RISCV64.ssz_encode_value.Delim
import SszProofs.Reference.MerkleWalkBits

/-! Reference facts for label 30 (a part) and the fixed leaf: the body and result of the
walk, the bytes read, the alignment of the `PartRef`, and the bound on a `BitList` count. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.Baseline (Memory)
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.Contract.L0
open Ssz.Proofs.Reference.CallSite.EncodeChild

set_option maxHeartbeats 4000000

section
variable {C : Call} (href : entry C.m C.a)
include href

/-- A part: what the call does and its whole result. -/
theorem part_walk {r b : Nat}
    (hp : PartAt (slotRef C.m C.a) (nodeRec (D C.m C.a) (nodeIndex C.m C.a)) r b) :
    encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) =
        partBody C.m (nodeRec (D C.m C.a) (nodeIndex C.m C.a)) r b ∧
      Wfin C = encPart (D C.m C.a) C.m (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a)))
        (nodeRec (D C.m C.a) (nodeIndex C.m C.a)) r b .empty := by
  rcases hp with ⟨hf, hk, rfl, rfl⟩ | ⟨hf, hs, rfl, rfl⟩
  · exact ⟨by unfold encBody; simp [hf, hk], by unfold Wfin encStep; simp [hf, hk]⟩
  · exact ⟨by unfold encBody; simp [hf, hs], by unfold Wfin encStep; simp [hf, hs]⟩

/-- The `PartRef` of a part is 8-aligned. -/
theorem part_al {r b : Nat}
    (hp : PartAt (slotRef C.m C.a) (nodeRec (D C.m C.a) (nodeIndex C.m C.a)) r b) : r % 8 = 0 := by
  obtain ⟨-, hsv, -⟩ := entry_parts href
  obtain ⟨hi, -, hal, -⟩ := hsv
  obtain ⟨n, hn⟩ := Ssz.Proofs.Reference.MerkleLinks.node_some _ _ hi
  have hrec := Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hn
  unfold SlotAligned at hal
  simp only [hn, Option.getD_some] at hal
  rcases hp with ⟨hf, hk, rfl, rfl⟩ | ⟨hf, hs, rfl, rfl⟩
  · rw [if_neg (fun h => hf h.1)] at hal; omega
  · rw [if_neg (fun h => h.2 (by rw [← hrec]; exact hs))] at hal; exact hal.1

/-- The bit count of a `BitList` part fits with 7 more below 2^64. -/
theorem bit_count {r b : Nat}
    (hp : PartAt (slotRef C.m C.a) (nodeRec (D C.m C.a) (nodeIndex C.m C.a)) r b)
    (hk : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindBitList) : partCount C.m r + 7 < 2 ^ 64 := by
  obtain ⟨hv, hsv, -⟩ := entry_parts href
  have hN : Ssz.Proofs.Reference.MerkleSeq.AllValid (D C.m C.a) := hv.2.2.2.2.2.2.2.2.1
  have hfits : (D C.m C.a).BitLengthFits := hv.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨n, hn⟩ : ∃ n, (D C.m C.a).node? (nodeIndex C.m C.a) = some n :=
    Ssz.Proofs.Reference.MerkleLinks.node_some _ _ hsv.1
  have hrec : nodeRec (D C.m C.a) (nodeIndex C.m C.a) = n := Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hn
  rw [hrec] at hp hk
  have h1 := Ssz.Proofs.Reference.MerkleWalkBounds.bitList_level_le _ hN C.m _ _ hsv n hn hk
  rw [part_level hn hp, Ssz.Proofs.Reference.MerkleWalkBounds.partLevel_bitList_length _ _ _ _ _ n hn hk] at h1
  have h2 := hfits _ n hn (Or.inr hk)
  omega

/-- A fixed-size leaf in place: its result and the bytes it reads. -/
theorem leaf_facts (hf : (slotRef C.m C.a).form = formPlace)
    (hs : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize ≠ 0)
    (hk : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind ≠ kindContainer)
    (hv : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind ≠ kindVector) :
    Wfin C = .empty ++ bytesAt C.m (slotRef C.m C.a).p (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize ∧
      InSpan (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) (slotRef C.m C.a).p
        (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize := by
  refine ⟨by unfold Wfin encStep; simp [hf, hs, hk, hv], ?_⟩
  obtain ⟨hdv, hsv, -⟩ := entry_parts href
  have hN : Ssz.Proofs.Reference.MerkleSeq.AllValid (D C.m C.a) := hdv.2.2.2.2.2.2.2.2.1
  obtain ⟨n, hn⟩ : ∃ n, (D C.m C.a).node? (nodeIndex C.m C.a) = some n :=
    Ssz.Proofs.Reference.MerkleLinks.node_some _ _ hsv.1
  have hrec : nodeRec (D C.m C.a) (nodeIndex C.m C.a) = n := Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hn
  rw [hrec] at hs hk hv ⊢
  have hV : valueLevel (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) =
      packedLevel (EthLib.Serialization.Ssz.depthFor n.chunks) (slotRef C.m C.a).p n.sszSize 0 0 := by
    unfold valueLevel; simp [hn, hf, hs, hk, hv]
  have := (packed_in hN hsv (by rw [hV]; rfl)).2
  rw [hV] at this
  exact this

end

end Ssz.RISCV64.ssz_encode_value
