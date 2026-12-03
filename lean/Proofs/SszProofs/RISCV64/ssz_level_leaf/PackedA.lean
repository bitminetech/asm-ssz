import SszProofs.RISCV64.ssz_level_leaf.Tail
import SszProofs.RISCV64.ssz_level_leaf.Copy
import SszProofs.Reference.MerkleWalkBounds2
import SszProofs.Reference.LevelWalk

/-! `ssz_level_leaf` on a packed level: the data facts of the leaf, and the code from the
mode test to the copy loop (0x12f6 to 0x132a). -/

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (packedCopyCount)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_leaf.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The data of a packed leaf. -/
theorem packedFacts (ent : entry m a) (hp : (L m a).mode = Ssz.Layout.modePacked) :
    32 * idx m a < (L m a).b ∧ packedCopyCount (L m a) (idx m a) ≤ 32 ∧
      32 * idx m a + packedCopyCount (L m a) (idx m a) ≤ (L m a).b ∧
      (∀ t, t < packedCopyCount (L m a) (idx m a) →
        (L m a).a + 32 * idx m a + t < 2 ^ 64 ∧
          Ssz.Contract.L0.slotSpan (D m a) m a.node a.slot (ofN ((L m a).a + 32 * idx m a + t))) := by
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hk, _⟩ := ent
  have hN : Ssz.Proofs.Reference.MerkleSeq.AllValid (D m a) := by
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv; exact hN
  obtain ⟨hmo, hco, ha, hb, _⟩ := Ssz.Proofs.Reference.SubtreeContract.walkOf_same m _ _ hL.2
  rw [hmo] at hp
  obtain ⟨hcnt, x, n, hx, hxa, hab, hsp⟩ := Ssz.Proofs.Reference.MerkleWalkBounds.packed_cover (D m a) hN m _ _ hL.1 hp
  have hk' : idx m a < ((L m a).b + 31) / 32 := by rw [hb, ← hcnt, ← hco]; exact hk
  have h1 := Ssz.Proofs.Reference.MerkleWalkBounds.packed_index_lt (L m a) (idx m a) hk'
  have h2 := Ssz.Proofs.Reference.MerkleWalkBounds.packed_copy_le (L m a) (idx m a) hk'
  refine ⟨h1, h2.1, h2.2, fun t ht => ?_⟩
  have lt : (L m a).a + 32 * idx m a + t < 2 ^ 64 := by omega
  refine ⟨lt, hsp _ ?_⟩
  unfold Within; rw [toNat_of lt]; omega

end

end Ssz.RISCV64.ssz_level_leaf
