import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Tail
import SszProofs.ARM64.MerkleRecCopy

/-!
Byte facts of `ssz_subtree_root`: `rootAt` of a COPY32 destination, bytes outside it.
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem rootAt_congr2 {m₁ m₂ : Bytes} {x y : Nat} (h : ∀ i, i < 32 → m₁ (addr (x + i)) = m₂ (addr (y + i))) :
    rootAt m₁ x = rootAt m₂ y := by
  unfold rootAt bytesAt
  congr 2
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  unfold byteAt; rw [h i hi]

theorem rootAt_congr {m₁ m₂ : Bytes} {x : Nat} (h : ∀ i, i < 32 → m₁ (addr (x + i)) = m₂ (addr (x + i))) :
    rootAt m₁ x = rootAt m₂ x := rootAt_congr2 h

/-- The 32 bytes COPY32 writes at `D` are those at `S`. -/
theorem rootAt_copy (M : Arm64.Memory) {S D : Nat} (fS : S + 32 ≤ 2 ^ 64) (fD : D + 32 ≤ 2 ^ 64)
    (ap : Ssz.Layout.Apart D 32 S 32) :
    rootAt (fun p => (copyMem M (BitVec.ofNat 64 S) (BitVec.ofNat 64 D)).read8 p) D =
      rootAt (fun p => M.read8 p) S := by
  apply rootAt_congr2
  intro i hi
  show (copyMem M (BitVec.ofNat 64 S) (BitVec.ofNat 64 D)).read8 (BitVec.ofNat 64 (D + i)) =
    M.read8 (BitVec.ofNat 64 (S + i))
  rw [BitVec.ofNat_add, BitVec.ofNat_add]
  exact copyMem_bytes M _ _ (apart_of fD fS ap) i hi

/-- COPY32 to `D` keeps every byte outside `[D, D + 32)`. -/
theorem copy_out (M : Arm64.Memory) {S D : Nat} (fD : D + 32 ≤ 2 ^ 64) {p : BitVec 64}
    (hp : ¬Ssz.Layout.Within D 32 p) :
    (copyMem M (BitVec.ofNat 64 S) (BitVec.ofNat 64 D)).read8 p = M.read8 p :=
  copyMem_outside M _ _ p (fun h => hp ((within_nat_iff fD p).mp h))

end Ssz.ARM64.ssz_subtree_root.T
