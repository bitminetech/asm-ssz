import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TRoot.Post
import SszProofs.ARM64.MerkleRecBytes

/-!
`ssz_level_root` at the BL to `ssz_hash_pair` (1176): the memory there meets
`CallSite.MixSetup`. The run before it wrote only stack bytes and the callee's
bytes, so the `Ctx`, the `sha` header and `out` are as the subtree call left them.
-/

namespace Ssz.ARM64.ssz_level_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame Ssz.Reference
  Ssz.Contract.L0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem rootAt_congr {m₁ m₂ : Bytes} {x : Nat} (h : ∀ i, i < 32 → m₁ (addr (x + i)) = m₂ (addr (x + i))) :
    rootAt m₁ x = rootAt m₂ x := by
  unfold rootAt bytesAt
  congr 2
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  unfold byteAt; rw [h i hi]

/-- The 32 length bytes at `x`, written by the run as one doubleword and three zero doublewords. -/
theorem rootAt_mixin (M : Arm64.Memory) (x : BitVec 64) (len : Nat) (hlen : len < 2 ^ 64) :
    rootAt (fun p => ((((M.write64 x (BitVec.ofNat 64 len)).write64 (x + 8#64) 0#64).write64 (x + 16#64) 0#64).write64
      (x + 24#64) 0#64).read8 p) x.toNat = mixinBytes len := by
  unfold rootAt bytesAt mixinBytes
  congr 2
  apply List.map_congr_left
  intro t ht
  simp only [List.mem_range] at ht
  unfold byteAt
  have e : addr (x.toNat + t) = x + BitVec.ofNat 64 t := by
    unfold addr; rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]
  exact mixin_byte M x len t hlen ht

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args}

/-- The `Ctx` bytes and the `sha` header are never written. -/
theorem shared_notW (he : LevelRoot.entry m a) {p : Crypto.Baseline.Address}
    (hp : Ssz.Layout.Within a.ctx 64 p ∨ Ssz.Layout.Within (ctxSha m a.ctx) 24 p) : ¬LevelRoot.writable m a p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hW, hO, hL, _, _, _, hcs, _, _, _⟩ := id he
  obtain ⟨_, hWc, hWs, _⟩ := hW
  obtain ⟨_, hOc, hOs, _⟩ := hO
  obtain ⟨_, hLc, hLs, _⟩ := hL
  intro hw
  unfold Ssz.Layout.Apart at hWc hWs hOc hOs hLc hLs hcs
  unfold levelSize at hLc hLs
  rcases hw with hw | hw | hw | hw <;> rcases hp with hp | hp <;>
    unfold Ssz.Layout.Within at hp <;>
    first
    | (unfold Ssz.Layout.Within at hw; omega)
    | (unfold walkBytes Ssz.Layout.Within at hw; omega)
    | (unfold shaInput Ssz.Layout.Within at hw; omega)

end

end Ssz.ARM64.ssz_level_root.T
