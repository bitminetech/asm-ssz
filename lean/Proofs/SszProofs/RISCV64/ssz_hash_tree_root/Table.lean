import SszProofs.RISCV64.ssz_hash_tree_root.Ctx3
import SszProofs.Reference.ZeroTable

/-! `ssz_hash_tree_root`: the zero table in the image (`Image.zeroTable`) and the read of a word
after a list of stores. `ssz_hash_tree_root` and `ssz_build_proof` use them for the call memory. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (imageSpan)

theorem zt_mem : Image.zeroTable ∈ Image.routines := by simp [Image.routines]

theorem zt_size : Image.zeroTable.image.size = 2080 := by decide +kernel

theorem zt_bytes : Image.zeroTable.image.toList = Ssz.Reference.ZeroTableBytes.bytes := by decide +kernel

theorem zt_off : Image.zeroTable.offset = 0x1c98 := rfl

theorem span_big : 0x1c98 + 2080 ≤ imageSpan := by unfold imageSpan Image.shaOffset; omega

/-- A read after a list of stores, at the address of entry `i`, when no later store
touches it. -/
theorem read64_entry (m : Memory) (L : List (Addr × Addr)) (i : Nat) (hi : i < L.length)
    (apart : ∀ w ∈ L.drop (i + 1), ∀ j < 8, 8 ≤ ((L[i]'hi).1 + BitVec.ofNat 64 j - w.1).toNat) :
    (writes m L).read64 (L[i]'hi).1 = (L[i]'hi).2 := by
  have e : L.take i ++ ((L[i]'hi).1, (L[i]'hi).2) :: L.drop (i + 1) = L := by
    rw [Prod.mk.eta, List.getElem_cons_drop hi, List.take_append_drop]
  have := Ssz.RISCV64.Mem.writes_read64_at m (L.take i) (L.drop (i + 1)) (L[i]'hi).1 (L[i]'hi).2 apart
  rw [e] at this
  exact this

end Ssz.RISCV64.ssz_hash_tree_root
