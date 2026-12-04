import SszProofs.X86_64.ssz_hash_tree_root.Pre2
import SszProofs.Reference.ZeroTable

/-! The zero hash table inside the loaded text is the table of zero roots: the image's
table bytes equal `ZeroTableBytes.bytes` by one kernel comparison, and every memory that
keeps the code bytes holds them at `link.base + zeroHashesOffset`. -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout
open Ssz.X86_64.ssz_level_root (nv)

theorem zero_bytes : zeroHashes.toList = Ssz.Reference.ZeroTableBytes.bytes := by decide +kernel

theorem zero_size : zeroHashes.size = 2080 := by decide +kernel

theorem zero_end : zeroHashesOffset + 2080 = textSize := by decide

/-- A memory that holds the loaded table bytes holds the zero roots. -/
theorem zero_table (link : Link) (valid : link.Valid) (M0 : Mem) (ld : ZeroLoaded link M0) (M : Bytes)
    (hc : ∀ j < 2080, M (nv (link.base.toNat + zeroHashesOffset + j)) =
      M0.read (link.base + BitVec.ofNat 64 (zeroHashesOffset + j))) :
    ZeroTable M (link.base.toNat + zeroHashesOffset) := by
  have t := valid.text
  have ze := zero_end
  apply Ssz.Proofs.Reference.ZeroTable.zeroTable_of_bytes M _ zeroHashes.toList zero_bytes
  · unfold Fits; omega
  · intro i hi
    have hs : i < zeroHashes.size := by rw [zero_size]; exact hi
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hs]
    simp only [Option.map_some, Option.some.injEq]
    have := ld i hs
    show _ = M (nv (link.base.toNat + zeroHashesOffset + i))
    rw [hc i hi, this, getElem!_pos zeroHashes i hs]

end Ssz.X86_64.ssz_hash_tree_root
