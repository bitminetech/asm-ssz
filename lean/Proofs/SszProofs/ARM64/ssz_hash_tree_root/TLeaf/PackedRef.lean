import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TLeaf.Tail
import SszProofs.ARM64.ssz_hash_tree_root.TLeaf.Packed
import SszProofs.ARM64.MerkleRecBytes
import SszProofs.Reference.MerkleWalkBounds2
import SszProofs.Reference.SubtreeContract
import SszProofs.Reference.LevelWalk

/-!
Facts of a packed leaf: the source bytes of the copy (inside the value's bytes, below
2^64), the copy count and source address as the code computes them, and the bytes of
`out` after the zeroing and the copy.
-/

namespace Ssz.ARM64.ssz_level_leaf.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Contract.LevelLeaf
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags flags_c)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The source bytes of the copy of a packed leaf: inside the value's bytes, below 2^64;
and `32 × index` is below the data length. -/
theorem copy_src (m : Bytes) (a : Args) (he : entry m a) (hp : (L m a).mode = modePacked) :
    32 * idx m a < (L m a).b ∧ ∀ t < packedCopyCount (L m a) (idx m a),
      (L m a).a + 32 * idx m a + t < 2 ^ 64 ∧
      slotSpan (D m a) m a.node a.slot (addr ((L m a).a + 32 * idx m a + t)) := by
  have nw := Ssz.Proofs.Reference.MerkleWalkBounds.LevelLeaf.copy_nowrap m a he hp
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hk, _⟩ := he
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  obtain ⟨hmo, hco, ha, hb, _⟩ := Ssz.Proofs.Reference.SubtreeContract.walkOf_same m _ _ hL.2
  rw [hmo] at hp
  obtain ⟨hcnt, x, n, hx, hxa, hab, hsp⟩ :=
    Ssz.Proofs.Reference.MerkleWalkBounds.packed_cover (D m a) hN m _ _ hL.1 hp
  have hk' : idx m a < ((L m a).b + 31) / 32 := by rw [hb, ← hcnt, ← hco]; exact hk
  refine ⟨by omega, fun t ht => ⟨(nw t ht).2, hsp _ ?_⟩⟩
  have := (nw t ht).2
  have := (nw t ht).1
  rw [← ha] at hxa; rw [← ha, ← hb] at hab
  unfold Ssz.Layout.Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem cnt_le (L : Level) (i : Nat) : packedCopyCount L i ≤ 32 := by
  unfold packedCopyCount; split <;> omega

/-- The copy count of the code. -/
theorem cnt_eq (Bn In : Nat) (hB : Bn < 2 ^ 64) (hI : 32 * In < Bn) :
    cnt (BitVec.ofNat 64 Bn) (BitVec.ofNat 64 In) =
      BitVec.ofNat 64 (if Bn - 32 * In < 32 then Bn - 32 * In else 32) := by
  have sh : BitVec.ofNat 64 In <<< 5 = BitVec.ofNat 64 (32 * In) := by
    apply BitVec.eq_of_toNat_eq
    have p5 : (2 : Nat) ^ 5 = 32 := rfl
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, p5]
    omega
  have sb : BitVec.ofNat 64 Bn - BitVec.ofNat 64 (32 * In) = BitVec.ofNat 64 (Bn - 32 * In) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  unfold cnt
  rw [sh, sb, flags_c]
  have h32 : ((0x20#16).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 32 := rfl
  rw [h32, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases h : Bn - 32 * In < 32
  · rw [if_pos h, if_pos (by simp; omega)]
  · rw [if_neg h, if_neg (by simp; omega)]

theorem src_eq (An In : Nat) (hI : 32 * In < 2 ^ 64) :
    BitVec.ofNat 64 An + BitVec.ofNat 64 In <<< 5 = BitVec.ofNat 64 (An + 32 * In) := by
  have sh : BitVec.ofNat 64 In <<< 5 = BitVec.ofNat 64 (32 * In) := by
    apply BitVec.eq_of_toNat_eq
    have p5 : (2 : Nat) ^ 5 = 32 := rfl
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, p5]
    omega
  rw [sh, ← BitVec.ofNat_add]

/-- The zeroed `out`, outside its 32 bytes. -/
theorem zeroMem_out (M : Arm64.Memory) (O q : BitVec 64) (h : ¬Within O 32 q) : (zeroMem M O).read8 q = M.read8 q := by
  have w : ∀ c : Nat, c + 8 ≤ 32 → ¬Within (O + BitVec.ofNat 64 c) 8 q := fun c hc hw => h (by
    unfold Within at hw ⊢
    have e : q - O = (q - (O + BitVec.ofNat 64 c)) + BitVec.ofNat 64 c := by bv_omega
    rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    omega)
  have e0 : O + 0#64 = O + BitVec.ofNat 64 0 := rfl
  have e8 : O + 0#64 + 8#64 = O + BitVec.ofNat 64 8 := by bv_omega
  have e16 : O + 16#64 = O + BitVec.ofNat 64 16 := rfl
  have e24 : O + 16#64 + 8#64 = O + BitVec.ofNat 64 24 := by bv_omega
  unfold zeroMem
  rw [e0, e8, e16, e24, read8_write64_out _ _ _ _ (w 24 (by omega)), read8_write64_out _ _ _ _ (w 16 (by omega)),
    read8_write64_out _ _ _ _ (w 8 (by omega)), read8_write64_out _ _ _ _ (w 0 (by omega))]

/-- The zeroed `out`, inside its 32 bytes. -/
theorem zeroMem_in (M : Arm64.Memory) (O : BitVec 64) (t : Nat) (ht : t < 32) :
    (⟨(zeroMem M O).read8 (O + BitVec.ofNat 64 t)⟩ : UInt8) = 0 := by
  have e0 : O + 0#64 = O := BitVec.add_zero _
  have e8 : O + 0#64 + 8#64 = O + 8#64 := by bv_omega
  have e24 : O + 16#64 + 8#64 = O + 24#64 := by bv_omega
  have z : (0#64 : BitVec 64) = BitVec.ofNat 64 0 := rfl
  unfold zeroMem
  rw [e8, e0, e24]
  exact (mixin_byte M O 0 t (by decide) ht).trans (by split <;> simp)

end Ssz.ARM64.ssz_level_leaf.T
