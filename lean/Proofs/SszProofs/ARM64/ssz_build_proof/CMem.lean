import SszProofs.ARM64.ssz_build_proof.Setup
import SszProofs.ARM64.ssz_hash_tree_root.Mem

/-!
`ssz_build_proof`: the memory at label 30 of pass 0 (`memC`) in flat form (`memCf`): the
nine SETUP_CTX words at `scratch + k` and the pass word at SP + 152; its words and bytes.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_hash_tree_root (cA_add hA_add rd_off sep_of_toNat)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The nine scratch words of SETUP_CTX. -/
def memSf (base : BitVec 64) (s : State) : Arm64.Memory :=
  ((((((((((m0 s).write64 (rS s + BitVec.ofNat 64 96) (rT s + nOff s)).write64 (rS s + BitVec.ofNat 64 104)
    (rT s + fOff s)).write64 (rS s + BitVec.ofNat 64 112) 0#64).write64 (rS s + BitVec.ofNat 64 120) 0#64).write64
    (rS s + BitVec.ofNat 64 128) (hA s)).write64 (rS s + BitVec.ofNat 64 8)
    ((0x0058#16 : BitVec 16).zeroExtend 64)).write64 (rS s + BitVec.ofNat 64 16)
    ((0x0018#16 : BitVec 16).zeroExtend 64)).write64 (rS s + BitVec.ofNat 64 24)
    ((0x0040#16 : BitVec 16).zeroExtend 64)).write64 (rS s + BitVec.ofNat 64 136) (zA base))

/-- `memC` in flat form. -/
def memCf (base : BitVec 64) (s : State) : Arm64.Memory :=
  (memSf base s).write64 (S0 s + BitVec.ofNat 64 152) 0#64

theorem memC_eq (base : BitVec 64) (s : State) : memC base s = memCf base s := by
  unfold memC memCf memS memSf
  rw [cA_add, cA_add, cA_add, cA_add, cA_add, cA_add, hA_add, hA_add, hA_add]

/-- A scratch word under the pass word. -/
theorem rdC_scr {base : BitVec 64} {s : State} {k : Nat}
    (hsep : Sep8 (S0 s + BitVec.ofNat 64 152) (rS s + BitVec.ofNat 64 k)) :
    (memCf base s).read64 (rS s + BitVec.ofNat 64 k) = (memSf base s).read64 (rS s + BitVec.ofNat 64 k) := by
  unfold memCf
  rw [read64_write64_sep _ _ _ _ hsep]

section
variable (base : BitVec 64) (s : State)

theorem rdS96 : (memSf base s).read64 (rS s + BitVec.ofNat 64 96) = rT s + nOff s := by
  unfold memSf; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS104 : (memSf base s).read64 (rS s + BitVec.ofNat 64 104) = rT s + fOff s := by
  unfold memSf; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS112 : (memSf base s).read64 (rS s + BitVec.ofNat 64 112) = 0#64 := by
  unfold memSf; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS120 : (memSf base s).read64 (rS s + BitVec.ofNat 64 120) = 0#64 := by
  unfold memSf; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS128 : (memSf base s).read64 (rS s + BitVec.ofNat 64 128) = hA s := by
  unfold memSf; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS8 : (memSf base s).read64 (rS s + BitVec.ofNat 64 8) = 88#64 := by
  unfold memSf; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS16 : (memSf base s).read64 (rS s + BitVec.ofNat 64 16) = 24#64 := by
  unfold memSf; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS24 : (memSf base s).read64 (rS s + BitVec.ofNat 64 24) = 64#64 := by
  unfold memSf; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS136 : (memSf base s).read64 (rS s + BitVec.ofNat 64 136) = zA base := by
  unfold memSf; simp (config := { decide := true }) only [rd_off, read64_write64_same]

theorem rdC152 : (memCf base s).read64 (S0 s + BitVec.ofNat 64 152) = 0#64 := by
  unfold memCf; rw [read64_write64_same]

/-- A byte outside the ten words is the byte after ENTER. -/
theorem rdC_byte {p : BitVec 64}
    (hn : ∀ c, 8 ≤ c → c + 8 ≤ 144 → ¬Within (rS s + BitVec.ofNat 64 c) 8 p)
    (hs : ¬Within (S0 s + BitVec.ofNat 64 152) 8 p) :
    (memCf base s).read8 p = (m0 s).read8 p := by
  unfold memCf memSf
  rw [read8_write64_out _ _ _ _ hs,
    read8_write64_out _ _ _ _ (hn 136 (by omega) (by omega)), read8_write64_out _ _ _ _ (hn 24 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 16 (by omega) (by omega)), read8_write64_out _ _ _ _ (hn 8 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 128 (by omega) (by omega)), read8_write64_out _ _ _ _ (hn 120 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 112 (by omega) (by omega)), read8_write64_out _ _ _ _ (hn 104 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 96 (by omega) (by omega))]

end

end Ssz.ARM64.ssz_build_proof
