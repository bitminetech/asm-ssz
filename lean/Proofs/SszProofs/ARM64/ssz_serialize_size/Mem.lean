import SszProofs.ARM64.ssz_serialize_size.Vals

/-!
`ssz_serialize_size` and `ssz_serialize`: the memory at the first BL to `ssz_encode_value`
(`memB`) in flat form (`memF`: nine scratch words, then the three slot words and the cursor
word), its words and its bytes.
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge

set_option maxRecDepth 100000


/-- The nine scratch words of SETUP_CTX. -/
def memS (base : BitVec 64) (s : State) : Arm64.Memory :=
  ((((((((((m0 s).write64 (rS s + BitVec.ofNat 64 96) (rT s + nOff s)).write64 (rS s + BitVec.ofNat 64 104) (rT s + fOff s)).write64
    (rS s + BitVec.ofNat 64 112) 0#64).write64 (rS s + BitVec.ofNat 64 120) 0#64).write64 (rS s + BitVec.ofNat 64 128) (hA s)).write64 (rS s + BitVec.ofNat 64 8)
    ((0x0058#16 : BitVec 16).zeroExtend 64)).write64 (rS s + BitVec.ofNat 64 16) ((0x0018#16 : BitVec 16).zeroExtend 64)).write64
    (rS s + BitVec.ofNat 64 24) ((0x0040#16 : BitVec 16).zeroExtend 64)).write64 (rS s + BitVec.ofNat 64 136) (zA base))

/-- `memB` in flat form. -/
def memF (base : BitVec 64) (s : State) : Arm64.Memory :=
  ((((memS base s).write64 (S0 s + BitVec.ofNat 64 96) (rV s)).write64 (S0 s + BitVec.ofNat 64 104) (rV s)).write64
    (S0 s + BitVec.ofNat 64 112) (formV s)).write64 (S0 s + BitVec.ofNat 64 128) 0#64

theorem memB_eq (base : BitVec 64) (s : State) : memB base s = memF base s := by
  unfold memB memF memS
  rw [cA_add, cA_add, cA_add, cA_add, cA_add, cA_add, hA_add, hA_add, hA_add]

theorem rd_off (M : Arm64.Memory) (A v : BitVec 64) (c d : Nat) (h : c + 8 ≤ d ∨ d + 8 ≤ c) (hc : c < 2 ^ 63)
    (hd : d < 2 ^ 63) : (M.write64 (A + BitVec.ofNat 64 c) v).read64 (A + BitVec.ofNat 64 d) = M.read64 (A + BitVec.ofNat 64 d) :=
  read64_write64_sep _ _ _ _ (sep8_offsets A c d h hc hd)

theorem sep_of_toNat {a b : BitVec 64} (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) : Sep8 a b := by
  unfold Sep8; bv_omega

/-- A word of the nine scratch words, below the slot words. -/
theorem rdF_scr {base : BitVec 64} {s : State}
    (hsep : ∀ j k, 96 ≤ j → j + 8 ≤ 136 → k + 8 ≤ 144 → Sep8 (S0 s + BitVec.ofNat 64 j) (rS s + BitVec.ofNat 64 k)) {k : Nat}
    (hk : k + 8 ≤ 144) : (memF base s).read64 (rS s + BitVec.ofNat 64 k) = (memS base s).read64 (rS s + BitVec.ofNat 64 k) := by
  unfold memF
  rw [read64_write64_sep _ _ _ _ (hsep 128 k (by omega) (by omega) hk),
    read64_write64_sep _ _ _ _ (hsep 112 k (by omega) (by omega) hk),
    read64_write64_sep _ _ _ _ (hsep 104 k (by omega) (by omega) hk),
    read64_write64_sep _ _ _ _ (hsep 96 k (by omega) (by omega) hk)]

section
variable (base : BitVec 64) (s : State)

theorem rdS96 : (memS base s).read64 (rS s + BitVec.ofNat 64 96) = rT s + nOff s := by
  unfold memS; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS104 : (memS base s).read64 (rS s + BitVec.ofNat 64 104) = rT s + fOff s := by
  unfold memS; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS112 : (memS base s).read64 (rS s + BitVec.ofNat 64 112) = 0#64 := by
  unfold memS; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS120 : (memS base s).read64 (rS s + BitVec.ofNat 64 120) = 0#64 := by
  unfold memS; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS128 : (memS base s).read64 (rS s + BitVec.ofNat 64 128) = hA s := by
  unfold memS; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS8 : (memS base s).read64 (rS s + BitVec.ofNat 64 8) = 88#64 := by
  unfold memS; simp (config := { decide := true }) only [rd_off, read64_write64_same] <;> rfl
theorem rdS16 : (memS base s).read64 (rS s + BitVec.ofNat 64 16) = 24#64 := by
  unfold memS; simp (config := { decide := true }) only [rd_off, read64_write64_same] <;> rfl
theorem rdS24 : (memS base s).read64 (rS s + BitVec.ofNat 64 24) = 64#64 := by
  unfold memS; simp (config := { decide := true }) only [rd_off, read64_write64_same] <;> rfl
theorem rdS136 : (memS base s).read64 (rS s + BitVec.ofNat 64 136) = zA base := by
  unfold memS; simp (config := { decide := true }) only [rd_off, read64_write64_same]

theorem rdF128 : (memF base s).read64 (S0 s + BitVec.ofNat 64 128) = 0#64 := by
  unfold memF; rw [read64_write64_same]
theorem rdF112 : (memF base s).read64 (S0 s + BitVec.ofNat 64 112) = formV s := by
  unfold memF; rw [rd_off _ _ _ 128 112 (by omega) (by omega) (by omega), read64_write64_same]
theorem rdF104 : (memF base s).read64 (S0 s + BitVec.ofNat 64 104) = rV s := by
  unfold memF
  rw [rd_off _ _ _ 128 104 (by omega) (by omega) (by omega), rd_off _ _ _ 112 104 (by omega) (by omega) (by omega),
    read64_write64_same]
theorem rdF96 : (memF base s).read64 (S0 s + BitVec.ofNat 64 96) = rV s := by
  unfold memF
  rw [rd_off _ _ _ 128 96 (by omega) (by omega) (by omega), rd_off _ _ _ 112 96 (by omega) (by omega) (by omega),
    rd_off _ _ _ 104 96 (by omega) (by omega) (by omega), read64_write64_same]

/-- A byte outside the thirteen words is the byte after ENTER. -/
theorem rdF_byte {p : BitVec 64}
    (hn : ∀ c, 8 ≤ c → c + 8 ≤ 144 → ¬Within (rS s + BitVec.ofNat 64 c) 8 p)
    (hs : ∀ j, 96 ≤ j → j + 8 ≤ 136 → ¬Within (S0 s + BitVec.ofNat 64 j) 8 p) :
    (memF base s).read8 p = (m0 s).read8 p := by
  unfold memF memS
  rw [read8_write64_out _ _ _ _ (hs 128 (by omega) (by omega)), read8_write64_out _ _ _ _ (hs 112 (by omega) (by omega)), read8_write64_out _ _ _ _ (hs 104 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hs 96 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 136 (by omega) (by omega)), read8_write64_out _ _ _ _ (hn 24 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 16 (by omega) (by omega)), read8_write64_out _ _ _ _ (hn 8 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 128 (by omega) (by omega)), read8_write64_out _ _ _ _ (hn 120 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 112 (by omega) (by omega)), read8_write64_out _ _ _ _ (hn 104 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 96 (by omega) (by omega))]

end

end Ssz.ARM64.ssz_serialize_size
