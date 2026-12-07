import SszProofs.ARM64.ssz_deserialize_size.Vals

/-!
`ssz_deserialize_size`: the memory at the CBZ (`memB`) in flat form (`memF`: ten scratch
words, then four frame words), the memories at the two BLs (`memP` for a fixed-size root:
the slot form 0 and `cursor.next`; `memV` for a variable-size root: the slot form 2), and
their words and bytes.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge

set_option maxRecDepth 100000

/-- The ten scratch words of SETUP_CTX and DE_TOP (`ctx.end` twice). -/
def memS (base : BitVec 64) (s : State) : Arm64.Memory :=
  ((((((((((m0 s).write64 (rS s + BitVec.ofNat 64 96) (rT s + nOff s)).write64 (rS s + BitVec.ofNat 64 104)
    (rT s + fOff s)).write64 (rS s + BitVec.ofNat 64 112) 0#64).write64 (rS s + BitVec.ofNat 64 120) 0#64).write64
    (rS s + BitVec.ofNat 64 128) (hA s)).write64 (rS s + BitVec.ofNat 64 8)
    ((0x0058#16 : BitVec 16).zeroExtend 64)).write64 (rS s + BitVec.ofNat 64 16)
    ((0x0018#16 : BitVec 16).zeroExtend 64)).write64 (rS s + BitVec.ofNat 64 24)
    ((0x0040#16 : BitVec 16).zeroExtend 64)).write64 (rS s + BitVec.ofNat 64 136) (zA base)).write64
    (rS s + BitVec.ofNat 64 120) (stA s + cnt s)

/-- `memB` in flat form. -/
def memF (base : BitVec 64) (s : State) : Arm64.Memory :=
  ((((memS base s).write64 (S0 s + BitVec.ofNat 64 128) (stA s)).write64 (S0 s + BitVec.ofNat 64 96) z0).write64
    (S0 s + BitVec.ofNat 64 104) z0).write64 (S0 s + BitVec.ofNat 64 120) (cnt s)

/-- The root node's `mem_size` word. -/
abbrev msW (s : State) : BitVec 64 := (m0 s).read64 (nodeA s + 32#64)
/-- The value of SSZ_FORM_TOP in X13. -/
abbrev topW : BitVec 64 := (0x0002#16 : BitVec 16).zeroExtend 64

/-- The memory at the BL of a fixed-size root (7528). -/
def memP (base : BitVec 64) (s : State) : Arm64.Memory :=
  ((memF base s).write64 (S0 s + BitVec.ofNat 64 112) 0#64).write64 (S0 s + BitVec.ofNat 64 136) (z0 + msW s)

/-- The memory at the BL of a variable-size root (7568). -/
def memV (base : BitVec 64) (s : State) : Arm64.Memory :=
  (memF base s).write64 (S0 s + BitVec.ofNat 64 112) topW

theorem memB_eq (base : BitVec 64) (s : State) : memB base s = memF base s := by
  unfold memB memA memF memS
  simp only [cA_add, hA_add]

theorem rd_off (M : Arm64.Memory) (A v : BitVec 64) (c d : Nat) (h : c + 8 ≤ d ∨ d + 8 ≤ c) (hc : c < 2 ^ 63)
    (hd : d < 2 ^ 63) : (M.write64 (A + BitVec.ofNat 64 c) v).read64 (A + BitVec.ofNat 64 d) = M.read64 (A + BitVec.ofNat 64 d) :=
  read64_write64_sep _ _ _ _ (sep8_offsets A c d h hc hd)

theorem sep_of_toNat {a b : BitVec 64} (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) : Sep8 a b := by
  unfold Sep8; bv_omega

/-- A scratch word through the frame words. -/
theorem rdF_scr {base : BitVec 64} {s : State}
    (hsep : ∀ j k, 96 ≤ j → j + 8 ≤ 144 → k + 8 ≤ 144 → Sep8 (S0 s + BitVec.ofNat 64 j) (rS s + BitVec.ofNat 64 k))
    {k : Nat} (hk : k + 8 ≤ 144) :
    (memF base s).read64 (rS s + BitVec.ofNat 64 k) = (memS base s).read64 (rS s + BitVec.ofNat 64 k) := by
  unfold memF
  rw [read64_write64_sep _ _ _ _ (hsep 120 k (by omega) (by omega) hk),
    read64_write64_sep _ _ _ _ (hsep 104 k (by omega) (by omega) hk),
    read64_write64_sep _ _ _ _ (hsep 96 k (by omega) (by omega) hk),
    read64_write64_sep _ _ _ _ (hsep 128 k (by omega) (by omega) hk)]

section
variable (base : BitVec 64) (s : State)

theorem rdS96 : (memS base s).read64 (rS s + BitVec.ofNat 64 96) = rT s + nOff s := by
  unfold memS; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS104 : (memS base s).read64 (rS s + BitVec.ofNat 64 104) = rT s + fOff s := by
  unfold memS; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS112 : (memS base s).read64 (rS s + BitVec.ofNat 64 112) = 0#64 := by
  unfold memS; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdS120 : (memS base s).read64 (rS s + BitVec.ofNat 64 120) = stA s + cnt s := by
  unfold memS; rw [read64_write64_same]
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

theorem rdF120 : (memF base s).read64 (S0 s + BitVec.ofNat 64 120) = cnt s := by
  unfold memF; rw [read64_write64_same]
theorem rdF104 : (memF base s).read64 (S0 s + BitVec.ofNat 64 104) = z0 := by
  unfold memF; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdF96 : (memF base s).read64 (S0 s + BitVec.ofNat 64 96) = z0 := by
  unfold memF; simp (config := { decide := true }) only [rd_off, read64_write64_same]
theorem rdF128 : (memF base s).read64 (S0 s + BitVec.ofNat 64 128) = stA s := by
  unfold memF; simp (config := { decide := true }) only [rd_off, read64_write64_same]

/-- A frame word at the fixed-size BL. -/
theorem rdP (k : Nat) (hk : k = 96 ∨ k = 104 ∨ k = 120 ∨ k = 128) :
    (memP base s).read64 (S0 s + BitVec.ofNat 64 k) = (memF base s).read64 (S0 s + BitVec.ofNat 64 k) := by
  unfold memP
  rw [rd_off _ _ _ 136 k (by omega) (by omega) (by omega), rd_off _ _ _ 112 k (by omega) (by omega) (by omega)]
theorem rdP112 : (memP base s).read64 (S0 s + BitVec.ofNat 64 112) = 0#64 := by
  unfold memP; rw [rd_off _ _ _ 136 112 (by omega) (by omega) (by omega), read64_write64_same]
theorem rdP136 : (memP base s).read64 (S0 s + BitVec.ofNat 64 136) = z0 + msW s := by
  unfold memP; rw [read64_write64_same]

/-- A frame word at the variable-size BL. -/
theorem rdV (k : Nat) (hk : k = 96 ∨ k = 104 ∨ k = 120 ∨ k = 128) :
    (memV base s).read64 (S0 s + BitVec.ofNat 64 k) = (memF base s).read64 (S0 s + BitVec.ofNat 64 k) := by
  unfold memV
  rw [rd_off _ _ _ 112 k (by omega) (by omega) (by omega)]
theorem rdV112 : (memV base s).read64 (S0 s + BitVec.ofNat 64 112) = topW := by
  unfold memV; rw [read64_write64_same]

/-- A byte outside the scratch words and the frame words is the byte after ENTER. -/
theorem rdF_byte {p : BitVec 64}
    (hn : ∀ c, 8 ≤ c → c + 8 ≤ 144 → ¬Within (rS s + BitVec.ofNat 64 c) 8 p)
    (hs : ∀ j, 96 ≤ j → j + 8 ≤ 144 → ¬Within (S0 s + BitVec.ofNat 64 j) 8 p) :
    (memF base s).read8 p = (m0 s).read8 p := by
  unfold memF memS
  rw [read8_write64_out _ _ _ _ (hs 120 (by omega) (by omega)), read8_write64_out _ _ _ _ (hs 104 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hs 96 (by omega) (by omega)), read8_write64_out _ _ _ _ (hs 128 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 120 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 136 (by omega) (by omega)), read8_write64_out _ _ _ _ (hn 24 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 16 (by omega) (by omega)), read8_write64_out _ _ _ _ (hn 8 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 128 (by omega) (by omega)), read8_write64_out _ _ _ _ (hn 120 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 112 (by omega) (by omega)), read8_write64_out _ _ _ _ (hn 104 (by omega) (by omega)),
    read8_write64_out _ _ _ _ (hn 96 (by omega) (by omega))]

theorem rdP_byte {p : BitVec 64} (hs : ∀ j, 96 ≤ j → j + 8 ≤ 144 → ¬Within (S0 s + BitVec.ofNat 64 j) 8 p) :
    (memP base s).read8 p = (memF base s).read8 p := by
  unfold memP
  rw [read8_write64_out _ _ _ _ (hs 136 (by omega) (by omega)), read8_write64_out _ _ _ _ (hs 112 (by omega) (by omega))]

theorem rdV_byte {p : BitVec 64} (hs : ∀ j, 96 ≤ j → j + 8 ≤ 144 → ¬Within (S0 s + BitVec.ofNat 64 j) 8 p) :
    (memV base s).read8 p = (memF base s).read8 p := by
  unfold memV
  rw [read8_write64_out _ _ _ _ (hs 112 (by omega) (by omega))]

end

end Ssz.ARM64.ssz_deserialize_size
