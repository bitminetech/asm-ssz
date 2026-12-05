import SszProofs.ARM64.ssz_hash_pair.Body
import SszProofs.ARM64.ShaCall
import Proofs.ARM64.ImportedMemoryLocality

/-!
Lemmas for the whole call of `ssz_hash_pair` on ARM64 under the imported model: ENTER,
both copies, the call of the linked `crypto_sha256` through its checked
theorem, `mov x0, #0` and LEAVE.

`hash_pair_run` proves, from the machine entry conditions `Entry`:
- termination at the caller's return address within 29 + 8512 steps,
- status 0 in X0, SP and X19 to X30 as at entry (AAPCS64, X29 chain),
- `out` holds SHA-256 of the 64 bytes `left || right` read at entry, with
  asm-crypto's reference `Crypto.Reference.sha256`,
- no other byte changes outside the frame record, the callee's stack, `out`
  and the 64 input bytes of the `sha` ByteList.
-/

namespace Ssz.ARM64.ssz_hash_pair

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Crypto.Baseline

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem before_not_within (a : BitVec 64) (c j n : Nat) (hj : j < c) (hc : c < 2 ^ 63) (hn : n ≤ 2 ^ 63) :
    ¬Within (a + BitVec.ofNat 64 c) n (a + BitVec.ofNat 64 j) := by
  unfold Within
  rw [bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    show 2 ^ 64 - c + j = 2 ^ 64 - (c - j) by omega, Nat.mod_eq_of_lt (by omega)]
  omega

theorem e24 (buf : BitVec 64) : buf + 24#64 = buf + BitVec.ofNat 64 24 := rfl
theorem e56 (buf : BitVec 64) : buf + 24#64 + 32#64 = buf + BitVec.ofNat 64 56 := by
  rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
    add_lit]

/-- The `sha` ByteList header is not changed by ENTER or the copies. -/
theorem header_read {base sha : BitVec 64} {s : State} {buf : BitVec 64} (e : Entry base sha s buf)
    (c : Nat) (hc : c + 8 ≤ 24) : (bodyMem s buf).read64 (buf + BitVec.ofNat 64 c) = s.mem.read64 (buf + BitVec.ofNat 64 c) := by
  apply read64_congr
  intro k hk
  rw [add_lit, bodyMem, copyMem_outside _ _ _ _ (by rw [e56]; exact before_not_within buf 56 (c + k) 32 (by omega) (by omega) (by omega)),
    copyMem_outside _ _ _ _ (by rw [e24]; exact before_not_within buf 24 (c + k) 32 (by omega) (by omega) (by omega)),
    enter_outside _ _ _ _ (not_within_of_apart e.bufFrame (within_offset buf (c + k) 88 (by omega) (by omega)))]

theorem byteArray_get (f : Fin 64 → UInt8) (i : Fin 64) : (⟨Array.ofFn f⟩ : ByteArray).get! i.val = f i := by
  simp [ByteArray.get!]

/-- The 64 bytes that `crypto_sha256` hashes are `left || right` at entry. -/
theorem message_bytes {base sha : BitVec 64} {s : State} {buf : BitVec 64} (e : Entry base sha s buf) (i : Fin 64) :
    (bodyMem s buf).read8 (buf + BitVec.ofNat 64 (24 + i.val)) =
      ((pairMessage s.mem (s.readReg64 (x 1)) (s.readReg64 (x 2))).bytes.get! i.val).toBitVec := by
  rw [pairMessage, byteArray_get]
  simp only [UInt8.toBitVec_ofBitVec]
  have hi := i.isLt
  by_cases h : i.val < 32
  · rw [if_pos h, bodyMem, copyMem_outside _ _ _ _ (by rw [e56]; exact before_not_within buf 56 (24 + i.val) 32 (by omega) (by omega) (by omega)),
      ← add_lit, ← e24, copyMem_bytes _ _ _ (apart_mono e.leftData (by omega) le_rfl) _ h,
      enter_outside _ _ _ _ (not_within_of_apart e.leftFrame (within_offset _ _ 32 h (by omega)))]
  · rw [if_neg h, bodyMem]
    obtain ⟨j, hj⟩ : ∃ j, i.val = 32 + j := ⟨i.val - 32, by omega⟩
    rw [hj, show 24 + (32 + j) = 56 + j by omega, ← add_lit, ← e56,
      copyMem_bytes _ _ _ ?_ _ (by omega), show 32 + j - 32 = j by omega,
      copyMem_outside _ _ _ _ (not_within_of_apart (apart_mono e.rightData (by omega) le_rfl)
        (within_offset _ _ 32 (by omega) (by omega))),
      enter_outside _ _ _ _ (not_within_of_apart e.rightFrame (within_offset _ _ 32 (by omega) (by omega)))]
    intro p ⟨h1, h2⟩
    apply e.rightData p
    refine ⟨?_, h2⟩
    unfold Within at *
    have : p - (buf + 24#64) = 32#64 + (p - (buf + 24#64 + 32#64)) := by bv_omega
    rw [this, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

/-- A frame byte is not in the copies' destinations. -/
theorem frame_kept {base sha : BitVec 64} {s : State} {buf : BitVec 64} (e : Entry base sha s buf)
    (p : BitVec 64) (hp : Within (fpOf s) 96 p) :
    (bodyMem s buf).read8 p = (enterMem s.mem (fpOf s) (fun n => s.readReg64 (x n))).read8 p := by
  have out : ∀ c, c + 32 ≤ 88 → ¬Within (buf + BitVec.ofNat 64 c) 32 p := by
    intro c hc h
    apply e.bufFrame p ⟨hp, ?_⟩
    unfold Within at *
    have : p - buf = BitVec.ofNat 64 c + (p - (buf + BitVec.ofNat 64 c)) := by bv_omega
    rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [bodyMem, copyMem_outside _ _ _ _ (by rw [e56]; exact out 56 (by omega)),
    copyMem_outside _ _ _ _ (by rw [e24]; exact out 24 (by omega))]

theorem slots_transfer {m m' : Arm64.Memory} {fp : BitVec 64} {r : Nat → BitVec 64}
    (same : ∀ p, Within fp 96 p → m'.read8 p = m.read8 p) (h : SlotsHold m fp r) : SlotsHold m' fp r := by
  have slot : ∀ c, c + 8 ≤ 96 → m'.read64 (fp + BitVec.ofNat 64 c) = m.read64 (fp + BitVec.ofNat 64 c) := by
    intro c hc
    apply read64_congr
    intro k hk
    rw [add_lit]
    exact same _ (within_offset fp (c + k) 96 (by omega) (by omega))
  have slot0 : m'.read64 fp = m.read64 fp := by simpa using slot 0 (by omega)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  exact ⟨slot0.trans a0, (slot 8 (by omega)).trans a1, (slot 16 (by omega)).trans a2,
    (slot 24 (by omega)).trans a3, (slot 32 (by omega)).trans a4, (slot 40 (by omega)).trans a5,
    (slot 48 (by omega)).trans a6, (slot 56 (by omega)).trans a7, (slot 64 (by omega)).trans a8,
    (slot 72 (by omega)).trans a9, (slot 80 (by omega)).trans a10, (slot 88 (by omega)).trans a11⟩

/-- A frame byte is above the callee's stack and apart from `out`. -/
theorem frame_outside_call {base sha : BitVec 64} {s : State} {buf : BitVec 64} (e : Entry base sha s buf)
    (p : BitVec 64) (hp : Within (fpOf s) 96 p) :
    416 ≤ (p - (fpOf s - 416#64)).toNat ∧ 32 ≤ (p - s.readReg64 (x 3)).toNat := by
  constructor
  · unfold Within at hp
    have : p - (fpOf s - 416#64) = 416#64 + (p - fpOf s) := by bv_omega
    rw [this, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  · apply Nat.le_of_not_lt
    intro h
    exact e.outFrame p ⟨hp, h⟩

end Ssz.ARM64.ssz_hash_pair
