import SszProofs.ARM64.ssz_active_fields_word.Steps
import SszProofs.ARM64.ssz_encode_value.Delim

/-!
The call of `ssz_active_fields_word(ctx, node, out)` from its entry state, on the machine
(no contract): the 32 bytes at `out` are cleared (2160, 2164), the first field record is
`ctx.fields + 32 × node.element` (2168 to 2176), and for each of the `node.length` records
(2184 to 2232) the position `p = flags >> 8` sets bit `p mod 8` of byte `p / 8` of `out`
(`orByte`). `loop` is the loop, `run` the whole call, with its events `afTr`/`trAF` and the
final memory `afMem`.
-/

namespace Ssz.ARM64.ssz_active_fields_word

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_encode_value (orr32)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The byte offset of a `flags` word's position in `out`, as register X12 holds it. -/
abbrev idxOf (f : BitVec 64) : BitVec 64 := (f >>> 8) >>> 3
/-- The bit of a `flags` word's position in its byte. -/
abbrev rOf (f : BitVec 64) : BitVec 64 := (f >>> 8) &&& 7#64
/-- The address of the byte of `out` for a `flags` word, as the store computes it. -/
abbrev addrOf (O f : BitVec 64) : BitVec 64 := O + (idxOf f <<< 0)
/-- The byte after setting the bit. -/
abbrev bitOf (f : BitVec 64) : BitVec 8 := 1#8 <<< (rOf f).toNat

/-- One record's effect on the memory: set its bit in its byte. -/
def orByte (M : Memory) (O f : BitVec 64) : Memory :=
  M.write8 (addrOf O f) (M.read8 (addrOf O f) ||| bitOf f)

/-- The `flags` words of `n` records from `P`. -/
def flagsList (m : Memory) : Nat → BitVec 64 → List (BitVec 64)
  | 0, _ => []
  | n + 1, P => m.read64 (P + 24#64) :: flagsList m n (P + 32#64)

def orAll (O : BitVec 64) : Memory → List (BitVec 64) → Memory
  | M, [] => M
  | M, f :: fs => orAll O (orByte M O f) fs

/-- The events of the loop over `n` records from `P`, with SP `S` and `out` at `O`. -/
def loopTr (base S O : BitVec 64) (m : Memory) : Nat → BitVec 64 → List Event
  | 0, _ => [pev base 2184 S]
  | n + 1, P =>
    pev base 2184 S :: aev base 2188 S false (P + 24#64) :: pev base 2192 S :: pev base 2196 S ::
      pev base 2200 S :: pev base 2204 S :: pev base 2208 S :: bev base 2212 S false (addrOf O (m.read64 (P + 24#64))) ::
      pev base 2216 S :: bev base 2220 S true (addrOf O (m.read64 (P + 24#64))) :: pev base 2224 S ::
      pev base 2228 S :: pev base 2232 S :: loopTr base S O m n (P + 32#64)

theorem loopTr_length (base S O : BitVec 64) (m : Memory) : ∀ n P, (loopTr base S O m n P).length = 13 * n + 1
  | 0, _ => rfl
  | n + 1, P => by
    simp only [loopTr, List.length_cons, loopTr_length base S O m n]
    omega

/-- The loads of the loop: the `flags` of each of `n` records from `P` are readable outside `W`,
and their positions are below 256 (so every byte index is below 32). -/
def FlagsOk (s : State) (W : BitVec 64 → Prop) : Nat → BitVec 64 → Prop
  | 0, _ => True
  | n + 1, P => RdOk s W (P + 24#64) ∧ (s.mem.read64 (P + 24#64) >>> 8).toNat < 256 ∧ FlagsOk s W n (P + 32#64)


theorem idx_lt {f : BitVec 64} (hp : (f >>> 8).toNat < 256) : (idxOf f).toNat < 32 := by
  have : ((f >>> 8) >>> 3).toNat = (f >>> 8).toNat / 8 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  show ((f >>> 8) >>> 3).toNat < 32
  omega

theorem r_lt (f : BitVec 64) : (rOf f).toNat < 8 := by
  show ((f >>> 8) &&& 7#64).toNat < 8
  rw [BitVec.toNat_and]
  have h := Nat.and_le_right (n := (f >>> 8).toNat) (m := (7#64).toNat)
  have h7 : (7#64).toNat = 7 := rfl
  omega

theorem addr_within {O f : BitVec 64} (hO : O.toNat + 32 ≤ 2 ^ 64) (hp : (f >>> 8).toNat < 256) :
    Within O 32 (addrOf O f) := by
  have hi := idx_lt hp
  unfold Within addrOf
  rw [BitVec.shiftLeft_zero, BitVec.add_comm O, BitVec.add_sub_cancel]
  exact hi

theorem within_one {a p : BitVec 64} (h : Within a 1 p) : p = a := by
  unfold Within at h
  have : (p - a).toNat = 0 := by omega
  bv_omega

theorem orrByte_eq (ps : PState) (old : BitVec 8) (r : BitVec 64) (hr : r.toNat < 8) :
    (orr32 (old.zeroExtend 64) ((1#16).zeroExtend 64 <<< (r.toNat % 64)) ps).truncate 8 =
      old ||| (1#8 <<< r.toNat) := by
  have e1 : orr32 (old.zeroExtend 64) ((1#16).zeroExtend 64 <<< (r.toNat % 64)) ps =
      orr32 (old.zeroExtend 64) ((1#16).zeroExtend 64 <<< (r.toNat % 64)) default := by
    unfold orr32; simp only [evalLogical]
  have table : ∀ k : Fin 256, ∀ j : Fin 8,
      (orr32 ((BitVec.ofNat 8 k.val).zeroExtend 64) ((1#16).zeroExtend 64 <<< (j.val % 64)) default).truncate 8 =
        BitVec.ofNat 8 k.val ||| (1#8 <<< j.val) := by decide +kernel
  have e2 : old = BitVec.ofNat 8 old.toNat := by simp
  rw [e1]
  have := table ⟨old.toNat, old.isLt⟩ ⟨r.toNat, hr⟩
  simp only at this
  rw [← e2] at this
  exact this


end Ssz.ARM64.ssz_active_fields_word
