import SszProofs.ARM64.ssz_encode_value.Exec

/-!
The byte that 376 to 392 of `ssz_encode_value` store for the `BitList`
delimiter (`ldurb`, `mov w13, #1`, `lsl w13, w13, w10`, `orr w12, w12, w13`,
`sturb`), as the imported semantics compute it (`delimByte`), and its value:
the old byte with bit `r` set, for `r < 8` (`delimByte_eq`, by one kernel
computation over every byte and bit).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64

set_option maxRecDepth 100000

/-- A 64-bit register read at 32 bits (`State.readReg .W32`). -/
def rw32 (v : BitVec 64) : BitVec 64 := (v.truncate 32).zeroExtend 64

/-- X13 after `mov w13, #1`. -/
def one32 : BitVec 64 := (((1#16).zeroExtend 64 <<< 0 : BitVec 64).truncate 32).zeroExtend 64

/-- X13 after `lsl w13, w13, w10`. -/
def lsl32 (x13 x10 : BitVec 64) : BitVec 64 :=
  (((shift32 ((rw32 x13).truncate 32) .LSL ((rw32 x10).truncate 32).toNat).zeroExtend 64 : BitVec 64).truncate
    32).zeroExtend 64

/-- X12 after `orr w12, w12, w13`. -/
def orr32 (x12 x13 : BitVec 64) (ps : PState) : BitVec 64 :=
  (((evalLogical .W32 .ORR (rw32 x12) (shiftVal .W32 (rw32 x13) .LSL 0) ps).1.truncate 32).zeroExtend 64)

/-- The stored byte. -/
def delimByte (ps : PState) (old : BitVec 8) (r : BitVec 64) : BitVec 8 :=
  (orr32 (old.zeroExtend 64) (lsl32 one32 r) ps).truncate 8

theorem orr32_ps (x y : BitVec 64) (ps ps' : PState) : orr32 x y ps = orr32 x y ps' := by
  simp only [orr32, evalLogical]

theorem delim_table : ∀ k : Fin 256, ∀ j : Fin 8,
    delimByte default (BitVec.ofNat 8 k.val) (BitVec.ofNat 64 j.val) =
      BitVec.ofNat 8 k.val ||| (1#8 <<< j.val) := by
  decide +kernel

theorem delimByte_eq (ps : PState) (old : BitVec 8) (r : BitVec 64) (hr : r.toNat < 8) :
    delimByte ps old r = old ||| (1#8 <<< r.toNat) := by
  have e1 : delimByte ps old r = delimByte default old r := by
    unfold delimByte; rw [orr32_ps _ _ ps default]
  have e2 : old = BitVec.ofNat 8 old.toNat := by simp
  have e3 : r = BitVec.ofNat 64 r.toNat := by simp
  rw [e1, e2, e3]
  have := delim_table ⟨old.toNat, old.isLt⟩ ⟨r.toNat, hr⟩
  simp only at this
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r.toNat < 2 ^ 64)]

end Ssz.ARM64.ssz_encode_value
