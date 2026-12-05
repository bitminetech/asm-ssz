import SszProofs.ARM64.ssz_decode_value.PathB7

/-!
Group (b), label 35 (a `BitList` part from the delimiter, 5860 to 6024): the value lemmas of the
byte operations (clz, sub, lslv, bic on 32 bit registers).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem clz_byte_tab : ∀ L : Fin 256, L.val ≠ 0 →
    countLeadingZeros (BitVec.ofNat 32 L.val) = 31 - Nat.log2 L.val := by
  decide +kernel

theorem trunc32_byte (t : State) (r : BitVec 5) {L : Nat} (hL : L < 256)
    (h : t.readReg64 (.gpr r) = BitVec.ofNat 64 L) :
    (t.readReg .W32 (.gpr r)).truncate 32 = BitVec.ofNat 32 L := by
  apply BitVec.eq_of_toNat_eq
  simp only [State.readReg, State.readReg32, h, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem clz_val (t : State) {L : Nat} (h1 : L ≠ 0) (h2 : L < 256)
    (h : t.readReg64 (.gpr 14#5) = BitVec.ofNat 64 L) :
    (match RegWidth.W32 with
      | .W32 => (((BitVec.ofNat 64 (countLeadingZeros ((t.readReg .W32 (.gpr 14#5)).truncate 32)) : BitVec 64).truncate 32).zeroExtend 64)
      | .W64 => 0) = BitVec.ofNat 64 (31 - Nat.log2 L) := by
  dsimp only
  rw [trunc32_byte t 14#5 h2 h, clz_byte_tab ⟨L, h2⟩ h1]
  apply BitVec.eq_of_toNat_eq
  have : 31 - Nat.log2 L < 32 := by omega
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega


theorem sub_tab : ∀ d : Fin 8,
    ((((AddWithCarry32 (((31#64).truncate 32 : BitVec 32)) (~~~((shiftVal .W32
      (((BitVec.ofNat 64 (31 - d.val)).truncate 32).zeroExtend 64) .LSL 0).truncate 32)) true).1.zeroExtend 64 :
      BitVec 64).truncate 32).zeroExtend 64) = BitVec.ofNat 64 d.val := by
  decide +kernel

theorem sub_val (t : State) {d : Nat} (hd : d < 8) (h16 : t.readReg64 (.gpr 16#5) = 31#64)
    (h15 : t.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (31 - d)) :
    (match RegWidth.W32 with
      | .W32 => ((((AddWithCarry32 ((t.readReg .W32 (.gpr 16#5)).truncate 32)
          (~~~((shiftVal .W32 (t.readReg .W32 (.gpr 15#5)) .LSL 0).truncate 32)) true).1.zeroExtend 64 : BitVec 64).truncate 32).zeroExtend 64)
      | .W64 => 0) = BitVec.ofNat 64 d := by
  dsimp only
  have e16 : (t.readReg .W32 (.gpr 16#5)).truncate 32 = (31#64).truncate 32 := by
    simp only [State.readReg, State.readReg32, h16]
    decide
  have e15 : t.readReg .W32 (.gpr 15#5) = ((BitVec.ofNat 64 (31 - d)).truncate 32).zeroExtend 64 := by
    simp only [State.readReg, State.readReg32, h15]
  rw [e16, e15]
  exact sub_tab ⟨d, hd⟩

theorem shl_tab : ∀ d : Fin 8,
    (((shift32 (((1#64 : BitVec 64).truncate 32 : BitVec 32)) .LSL
      (((BitVec.ofNat 64 d.val).truncate 32).zeroExtend 64 |>.truncate 32).toNat).zeroExtend 64 : BitVec 64).truncate 32).zeroExtend 64
      = BitVec.ofNat 64 (2 ^ d.val) := by
  decide +kernel

theorem shl_val (t : State) {d : Nat} (hd : d < 8) (h14 : t.readReg64 (.gpr 14#5) = 1#64)
    (h24 : t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 d) :
    (match RegWidth.W32 with
      | .W32 => (((shift32 ((t.readReg .W32 (.gpr 14#5)).truncate 32) .LSL ((t.readReg .W32 (.gpr 24#5)).truncate 32).toNat).zeroExtend 64 :
          BitVec 64).truncate 32).zeroExtend 64
      | .W64 => 0) = BitVec.ofNat 64 (2 ^ d) := by
  dsimp only
  have e14 : (t.readReg .W32 (.gpr 14#5)).truncate 32 = (1#64 : BitVec 64).truncate 32 := by
    simp only [State.readReg, State.readReg32, h14]
    decide
  have e24 : t.readReg .W32 (.gpr 24#5) = ((BitVec.ofNat 64 d).truncate 32).zeroExtend 64 := by
    simp only [State.readReg, State.readReg32, h24]
  rw [e14, e24]
  exact shl_tab ⟨d, hd⟩

theorem bic_tab : ∀ n : Fin 256, ∀ d : Fin 8,
    (((((evalLogical .W32 .BIC ((((BitVec.ofNat 8 n.val).zeroExtend 64).truncate 32).zeroExtend 64)
      (shiftVal .W32 (((BitVec.ofNat 64 (2 ^ d.val)).truncate 32).zeroExtend 64) .LSL 0)
      { n := false, z := false, c := false, v := false }).1.truncate 32).zeroExtend 64 : BitVec 64).truncate 8)
      = BitVec.ofNat 8 n.val &&& ~~~(1#8 <<< d.val)) := by
  decide +kernel

theorem bic_val (t : State) {d : Nat} (b : BitVec 8) (hd : d < 8) (h17 : t.readReg64 (.gpr 17#5) = b.zeroExtend 64)
    (h14 : t.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (2 ^ d)) :
    ((match RegWidth.W32 with
      | .W32 => (((evalLogical .W32 .BIC (t.readReg .W32 (.gpr 17#5))
          (shiftVal .W32 (t.readReg .W32 (.gpr 14#5)) .LSL 0) t.pstate).1.truncate 32).zeroExtend 64)
      | .W64 => 0) : BitVec 64).truncate 8 = b &&& ~~~(1#8 <<< d) := by
  dsimp only
  have e17 : t.readReg .W32 (.gpr 17#5) = ((b.zeroExtend 64).truncate 32).zeroExtend 64 := by
    simp only [State.readReg, State.readReg32, h17]
  have e14 : t.readReg .W32 (.gpr 14#5) = ((BitVec.ofNat 64 (2 ^ d)).truncate 32).zeroExtend 64 := by
    simp only [State.readReg, State.readReg32, h14]
  have ps : ∀ x y ps, (evalLogical .W32 .BIC x y ps).1 =
      (evalLogical .W32 .BIC x y { n := false, z := false, c := false, v := false }).1 := fun _ _ _ => rfl
  rw [e17, e14, ps]
  obtain ⟨n, rfl⟩ : ∃ n : Fin 256, b = BitVec.ofNat 8 n.val := ⟨⟨b.toNat, b.isLt⟩, by simp⟩
  exact bic_tab n ⟨d, hd⟩

end Ssz.ARM64.ssz_decode_value
