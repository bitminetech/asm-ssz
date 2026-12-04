import SszProofs.RISCV64.Bytes
import SszReference.Layout.Buffers
import Mathlib.Tactic.Ring

/-! Contract layouts (natural-number addresses over the baseline memory) read
through the symbolic memory (64-bit addresses). -/

namespace Ssz.RISCV64.ContractBridge

open Crypto.RISCV64
open Ssz.Layout

open Ssz.RISCV64.Bytes (append_value)

/-- A contract u64 field is the symbolic 64-bit load at the same address. -/
theorem u64At_read64 (m : Crypto.Baseline.Memory) (mem : Memory) (h : ∀ p, mem.read8 p = m p)
    (a : Nat) : u64At m a = (mem.read64 (BitVec.ofNat 64 a)).toNat := by
  have b (i : Nat) : mem.read8 (BitVec.ofNat 64 a + BitVec.ofNat 64 i) = m (addr (a + i)) := by
    rw [h, addr, BitVec.ofNat_add]
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3
  have b4 := b 4; have b5 := b 5; have b6 := b 6; have b7 := b 7
  simp only [BitVec.ofNat_eq_ofNat, Nat.add_zero, BitVec.add_zero] at b0 b1 b2 b3 b4 b5 b6 b7
  unfold u64At readLE byteAt Arm64.Memory.read64
  simp only [append_value, BitVec.ofNat_eq_ofNat, BitVec.add_zero, b0, b1, b2, b3, b4, b5, b6, b7,
    UInt8.toNat, Nat.add_assoc]
  simp only [readLE, byteAt, UInt8.toNat, addr, Nat.add_zero, Nat.add_assoc]
  generalize (m (BitVec.ofNat 64 a)).toNat = x0
  generalize (m (BitVec.ofNat 64 (a + 1))).toNat = x1
  generalize (m (BitVec.ofNat 64 (a + 2))).toNat = x2
  generalize (m (BitVec.ofNat 64 (a + 3))).toNat = x3
  generalize (m (BitVec.ofNat 64 (a + 4))).toNat = x4
  generalize (m (BitVec.ofNat 64 (a + 5))).toNat = x5
  generalize (m (BitVec.ofNat 64 (a + 6))).toNat = x6
  generalize (m (BitVec.ofNat 64 (a + 7))).toNat = x7
  ring

/-- A contract byte is the symbolic byte. -/
theorem byteAt_read8 (m : Crypto.Baseline.Memory) (mem : Memory) (h : ∀ p, mem.read8 p = m p)
    (a : Nat) : (byteAt m a).toBitVec = mem.read8 (BitVec.ofNat 64 a) := by
  rw [h]; rfl

/-- An in-range natural address is its 64-bit address. -/
theorem toNat_addr {a : Nat} (h : a < 2 ^ 64) : (addr a).toNat = a := by
  simp only [addr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

end Ssz.RISCV64.ContractBridge
