import Proofs.Baseline

/-!
Byte reads over the shared baseline memory `Crypto.Baseline.Memory`.

Every asm-ssz layout reads memory through these definitions. Addresses are
computed as natural numbers and reduced to 64 bits only at the read, so a
layout states overflow freedom as an explicit `Region.Valid` condition rather
than through wrapping arithmetic.
-/
namespace Ssz.Layout

open Crypto.Baseline

/-- The address of a natural-number offset. -/
abbrev addr (a : Nat) : Address := BitVec.ofNat 64 a

/-- One byte of memory, as the byte type that EthLib uses. -/
def byteAt (m : Memory) (a : Nat) : UInt8 := ⟨m (addr a)⟩

/-- `n` consecutive bytes from `a`. -/
def bytesAt (m : Memory) (a n : Nat) : ByteArray :=
  ⟨((List.range n).map fun i => byteAt m (a + i)).toArray⟩

/-- An unsigned little-endian number of `w` bytes at `a`. -/
def readLE (m : Memory) (a : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => (byteAt m a).toNat + 256 * readLE m (a + 1) w

/-- A u64 field at `a`. -/
def u64At (m : Memory) (a : Nat) : Nat := readLE m a 8

/-- The region of `n` bytes from the natural-number address `a`. -/
def region (a n : Nat) : Region := ⟨addr a, n⟩

/-- A region that starts at `a` without wrapping and fits below 2^64. -/
def Fits (a n : Nat) : Prop := a + n ≤ 2 ^ 64

/-- Address `p` lies in `[a, a + n)`, with `a + n` below 2^64. -/
def Within (a n : Nat) (p : Address) : Prop := a ≤ p.toNat ∧ p.toNat < a + n

instance (a n : Nat) (p : Address) : Decidable (Within a n p) := by
  unfold Within; infer_instance

/-- Two byte ranges share no byte. -/
def Apart (a n b k : Nat) : Prop := a + n ≤ b ∨ b + k ≤ a

/-- Memory agrees with `m` on every byte of `[a, a + n)`. -/
def SameBytes (m m' : Memory) (a n : Nat) : Prop :=
  ∀ i, i < n → m' (addr (a + i)) = m (addr (a + i))

/-- The bytes `[a, a + bytes.size)` of `m` are `bytes`. -/
def HoldsBytes (m : Memory) (a : Nat) (bytes : ByteArray) : Prop :=
  ∀ i : Fin bytes.size, byteAt m (a + i.val) = bytes[i]

/-- A u64 at `a` holds `v` (below 2^64). -/
def HoldsU64 (m : Memory) (a v : Nat) : Prop := v < 2 ^ 64 ∧ u64At m a = v

/-- Rounding up to a multiple of 8. -/
def roundUp8 (n : Nat) : Nat := (n + 7) / 8 * 8

/-- The 8 little-endian bytes of a u64. -/
def u64Bytes (v : Nat) : ByteArray :=
  ⟨Array.ofFn (n := 8) fun i => UInt8.ofNat (v / 256 ^ i.val)⟩

theorem bytesAt_size (m : Memory) (a n : Nat) : (bytesAt m a n).size = n := by
  simp [bytesAt, ByteArray.size]

end Ssz.Layout
