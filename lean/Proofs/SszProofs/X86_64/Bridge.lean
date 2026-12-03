import SszProofs.X86_64.Memory
import SszReference.Layout.Buffers

/-! Contract layouts (natural-number addresses over the baseline memory) read
through the x86lean memory (64-bit addresses), and frames of 8-byte stores at
natural-number addresses. -/
namespace Ssz.X86_64

open X86 Ssz.Layout

theorem or_shift_byte (x : BitVec 64) (b : BitVec 8) :
    (x <<< 8 ||| b.setWidth 64).toNat = (x.toNat * 256 + b.toNat) % 2 ^ 64 := by
  have disjoint : x <<< 8 &&& b.setWidth 64 = 0 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    by_cases h : i < 8
    · simp [h]
    · simp [h, BitVec.getLsbD_of_ge b i (by omega)]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ disjoint, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt (by decide)),
    Nat.mod_add_mod]

/-- A little-endian contract number is the x86lean load at the same address,
when the two memories agree on its bytes. -/
theorem readN_ofNat (m : Crypto.Baseline.Memory) (mem : Mem) :
    ∀ (n a : Nat), (∀ j < n, mem.read (BitVec.ofNat 64 (a + j)) = m (BitVec.ofNat 64 (a + j))) →
      mem.readN (BitVec.ofNat 64 a) n = BitVec.ofNat 64 (readLE m a n)
  | 0, _, _ => rfl
  | n + 1, a, h => by
    rw [Mem.readN, show BitVec.ofNat 64 a + 1 = BitVec.ofNat 64 (a + 1) by
      rw [BitVec.ofNat_add]; rfl, readN_ofNat m mem n (a + 1) (fun j hj => by
        rw [show a + 1 + j = a + (j + 1) by omega]; exact h (j + 1) (by omega))]
    apply BitVec.eq_of_toNat_eq
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [or_shift_byte, h0, BitVec.toNat_ofNat, BitVec.toNat_ofNat, readLE, byteAt]
    simp only [UInt8.toNat, addr]
    rw [Nat.add_comm (m _).toNat, Nat.mul_comm 256, Nat.add_mod, Nat.mul_mod, Nat.mod_mod,
      ← Nat.mul_mod, ← Nat.add_mod]

theorem u64_read_local (m : Crypto.Baseline.Memory) (mem : Mem) (a : Nat)
    (h : ∀ j < 8, mem.read (BitVec.ofNat 64 (a + j)) = m (BitVec.ofNat 64 (a + j))) :
    mem.readSize .q (BitVec.ofNat 64 a) = BitVec.ofNat 64 (u64At m a) :=
  readN_ofNat m mem 8 a h

theorem u64_read (m : Crypto.Baseline.Memory) (mem : Mem) (h : ∀ p, mem.read p = m p) (a : Nat) :
    mem.readSize .q (BitVec.ofNat 64 a) = BitVec.ofNat 64 (u64At m a) :=
  readN_ofNat m mem 8 a (fun _ _ => h _)

/-- An 8-byte store at a natural-number address leaves every byte outside it. -/
theorem store_nat_outside (mem : Mem) (A : Nat) (hA : A + 8 ≤ 2 ^ 64) (v p : Val)
    (h : p.toNat < A ∨ A + 8 ≤ p.toNat) :
    (mem.writeSize .q (BitVec.ofNat 64 A) v).read p = mem.read p := by
  apply store_outside
  have hAv : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [delta_toNat, hAv]
  have := p.isLt
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - A + p.toNat = (p.toNat - A) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- An 8-byte copy from `B` to `A`, at natural-number addresses. -/
theorem store_nat_copy (mem src : Mem) (A B k : Nat) (hk : k < 8) :
    (mem.writeSize .q (BitVec.ofNat 64 A) (src.readSize .q (BitVec.ofNat 64 B))).read (BitVec.ofNat 64 (A + k)) =
      src.read (BitVec.ofNat 64 (B + k)) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add]
  exact store_load_byte mem src _ _ k hk

/-- A natural-number address plus a literal. -/
theorem ofNat_add_lit (x y : Nat) :
    BitVec.ofNat 64 x + (no_index (OfNat.ofNat y : BitVec 64)) = BitVec.ofNat 64 (x + y) := by
  rw [BitVec.ofNat_add]; rfl

theorem toNat_ofNat_lt {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- Four 8-byte copies from `B` to `A`, reading `src`, writing over `mem`. -/
def copy4 (mem src : Mem) (A B : Nat) : Mem :=
  (((mem.writeSize .q (BitVec.ofNat 64 A) (src.readSize .q (BitVec.ofNat 64 B))).writeSize .q
    (BitVec.ofNat 64 (A + 8)) (src.readSize .q (BitVec.ofNat 64 (B + 8)))).writeSize .q
    (BitVec.ofNat 64 (A + 16)) (src.readSize .q (BitVec.ofNat 64 (B + 16)))).writeSize .q
    (BitVec.ofNat 64 (A + 24)) (src.readSize .q (BitVec.ofNat 64 (B + 24)))

theorem copy4_outside (mem src : Mem) (A B : Nat) (hA : A + 32 ≤ 2 ^ 64) (p : Val)
    (hp : p.toNat < A ∨ A + 32 ≤ p.toNat) : (copy4 mem src A B).read p = mem.read p := by
  unfold copy4
  rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
    store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]

theorem copy4_inside (mem src : Mem) (A B : Nat) (hA : A + 32 ≤ 2 ^ 64) (i : Nat) (hi : i < 32) :
    (copy4 mem src A B).read (BitVec.ofNat 64 (A + i)) = src.read (BitVec.ofNat 64 (B + i)) := by
  have hv : (BitVec.ofNat 64 (A + i)).toNat = A + i := toNat_ofNat_lt (by omega)
  unfold copy4
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32)) with c | c | c | c
  · rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega)]
    exact store_nat_copy _ _ _ _ _ c
  · rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      show A + i = (A + 8) + (i - 8) by omega, store_nat_copy _ _ _ _ _ (by omega)]
    congr 2; omega
  · rw [store_nat_outside _ _ (by omega) _ _ (by omega),
      show A + i = (A + 16) + (i - 16) by omega, store_nat_copy _ _ _ _ _ (by omega)]
    congr 2; omega
  · rw [show A + i = (A + 24) + (i - 24) by omega, store_nat_copy _ _ _ _ _ (by omega)]
    congr 2; omega

end Ssz.X86_64
