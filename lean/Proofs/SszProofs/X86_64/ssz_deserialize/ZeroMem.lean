import SszProofs.X86_64.Bridge

/-! Zero stores at natural-number addresses: reading a byte after a zero store of 8 bytes or
of 1 byte, and the effect of the zeroing loops of `ssz_deserialize` on the bytes of memory. -/
namespace Ssz.X86_64.ssz_deserialize
open X86 Ssz.X86_64

/-- `M'` is `M` with the bytes of `[lo, hi)` zero. -/
def ZF (M0 : Mem) (lo hi : Nat) (M : Mem) : Prop :=
  ∀ p : Val, (lo ≤ p.toNat ∧ p.toNat < hi → M.read p = 0) ∧ (¬(lo ≤ p.toNat ∧ p.toNat < hi) → M.read p = M0.read p)

theorem ZF.refl (M0 : Mem) (lo : Nat) : ZF M0 lo lo M0 := fun p => ⟨fun h => by omega, fun _ => rfl⟩

theorem wq0_in (M : Mem) (A : Nat) (hA : A + 8 ≤ 2 ^ 64) (p : Val) (h1 : A ≤ p.toNat) (h2 : p.toNat < A + 8) :
    (M.writeSize .q (BitVec.ofNat 64 A) 0).read p = 0 := by
  have hAv : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hp : p = BitVec.ofNat 64 A + BitVec.ofNat 64 (p.toNat - A) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hAv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show p.toNat - A < 2 ^ 64 by have := p.isLt; omega),
      Nat.mod_eq_of_lt (by have := p.isLt; omega)]
    omega
  rw [hp]
  show (M.writeN (BitVec.ofNat 64 A) 0 8).read (BitVec.ofNat 64 A + BitVec.ofNat 64 (p.toNat - A)) = 0
  rw [writeN_read_inside M _ 0 8 (p.toNat - A) (by omega) (by omega)]
  simp

theorem wb0_in (M : Mem) (A : Nat) (hA : A < 2 ^ 64) (p : Val) (h : p.toNat = A) :
    (M.writeSize .b (BitVec.ofNat 64 A) 0).read p = 0 := by
  have hp : p = BitVec.ofNat 64 A + BitVec.ofNat 64 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA]
    simp [h, Nat.mod_eq_of_lt (show A < 2 ^ 64 from hA)]
  rw [hp]
  show (M.writeN (BitVec.ofNat 64 A) 0 1).read (BitVec.ofNat 64 A + BitVec.ofNat 64 0) = 0
  rw [writeN_read_inside M _ 0 1 0 (by omega) (by omega)]
  simp

theorem wb0_out (M : Mem) (A : Nat) (hA : A < 2 ^ 64) (p : Val) (h : p.toNat ≠ A) :
    (M.writeSize .b (BitVec.ofNat 64 A) 0).read p = M.read p := by
  show (M.writeN (BitVec.ofNat 64 A) 0 1).read p = _
  apply writeN_read_outside
  have hAv : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [delta_toNat, hAv]
  have := p.isLt
  rcases Nat.lt_or_gt_of_ne h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - A + p.toNat = (p.toNat - A) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- One zero qword at `q` extends the zeroed range `[lo, q)` to `[lo, q + 8)`. -/
theorem ZF.wq {M0 M : Mem} {lo q : Nat} (h : ZF M0 lo q M) (hlo : lo ≤ q) (hq : q + 8 ≤ 2 ^ 64) :
    ZF M0 lo (q + 8) (M.writeSize .q (BitVec.ofNat 64 q) 0) := by
  intro p
  by_cases c1 : q ≤ p.toNat ∧ p.toNat < q + 8
  · refine ⟨fun _ => wq0_in M q hq p c1.1 c1.2, fun n => ?_⟩
    omega
  · rw [store_nat_outside M q hq 0 p (by omega)]
    obtain ⟨a1, a2⟩ := h p
    exact ⟨fun c => a1 (by omega), fun c => a2 (by omega)⟩

/-- One zero byte at `q` extends `[lo, q)` to `[lo, q + 1)`. -/
theorem ZF.wb {M0 M : Mem} {lo q : Nat} (h : ZF M0 lo q M) (hlo : lo ≤ q) (hq : q < 2 ^ 64) :
    ZF M0 lo (q + 1) (M.writeSize .b (BitVec.ofNat 64 q) 0) := by
  intro p
  by_cases c1 : p.toNat = q
  · refine ⟨fun _ => wb0_in M q hq p c1, fun n => ?_⟩
    omega
  · rw [wb0_out M q hq p c1]
    obtain ⟨a1, a2⟩ := h p
    exact ⟨fun c => a1 (by omega), fun c => a2 (by omega)⟩

end Ssz.X86_64.ssz_deserialize
