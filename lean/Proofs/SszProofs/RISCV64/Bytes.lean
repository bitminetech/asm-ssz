import SszProofs.RISCV64.SailRun

/-! Byte-level facts about the symbolic memory used by the function proofs:
reading after a 64-bit store, the bytes of a 64-bit load, and the authority
(permissions and readability) that every step keeps. -/

namespace Ssz.RISCV64.Bytes

open Crypto.RISCV64
open Crypto.ARM64.Imported (read8_write8 address_reconstruct allPerm_true_iff canRead_write8
  canRead_write32 canRead_write64)

theorem addr_eq_iff (a : Addr) {k j : Nat} (hk : k < 2 ^ 64) (hj : j < 2 ^ 64) :
    a + BitVec.ofNat 64 k = a + BitVec.ofNat 64 j ↔ k = j := by
  constructor
  · intro h
    have := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp h)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj] at this
    exact this
  · rintro rfl; rfl

theorem offset_toNat (a : Addr) {k : Nat} (hk : k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k - a).toNat = k := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

/-- A byte after a 64-bit store. -/
theorem read8_write64 (m : Memory) (a v p : Addr) :
    (m.write64 a v).read8 p =
      if (p - a).toNat < 8 then v.extractLsb' (8 * (p - a).toNat) 8 else m.read8 p := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 2 ^ 64 ∧ p = a + BitVec.ofNat 64 k :=
    ⟨(p - a).toNat, (p - a).isLt, (address_reconstruct a p).symm⟩
  rw [offset_toNat a hk]
  have e (j : Nat) (hj : j < 8) : (a + BitVec.ofNat 64 k = a + BitVec.ofNat 64 j) ↔ k = j :=
    addr_eq_iff a hk (by omega)
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide)
  have e3 := e 3 (by decide); have e4 := e 4 (by decide); have e5 := e 5 (by decide)
  have e6 := e 6 (by decide); have e7 := e 7 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at e0
  unfold Arm64.Memory.write64
  simp only [read8_write8, BitVec.add_zero]
  by_cases small : k < 8
  · rw [if_pos small]
    interval_cases k <;> simp_all
  · rw [if_neg small]
    have n0 : ¬k = 0 := by omega
    have n1 : ¬k = 1 := by omega
    have n2 : ¬k = 2 := by omega
    have n3 : ¬k = 3 := by omega
    have n4 : ¬k = 4 := by omega
    have n5 : ¬k = 5 := by omega
    have n6 : ¬k = 6 := by omega
    have n7 : ¬k = 7 := by omega
    simp only [BitVec.ofNat_eq_ofNat] at *
    simp [e0, e1, e2, e3, e4, e5, e6, e7, n0, n1, n2, n3, n4, n5, n6, n7]

theorem read8_write64_outside (m : Memory) (a v p : Addr) (h : 8 ≤ (p - a).toNat) :
    (m.write64 a v).read8 p = m.read8 p := by
  rw [read8_write64, if_neg (by omega)]

/-- A 64-bit load is the eight bytes. -/
theorem read64_eq (m m' : Memory) (a : Addr)
    (h : ∀ i < 8, m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    m'.read64 a = m.read64 a := by
  unfold Arm64.Memory.read64
  have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide); have := h 3 (by decide)
  have := h 4 (by decide); have := h 5 (by decide); have := h 6 (by decide); have := h 7 (by decide)
  simp only [BitVec.ofNat_eq_ofNat] at *
  simp_all

theorem append_value {n k : Nat} (high : BitVec n) (low : BitVec k) :
    (high ++ low).toNat = 2 ^ k * high.toNat + low.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt,
    Nat.shiftLeft_eq, Nat.mul_comm high.toNat]

theorem read64_byte (m : Memory) (a : Addr) (i : Nat) (hi : i < 8) :
    (m.read64 a).extractLsb' (8 * i) 8 = m.read8 (a + BitVec.ofNat 64 i) := by
  apply BitVec.eq_of_toNat_eq
  unfold Arm64.Memory.read64
  simp only [BitVec.extractLsb'_toNat, append_value, Nat.shiftRight_eq_div_pow]
  have h0 := (m.read8 (a + 0#64)).isLt; have h1 := (m.read8 (a + 1#64)).isLt
  have h2 := (m.read8 (a + 2#64)).isLt; have h3 := (m.read8 (a + 3#64)).isLt
  have h4 := (m.read8 (a + 4#64)).isLt; have h5 := (m.read8 (a + 5#64)).isLt
  have h6 := (m.read8 (a + 6#64)).isLt; have h7 := (m.read8 (a + 7#64)).isLt
  interval_cases i <;> omega

theorem read64_write64 (m : Memory) (a v : Addr) : (m.write64 a v).read64 a = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have byte := fun i (hi : i < 8) => read64_byte (m.write64 a v) a i hi
  have key : (m.write64 a v).read64 a = v := by
    have bytes : ∀ i < 8, ((m.write64 a v).read64 a).extractLsb' (8 * i) 8 = v.extractLsb' (8 * i) 8 := by
      intro i hi
      rw [read64_byte _ _ _ hi, read8_write64, offset_toNat a (by omega), if_pos hi]
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have := congrArg (fun x : BitVec 8 => x.getLsbD (b % 8)) (bytes (b / 8) (by omega))
    simp only [BitVec.getLsbD_extractLsb'] at this
    have lt : b % 8 < 8 := Nat.mod_lt _ (by decide)
    simp only [lt, decide_true, Bool.true_and] at this
    rwa [show 8 * (b / 8) + b % 8 = b by omega] at this
  rw [key]

/-! ## Authority -/

/-- Permissions are those of `s0` and everything readable in `s0` stays readable. -/
structure Auth (m0 m : Memory) : Prop where
  perm : ∀ p, m.perm p = m0.perm p
  read : ∀ p n, m0.canRead p n = true → m.canRead p n = true

theorem Auth.refl (m : Memory) : Auth m m := ⟨fun _ => rfl, fun _ _ h => h⟩

theorem Auth.store {m0 m : Memory} (h : Auth m0 m) (w : Width) (a v : Addr) :
    Auth m0 (w.store m a v) := by
  refine ⟨fun p => (Ssz.RISCV64.SailRun.Width.perm_store' w m a p v).trans (h.perm p), fun p n r => ?_⟩
  have := h.read p n r
  cases w
  · exact canRead_write8 _ _ _ _ _ this
  · exact canRead_write32 _ _ _ _ _ this
  · exact canRead_write64 _ _ _ _ _ this

theorem Auth.after {m0 m m' : Memory} (h : Auth m0 m)
    (change : m' = m ∨ ∃ (w : Width) (a v : Addr), m.canWrite a w.bytes = true ∧ m' = w.store m a v) :
    Auth m0 m' := by
  rcases change with rfl | ⟨w, a, v, -, rfl⟩
  · exact h
  · exact h.store w a v

theorem canWrite_of_perm {m m' : Memory} (same : ∀ p, m'.perm p = m.perm p) (a : Addr) (n : Nat) :
    m'.canWrite a n = m.canWrite a n := by
  unfold Arm64.Memory.canWrite
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Arm64.Memory.allPerm, same, ih]

theorem canExec_of_auth {m0 m : Memory} (h : Auth m0 m) (a : Addr) (n : Nat) :
    m.canExec a n = m0.canExec a n := Ssz.RISCV64.SailRun.canExec_of_perm h.perm a n

theorem canWrite_of_auth {m0 m : Memory} (h : Auth m0 m) (a : Addr) (n : Nat) :
    m.canWrite a n = m0.canWrite a n := canWrite_of_perm h.perm a n

/-- Byte-wise grants give a range grant. -/
theorem canWrite_of_bytes (m : Memory) (a : Addr) (n : Nat)
    (h : ∀ i < n, m.canWrite (a + BitVec.ofNat 64 i) 1 = true) : m.canWrite a n = true := by
  unfold Arm64.Memory.canWrite at *
  apply (allPerm_true_iff m _ a n).mpr
  intro i hi
  have := (allPerm_true_iff m _ _ 1).mp (h i hi) 0 (by decide)
  simpa using this

theorem allNoLazyFree_of_bytes (m : Memory) (a : Addr) (n : Nat)
    (h : ∀ i < n, m.allNoLazyFree (a + BitVec.ofNat 64 i) 1 = true) : m.allNoLazyFree a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true]
    refine ⟨?_, ih _ fun i hi => ?_⟩
    · have := h 0 (by omega)
      simpa [Arm64.Memory.allNoLazyFree] using this
    · have e : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm]
      rw [e]; exact h (i + 1) (by omega)

theorem canRead_of_bytes (m : Memory) (a : Addr) (n : Nat)
    (h : ∀ i < n, m.canRead (a + BitVec.ofNat 64 i) 1 = true) : m.canRead a n = true := by
  unfold Arm64.Memory.canRead at *
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨(allPerm_true_iff m _ a n).mpr fun i hi => ?_,
    allNoLazyFree_of_bytes m a n fun i hi => (h i hi).2⟩
  simpa using (allPerm_true_iff m _ _ 1).mp (h i hi).1 0 (by decide)

end Ssz.RISCV64.Bytes
