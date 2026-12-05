import SszProofs.RISCV64.Ops

/-! Memory after a list of 64-bit stores, and range permissions from byte
permissions. Address facts are discharged with `bv_omega`. -/

namespace Ssz.RISCV64.Mem

open Crypto.RISCV64
open Ssz.RISCV64.Bytes (read8_write64_outside read64_eq read64_write64)

/-- Memory after the 64-bit stores `l`, in order. -/
def writes (m : Memory) (l : List (Addr × Addr)) : Memory := l.foldl (fun m w => m.write64 w.1 w.2) m

@[simp] theorem writes_nil (m : Memory) : writes m [] = m := rfl

theorem writes_cons (m : Memory) (w : Addr × Addr) (l : List (Addr × Addr)) :
    writes m (w :: l) = writes (m.write64 w.1 w.2) l := rfl

theorem writes_append (m : Memory) (l1 l2 : List (Addr × Addr)) :
    writes m (l1 ++ l2) = writes (writes m l1) l2 := by
  simp [writes, List.foldl_append]

theorem writes_snoc (m : Memory) (l : List (Addr × Addr)) (a v : Addr) :
    writes m (l ++ [(a, v)]) = (writes m l).write64 a v := by
  simp [writes, List.foldl_append]

theorem writes_read8_outside : ∀ (l : List (Addr × Addr)) (m : Memory) (p : Addr),
    (∀ w ∈ l, 8 ≤ (p - w.1).toNat) → (writes m l).read8 p = m.read8 p
  | [], _, _, _ => rfl
  | w :: l, m, p, h => by
    rw [writes_cons, writes_read8_outside l _ p (fun w' hw => h w' (List.mem_cons_of_mem _ hw)),
      read8_write64_outside _ _ _ _ (h w (List.mem_cons_self ..))]

theorem writes_read64_at (m : Memory) (l1 l2 : List (Addr × Addr)) (a v : Addr)
    (apart : ∀ w ∈ l2, ∀ i < 8, 8 ≤ (a + BitVec.ofNat 64 i - w.1).toNat) :
    (writes m (l1 ++ (a, v) :: l2)).read64 a = v := by
  rw [writes_append, writes_cons]
  rw [read64_eq ((writes m l1).write64 a v) _ a
    (fun i hi => writes_read8_outside l2 _ _ (fun w hw => apart w hw i hi))]
  exact read64_write64 _ _ _

theorem writes_read64_outside (m : Memory) (l : List (Addr × Addr)) (a : Addr)
    (apart : ∀ w ∈ l, ∀ i < 8, 8 ≤ (a + BitVec.ofNat 64 i - w.1).toNat) :
    (writes m l).read64 a = m.read64 a :=
  read64_eq m _ a (fun i hi => writes_read8_outside l _ _ (fun w hw => apart w hw i hi))

theorem range'_split {k n : Nat} (h : k < n) :
    List.range' 0 n = List.range' 0 k ++ k :: List.range' (k + 1) (n - k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + (m + 1) := ⟨n - k - 1, by omega⟩
  rw [← List.range'_append, List.range'_succ]
  simp only [Nat.zero_add]
  congr 3 <;> omega

/-- A range grant from byte grants below a top address. -/
theorem canWrite_below (m : Memory) (top : Addr) (B c n : Nat) (hc : n ≤ c) (hcB : c ≤ B)
    (hB : B ≤ top.toNat) (h : ∀ j, 0 < j → j ≤ B → m.canWrite (top - BitVec.ofNat 64 j) 1 = true) :
    m.canWrite (top - BitVec.ofNat 64 c) n = true := by
  apply Ssz.RISCV64.Bytes.canWrite_of_bytes
  intro i hi
  have e : top - BitVec.ofNat 64 c + BitVec.ofNat 64 i = top - BitVec.ofNat 64 (c - i) := by bv_omega
  rw [e]
  exact h _ (by omega) (by omega)

theorem canRead_below (m : Memory) (top : Addr) (B c n : Nat) (hc : n ≤ c) (hcB : c ≤ B)
    (hB : B ≤ top.toNat) (h : ∀ j, 0 < j → j ≤ B → m.canRead (top - BitVec.ofNat 64 j) 1 = true) :
    m.canRead (top - BitVec.ofNat 64 c) n = true := by
  apply Ssz.RISCV64.Bytes.canRead_of_bytes
  intro i hi
  have e : top - BitVec.ofNat 64 c + BitVec.ofNat 64 i = top - BitVec.ofNat 64 (c - i) := by bv_omega
  rw [e]
  exact h _ (by omega) (by omega)

/-- Byte grants of `[a, a + n)` give the range grant. -/
theorem canWrite_from (m : Memory) (a : Addr) (n : Nat)
    (h : ∀ i < n, m.canWrite (a + BitVec.ofNat 64 i) 1 = true) : m.canWrite a n = true :=
  Ssz.RISCV64.Bytes.canWrite_of_bytes m a n h

theorem canRead_from (m : Memory) (a : Addr) (n : Nat)
    (h : ∀ i < n, m.canRead (a + BitVec.ofNat 64 i) 1 = true) : m.canRead a n = true :=
  Ssz.RISCV64.Bytes.canRead_of_bytes m a n h

theorem allNoLazyFree_byte (m : Memory) : ∀ (a : Addr) (n : Nat), m.allNoLazyFree a n = true →
    ∀ i < n, m.allNoLazyFree (a + BitVec.ofNat 64 i) 1 = true
  | _, 0, _, i, hi => absurd hi (by omega)
  | a, n + 1, h, i, hi => by
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true] at h
    cases i with
    | zero => simp [Arm64.Memory.allNoLazyFree, h.1]
    | succ i =>
      have := allNoLazyFree_byte m (a + 1#64) n h.2 i (by omega)
      rwa [BitVec.add_assoc, show (1#64 : Addr) + BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 1) by
        rw [BitVec.add_comm, show (1#64 : Addr) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add]] at this

/-- A range read grant gives each byte's grant. -/
theorem canRead_byte (m : Memory) (a : Addr) (n : Nat) (h : m.canRead a n = true) (i : Nat) (hi : i < n) :
    m.canRead (a + BitVec.ofNat 64 i) 1 = true := by
  unfold Arm64.Memory.canRead at *
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨?_, allNoLazyFree_byte m a n h.2 i hi⟩
  apply (Crypto.ARM64.Imported.allPerm_true_iff m _ _ 1).mpr
  intro j hj
  have j0 : j = 0 := by omega
  subst j0
  simpa using (Crypto.ARM64.Imported.allPerm_true_iff m _ a n).mp h.1 i hi

/-- A sub-range of a read grant. -/
theorem canRead_sub (m : Memory) (a : Addr) (n k len : Nat) (h : m.canRead a n = true) (hk : k + len ≤ n) :
    m.canRead (a + BitVec.ofNat 64 k) len = true := by
  apply Ssz.RISCV64.Bytes.canRead_of_bytes
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact canRead_byte m a n h (k + i) (by omega)

end Ssz.RISCV64.Mem
