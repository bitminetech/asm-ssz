import X86.Semantics

/-! Byte-level frame lemmas for `Mem.writeN` and `Mem.readN`. A region is a
start address and a byte count; `p` lies in it when `(p - a).toNat < n`,
which needs no wrap-around side condition. -/
namespace Ssz.X86_64
open X86

theorem delta_toNat (p a : BitVec 64) : (p - a).toNat = (2 ^ 64 - a.toNat + p.toNat) % 2 ^ 64 :=
  BitVec.toNat_sub p a

theorem sub_succ_toNat (p a : BitVec 64) (h : 1 ≤ (p - a).toNat) :
    (p - (a + 1)).toNat = (p - a).toNat - 1 := by
  rw [delta_toNat] at h ⊢
  rw [delta_toNat, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
  have := a.isLt; have := p.isLt
  omega

theorem ne_of_delta {p a : BitVec 64} (h : 1 ≤ (p - a).toNat) : p ≠ a := by
  intro e; subst e; simp at h

theorem writeN_read_outside (m : Mem) (a v p : BitVec 64) (n : Nat) (h : n ≤ (p - a).toNat) :
    (m.writeN a v n).read p = m.read p := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.writeN]
    rw [ih _ _ _ (by rw [sub_succ_toNat p a (by omega)]; omega)]
    exact Mem.read_write_ne _ _ _ _ (ne_of_delta (by omega))

theorem writeN_read_inside (m : Mem) (a v : BitVec 64) (n k : Nat) (hk : k < n) (hn : n ≤ 8) :
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8 := by
  induction n generalizing m a v k with
  | zero => omega
  | succ n ih =>
    simp only [Mem.writeN]
    cases k with
    | zero =>
      rw [writeN_read_outside]
      · simp
      · rw [delta_toNat, BitVec.toNat_add, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          BitVec.toNat_ofNat]
        have := a.isLt
        omega
    | succ k =>
      have e : a + BitVec.ofNat 64 (k + 1) = (a + 1) + BitVec.ofNat 64 k := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e, ih _ _ _ _ (by omega) (by omega)]
      ext i hi
      simp only [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight]
      congr 1; omega

theorem readN_byte (m : Mem) (b : BitVec 64) (n k : Nat) (hk : k < n) (hn : n ≤ 8) :
    ((m.readN b n) >>> (8 * k)).setWidth 8 = m.read (b + BitVec.ofNat 64 k) := by
  induction n generalizing b k with
  | zero => omega
  | succ n ih =>
    simp only [Mem.readN]
    cases k with
    | zero =>
      ext i hi
      simp
    | succ k =>
      have e : b + BitVec.ofNat 64 (k + 1) = (b + 1) + BitVec.ofNat 64 k := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e, ← ih (b + 1) k (by omega) (by omega)]
      ext i hi
      simp only [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
      have : 8 * (k + 1) + i = 8 * k + i + 8 := by omega
      simp [this]
      omega

/-- A 64-bit store of a 64-bit load copies the eight bytes. -/
theorem store_load_byte (m src : Mem) (a b : BitVec 64) (k : Nat) (hk : k < 8) :
    (m.writeSize .q a (src.readSize .q b)).read (a + BitVec.ofNat 64 k) = src.read (b + BitVec.ofNat 64 k) := by
  simp only [Mem.writeSize, Mem.readSize, Size.bytes]
  rw [writeN_read_inside _ _ _ 8 k hk (Nat.le_refl _), readN_byte _ _ 8 k hk (Nat.le_refl _)]

theorem store_outside (m : Mem) (a v p : BitVec 64) (h : 8 ≤ (p - a).toNat) :
    (m.writeSize .q a v).read p = m.read p :=
  writeN_read_outside m a v p 8 h

/-- A 64-bit load reads only its eight bytes. -/
theorem load_congr (m m' : Mem) (b : BitVec 64)
    (h : ∀ k < 8, m.read (b + BitVec.ofNat 64 k) = m'.read (b + BitVec.ofNat 64 k)) :
    m.readSize .q b = m'.readSize .q b :=
  Mem.readN_congr m m' b 8 h

theorem load_store (m : Mem) (a v : BitVec 64) : (m.writeSize .q a v).readSize .q a = v := by
  have bytes : ∀ k < 8, ((m.writeSize .q a v).readSize .q a >>> (8 * k)).setWidth 8 = (v >>> (8 * k)).setWidth 8 := by
    intro k hk
    simp only [Mem.readSize, Size.bytes]
    rw [readN_byte _ _ 8 k hk (Nat.le_refl _)]
    exact writeN_read_inside _ _ _ 8 k hk (Nat.le_refl _)
  ext i hi
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (bytes (i / 8) (by omega))
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight] at this
  have e : 8 * (i / 8) + i % 8 = i := by omega
  simp only [e, show i % 8 < 8 by omega, decide_true, Bool.true_and] at this
  simpa [BitVec.getElem_eq_testBit_toNat, BitVec.getLsbD] using this

end Ssz.X86_64
