import SszProofs.X86_64.ssz_level_root.Mid
import SszProofs.Reference.LevelWalk

/-! The 32 mix-in bytes the mix block stores at `SP + 16`: the length as a u64 and three
zero words are `mixinBytes length` (`Reference.LevelWalk`). -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference

theorem store_byte (M : Mem) (A v : Val) (k : Nat) (hk : k < 8) :
    (M.writeSize .q A v).read (A + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8 := by
  simp only [Mem.writeSize, Size.bytes]
  exact writeN_read_inside _ _ _ 8 k hk (Nat.le_refl _)

theorem byte_of_u64 (len : Nat) (hl : len < 2 ^ 64) (k : Nat) (hk : k < 8) :
    ((BitVec.ofNat 64 len >>> (8 * k)).setWidth 8 : BitVec 8) = BitVec.ofNat 8 (len / 256 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hl, Nat.shiftRight_eq_div_pow, show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul]]

/-- The memory of four 8-byte stores at `A`: `len` then three zero words. -/
def mixMem (M : Mem) (A len : Nat) : Mem :=
  (((M.writeSize .q (nv A) (nv len)).writeSize .q (nv (A + 8)) 0).writeSize .q (nv (A + 16)) 0).writeSize .q
    (nv (A + 24)) 0

theorem mixMem_byte (M : Mem) (A len : Nat) (hA : A + 32 ≤ 2 ^ 64) (hl : len < 2 ^ 64) (t : Nat) (ht : t < 32) :
    (⟨(mixMem M A len).read (addr (A + t))⟩ : UInt8) = (if t < 8 then UInt8.ofNat (len / 256 ^ t) else 0) := by
  unfold mixMem
  have pos (k j : Nat) (hj : j < 8) (hk : A + t = A + k + j) : addr (A + t) = nv (A + k) + BitVec.ofNat 64 j := by
    rw [hk, ← BitVec.ofNat_add]
  by_cases h1 : t < 8
  · have p0 : addr (A + t) = nv A + BitVec.ofNat 64 t := by rw [← BitVec.ofNat_add]
    rw [if_pos h1, p0,
      store_nat_outside _ _ (by omega) _ _ (by rw [← p0, toNat_ofNat_lt (by omega)]; omega),
      store_nat_outside _ _ (by omega) _ _ (by rw [← p0, toNat_ofNat_lt (by omega)]; omega),
      store_nat_outside _ _ (by omega) _ _ (by rw [← p0, toNat_ofNat_lt (by omega)]; omega),
      store_byte _ _ _ t h1, byte_of_u64 len hl t h1]
    rfl
  · rw [if_neg h1]
    have z : ∀ (M' : Mem) (k : Nat), k < 8 → (⟨(M'.writeSize .q (nv (A + (t - k))) 0).read (nv (A + (t - k)) + BitVec.ofNat 64 k)⟩ : UInt8) = 0 := by
      intro M' k hk
      rw [store_byte _ _ _ k hk]
      have z0 : ((0 : Val) >>> (8 * k)).setWidth 8 = (0 : BitVec 8) := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [z0]; rfl
    by_cases h2 : t < 16
    · rw [pos 8 (t - 8) (by omega) (by omega),
        store_nat_outside _ _ (by omega) _ _ (by rw [← pos 8 (t - 8) (by omega) (by omega), toNat_ofNat_lt (by omega)]; omega),
        store_nat_outside _ _ (by omega) _ _ (by rw [← pos 8 (t - 8) (by omega) (by omega), toNat_ofNat_lt (by omega)]; omega)]
      rw [show A + 8 = A + (t - (t - 8)) by omega]
      exact z _ _ (by omega)
    · by_cases h3 : t < 24
      · rw [pos 16 (t - 16) (by omega) (by omega),
          store_nat_outside _ _ (by omega) _ _ (by rw [← pos 16 (t - 16) (by omega) (by omega), toNat_ofNat_lt (by omega)]; omega)]
        rw [show A + 16 = A + (t - (t - 16)) by omega]
        exact z _ _ (by omega)
      · rw [pos 24 (t - 24) (by omega) (by omega)]
        rw [show A + 24 = A + (t - (t - 24)) by omega]
        exact z _ _ (by omega)


theorem mixMem_root (M : Mem) (A len : Nat) (hA : A + 32 ≤ 2 ^ 64) (hl : len < 2 ^ 64) :
    rootAt (fun p => (mixMem M A len).read p) A = Ssz.Reference.mixinBytes len := by
  have key : ∀ t, t < 32 → byteAt (fun p => (mixMem M A len).read p) (A + t) =
      (if t < 8 then UInt8.ofNat (len / 256 ^ t) else 0) := fun t ht => by
    unfold byteAt mixMem
    show (⟨_⟩ : UInt8) = _
    exact mixMem_byte M A len hA hl t ht
  unfold rootAt bytesAt Ssz.Reference.mixinBytes
  rw [List.map_congr_left (fun t ht => key t (List.mem_range.mp ht))]

end Ssz.X86_64.ssz_level_root
