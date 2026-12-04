import SszProofs.Reference.FrameContractRoot

/-!
Call-site lemmas, part 0: range arithmetic that every call site uses.

- `within_mono`: a byte of a sub-range is a byte of the range;
- `apart_mono`, `apart_comm`: `Apart` of sub-ranges;
- `levelAt_of_holds`: a `Level` buffer that holds `l` reads back as `l`;
- `notWithin_of_apart`: a byte of one range is not a byte of a range apart from it.
-/
namespace Ssz.Proofs.Reference.CallSite

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0

theorem within_mono {a n b k : Nat} {p : Address} (h1 : b ≤ a) (h2 : a + n ≤ b + k) (h : Within a n p) :
    Within b k p := by
  unfold Within at *; omega

/-- A sub-range of a range apart from `[c, c + j)` is apart from it. -/
theorem apart_mono {a n b k c j : Nat} (h1 : b ≤ a) (h2 : a + n ≤ b + k) (h : Apart b k c j) : Apart a n c j := by
  unfold Apart at *; omega

theorem apart_comm {a n b k : Nat} (h : Apart a n b k) : Apart b k a n := by
  unfold Apart at *; omega

theorem apart_mono2 {a n b k c j d i : Nat} (h1 : b ≤ a) (h2 : a + n ≤ b + k) (h3 : d ≤ c) (h4 : c + j ≤ d + i)
    (h : Apart b k d i) : Apart a n c j := by
  unfold Apart at *; omega

theorem notWithin_of_apart {a n b k : Nat} {p : Address} (h : Apart a n b k) (hp : Within a n p) : ¬Within b k p := by
  unfold Apart Within at *; omega

theorem levelAt_of_holds {m : Memory} {a : Nat} {l : Level} (h : HoldsLevel m a l) : levelAt m a = l := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  unfold levelAt
  rw [h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2, h9.2]

/-- `ApartFromShared` from the four separate facts. -/
theorem apartFromShared_mk {m : Memory} {c d w n : Nat} (h1 : Apart w n d (descriptorAt m d).size)
    (h2 : Apart w n c 64) (h3 : Apart w n (ctxSha m c) 88) (h4 : Apart w n (ctxZero m c) (65 * 32)) :
    ApartFromShared m c d w n := ⟨h1, h2, h3, h4⟩

/-- A sub-range of a range that is `ApartFromShared` is `ApartFromShared`. -/
theorem apartFromShared_mono {m : Memory} {c d w n v k : Nat} (h1 : v ≤ w) (h2 : w + n ≤ v + k)
    (h : ApartFromShared m c d v k) : ApartFromShared m c d w n :=
  ⟨apart_mono h1 h2 h.1, apart_mono h1 h2 h.2.1, apart_mono h1 h2 h.2.2.1, apart_mono h1 h2 h.2.2.2⟩

/-- A sub-range of a range apart from a value is apart from it. -/
theorem apartFromValue_mono {D : Descriptor} {m : Memory} {i : Nat} {s : SlotRef} {w n v k : Nat}
    (h1 : v ≤ w) (h2 : w + n ≤ v + k) (h : ApartFromValue D m i s v k) : ApartFromValue D m i s w n :=
  fun p hp hw => h p hp (within_mono h1 h2 hw)

/-- The root of a valid descriptor has at most 12 levels (`DescriptorValid`), in the form
of the levels conjunct of the L0 entries. -/
theorem root_levels_le (m : Memory) (d : Nat) (hv : DescriptorValid m d) :
    ((Builder.info (descriptorAt m d) (descriptorAt m d).fuel (descriptorAt m d).root).map (·.levels)).getD 0 ≤
      Builder.maxLevels := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨x, hx, hle⟩, _⟩ := hv
  rw [hx]; exact hle

end Ssz.Proofs.Reference.CallSite
