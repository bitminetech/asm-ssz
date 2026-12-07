import SszProofs.Reference.DecodeWalkLink

/-!
Base of the stores part of `DecodeComposes` (Phase B): what the walk's stores leave
in memory, byte by byte, against the bytes and mask of an `Image`.

- `cell img k`: the byte the image fixes at offset `k` when it is written there, else none.
- `imgT a img`: the same at address `a + k`.
- `Realizes ws T`: the last store at each address is exactly `T` there (none: no store).
- `Good img`: the mask is as long as the bytes and each byte not written is 0.

The lemmas give `cell` of each image constructor (`zeros`, `data`, `append`, `place`,
`placeImage`, `pad8`) and keep `Good`.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.DecodeWalk

/-! ## Byte and mask access -/

theorem ba_ge (b : ByteArray) (k : Nat) (h : b.size ≤ k) : b[k]! = 0 := by
  rw [getElem!_neg b k (by omega)]; rfl

theorem ba_append (a b : ByteArray) (k : Nat) :
    (a ++ b)[k]! = if k < a.size then a[k]! else b[k - a.size]! := by
  split
  · rename_i h
    rw [getElem!_pos (a ++ b) k (by rw [ByteArray.size_append]; omega), ByteArray.getElem_append_left h,
      getElem!_pos a k h]
  · rename_i h
    by_cases h2 : k < a.size + b.size
    · rw [getElem!_pos (a ++ b) k (by rw [ByteArray.size_append]; omega),
        ByteArray.getElem_append_right (by omega), getElem!_pos b (k - a.size) (by omega)]
    · rw [ba_ge _ _ (by rw [ByteArray.size_append]; omega), ba_ge _ _ (by omega)]

theorem ba_extract (b : ByteArray) (s t k : Nat) :
    (b.extract s t)[k]! = if k < min t b.size - s then b[s + k]! else 0 := by
  split
  · rename_i h
    rw [getElem!_pos _ k (by rw [ByteArray.size_extract]; exact h), ByteArray.getElem_extract,
      getElem!_pos b (s + k) (by omega)]
  · rename_i h
    rw [ba_ge _ _ (by rw [ByteArray.size_extract]; omega)]

/-- The mask at `k` (false past its end). -/
def W (img : Image) (k : Nat) : Bool := img.written[k]?.getD false

theorem arr_append (xs ys : Array Bool) (k : Nat) :
    (xs ++ ys)[k]?.getD false = if k < xs.size then xs[k]?.getD false else ys[k - xs.size]?.getD false := by
  split
  · rename_i h; rw [Array.getElem?_append_left h]
  · rename_i h; rw [Array.getElem?_append_right (by omega)]

theorem arr_extract (xs : Array Bool) (s t k : Nat) :
    (xs.extract s t)[k]?.getD false = if k < min t xs.size - s then xs[s + k]?.getD false else false := by
  rw [Array.getElem?_extract]; split <;> rfl

theorem arr_replicate (n k : Nat) (v : Bool) :
    (Array.replicate n v)[k]?.getD false = if k < n then v else false := by
  rw [Array.getElem?_replicate]; split <;> rfl

theorem arr_ge (xs : Array Bool) (k : Nat) (h : xs.size ≤ k) : xs[k]?.getD false = false := by
  rw [Array.getElem?_eq_none (by omega)]; rfl

/-! ## Cells -/

/-- The byte the image fixes at offset `k`: its byte when written there, else none. -/
def cell (img : Image) (k : Nat) : Option UInt8 := if W img k = true then some img.bytes[k]! else none

/-- The bytes an image at `a` fixes, by address. -/
def imgT (a : Nat) (img : Image) (p : Nat) : Option UInt8 := if a ≤ p then cell img (p - a) else none

/-- A well-made image: the mask as long as the bytes, each byte not written 0. -/
def Good (img : Image) : Prop :=
  img.written.size = img.bytes.size ∧ ∀ k, W img k = false → img.bytes[k]! = 0

theorem W_ge (img : Image) (h : img.written.size = img.bytes.size) (k : Nat) (hk : img.size ≤ k) :
    W img k = false := arr_ge _ _ (by unfold Image.size at hk; omega)

theorem cell_ge (img : Image) (h : img.written.size = img.bytes.size) (k : Nat) (hk : img.size ≤ k) :
    cell img k = none := by
  unfold cell; rw [W_ge img h k hk]; rfl

/-! ### Constructors -/

theorem W_zeros (n k : Nat) : W (Image.zeros n) k = false := by
  unfold W Image.zeros; dsimp only; rw [arr_replicate]; split <;> rfl

theorem cell_zeros (n k : Nat) : cell (Image.zeros n) k = none := by
  unfold cell; rw [W_zeros]; rfl

theorem good_zeros (n : Nat) : Good (Image.zeros n) := by
  refine ⟨by simp [Image.zeros, ← ByteArray.size_data], fun k _ => ?_⟩
  unfold Image.zeros; dsimp only
  by_cases hk : k < n
  · rw [getElem!_pos _ k (by simp [← ByteArray.size_data]; exact hk)]
    simp [ByteArray.getElem_eq_getElem_data]
  · rw [ba_ge _ _ (by simp [← ByteArray.size_data]; omega)]

theorem W_data (b : ByteArray) (k : Nat) : W (Image.data b) k = decide (k < b.size) := by
  unfold W Image.data; dsimp only; rw [arr_replicate]; split <;> simp_all

theorem cell_data (b : ByteArray) (k : Nat) : cell (Image.data b) k = if k < b.size then some b[k]! else none := by
  unfold cell; rw [W_data]
  by_cases hk : k < b.size
  · rw [if_pos (decide_eq_true hk), if_pos hk]; rfl
  · rw [if_neg (by simpa using hk), if_neg hk]

theorem good_data (b : ByteArray) : Good (Image.data b) := by
  refine ⟨by simp [Image.data], fun k hk => ?_⟩
  rw [W_data] at hk
  exact ba_ge b k (by simpa using hk)

theorem W_append (A B : Image) (hA : A.written.size = A.bytes.size) (k : Nat) :
    W (A.append B) k = if k < A.size then W A k else W B (k - A.size) := by
  unfold W Image.append Image.size; dsimp only; rw [arr_append, hA]

theorem bytes_append (A B : Image) (k : Nat) :
    (A.append B).bytes[k]! = if k < A.size then A.bytes[k]! else B.bytes[k - A.size]! := by
  unfold Image.append Image.size; dsimp only; rw [ba_append]

theorem cell_append (A B : Image) (hA : A.written.size = A.bytes.size) (k : Nat) :
    cell (A.append B) k = if k < A.size then cell A k else cell B (k - A.size) := by
  unfold cell; rw [W_append A B hA, bytes_append]; split <;> rfl

theorem good_append (A B : Image) (hA : Good A) (hB : Good B) : Good (A.append B) := by
  refine ⟨by simp [Image.append, hA.1, hB.1], fun k hk => ?_⟩
  rw [W_append A B hA.1] at hk
  rw [bytes_append]
  split
  · rename_i h; rw [if_pos h] at hk; exact hA.2 k hk
  · rename_i h; rw [if_neg h] at hk; exact hB.2 _ hk

theorem W_place (img : Image) (off : Nat) (src : ByteArray) (hI : img.written.size = img.bytes.size)
    (h : off + src.size ≤ img.size) (k : Nat) :
    W (img.place off src) k = if off ≤ k ∧ k < off + src.size then true else W img k := by
  unfold W Image.place; dsimp only
  simp only [Image.size] at h ⊢
  rw [arr_append, arr_append, Array.size_append, Array.size_extract, Array.size_replicate, arr_extract,
    arr_replicate, arr_extract]
  have e1 : min off img.written.size - 0 = off := by omega
  have e2 : min img.bytes.size img.written.size - (off + src.size) = img.bytes.size - (off + src.size) := by omega
  rw [e1, e2]
  by_cases h1 : k < off
  · have c1 : k < off + src.size := by omega
    have c2 : ¬(off ≤ k ∧ k < off + src.size) := by omega
    erw [if_neg c2]; simp only [c1, h1, if_true, if_false, Nat.zero_add]
  · by_cases h2 : k < off + src.size
    · have c2 : off ≤ k ∧ k < off + src.size := by omega
      have c3 : k - off < src.size := by omega
      erw [if_pos c2]; simp only [h1, h2, c3, if_true, if_false]
    · have c2 : ¬(off ≤ k ∧ k < off + src.size) := by omega
      erw [if_neg c2]; simp only [h2, if_false]
      by_cases h3 : k < img.written.size
      · have c3 : k - (off + src.size) < img.bytes.size - (off + src.size) := by omega
        rw [if_pos c3, show off + src.size + (k - (off + src.size)) = k by omega]
      · have c3 : ¬(k - (off + src.size) < img.bytes.size - (off + src.size)) := by omega
        rw [if_neg c3, arr_ge _ _ (by omega)]

theorem bytes_place (img : Image) (off : Nat) (src : ByteArray) (h : off + src.size ≤ img.size) (k : Nat) :
    (img.place off src).bytes[k]! = if off ≤ k ∧ k < off + src.size then src[k - off]! else img.bytes[k]! := by
  unfold Image.place; dsimp only
  simp only [Image.size] at h ⊢
  rw [ba_append, ba_append, ByteArray.size_append, ByteArray.size_extract, ba_extract, ba_extract]
  have e1 : min off img.bytes.size - 0 = off := by omega
  have e2 : min img.bytes.size img.bytes.size - (off + src.size) = img.bytes.size - (off + src.size) := by omega
  rw [e1, e2]
  by_cases h1 : k < off
  · have c1 : k < off + src.size := by omega
    have c2 : ¬(off ≤ k ∧ k < off + src.size) := by omega
    erw [if_neg c2]; simp only [c1, h1, if_true, if_false, Nat.zero_add]
  · by_cases h2 : k < off + src.size
    · have c2 : off ≤ k ∧ k < off + src.size := by omega
      erw [if_pos c2]; simp only [h1, h2, if_true, if_false]
    · have c2 : ¬(off ≤ k ∧ k < off + src.size) := by omega
      erw [if_neg c2]; simp only [h2, if_false]
      by_cases h3 : k < img.bytes.size
      · have c3 : k - (off + src.size) < img.bytes.size - (off + src.size) := by omega
        rw [if_pos c3, show off + src.size + (k - (off + src.size)) = k by omega]
      · have c3 : ¬(k - (off + src.size) < img.bytes.size - (off + src.size)) := by omega
        rw [if_neg c3, ba_ge _ _ (by omega)]

theorem cell_place (img : Image) (off : Nat) (src : ByteArray) (hI : img.written.size = img.bytes.size)
    (h : off + src.size ≤ img.size) (k : Nat) :
    cell (img.place off src) k = if off ≤ k ∧ k < off + src.size then some src[k - off]! else cell img k := by
  unfold cell; rw [W_place img off src hI h, bytes_place img off src h]
  split <;> rfl

theorem size_place (img : Image) (off : Nat) (src : ByteArray) (h : off + src.size ≤ img.size) :
    (img.place off src).size = img.size := by
  unfold Image.place Image.size; dsimp only; unfold Image.size at h
  simp only [ByteArray.size_append, ByteArray.size_extract]; omega

theorem good_place (img : Image) (off : Nat) (src : ByteArray) (hI : Good img) (h : off + src.size ≤ img.size) :
    Good (img.place off src) := by
  refine ⟨?_, fun k hk => ?_⟩
  · unfold Image.place; dsimp only; unfold Image.size at h
    simp only [Array.size_append, Array.size_extract, Array.size_replicate, ByteArray.size_append,
      ByteArray.size_extract, hI.1]
  · rw [W_place img off src hI.1 h] at hk
    rw [bytes_place img off src h]
    split
    · rename_i h1; rw [if_pos h1] at hk; cases hk
    · rename_i h1; rw [if_neg h1] at hk; exact hI.2 k hk

theorem W_placeImage (img : Image) (off : Nat) (src : Image) (hI : img.written.size = img.bytes.size)
    (hS : src.written.size = src.bytes.size) (h : off + src.size ≤ img.size) (k : Nat) :
    W (img.placeImage off src) k = if off ≤ k ∧ k < off + src.size then W src (k - off) else W img k := by
  unfold W Image.placeImage; dsimp only
  simp only [Image.size] at h ⊢
  rw [arr_append, arr_append, Array.size_append, Array.size_extract, arr_extract, arr_extract, hS]
  have e1 : min off img.written.size - 0 = off := by omega
  have e2 : min img.bytes.size img.written.size - (off + src.bytes.size) =
      img.bytes.size - (off + src.bytes.size) := by omega
  rw [e1, e2]
  by_cases h1 : k < off
  · have c1 : k < off + src.bytes.size := by omega
    have c2 : ¬(off ≤ k ∧ k < off + src.bytes.size) := by omega
    erw [if_neg c2]; simp only [c1, h1, if_true, if_false, Nat.zero_add]
  · by_cases h2 : k < off + src.bytes.size
    · have c2 : off ≤ k ∧ k < off + src.bytes.size := by omega
      erw [if_pos c2]; simp only [h1, h2, if_true, if_false]
    · have c2 : ¬(off ≤ k ∧ k < off + src.bytes.size) := by omega
      erw [if_neg c2]; simp only [h2, if_false]
      by_cases h3 : k < img.written.size
      · have c3 : k - (off + src.bytes.size) < img.bytes.size - (off + src.bytes.size) := by omega
        rw [if_pos c3, show off + src.bytes.size + (k - (off + src.bytes.size)) = k by omega]
      · have c3 : ¬(k - (off + src.bytes.size) < img.bytes.size - (off + src.bytes.size)) := by omega
        rw [if_neg c3, arr_ge _ _ (by omega)]

theorem bytes_placeImage (img : Image) (off : Nat) (src : Image) (h : off + src.size ≤ img.size) (k : Nat) :
    (img.placeImage off src).bytes[k]! =
      if off ≤ k ∧ k < off + src.size then src.bytes[k - off]! else img.bytes[k]! := by
  unfold Image.placeImage; dsimp only
  simp only [Image.size] at h ⊢
  rw [ba_append, ba_append, ByteArray.size_append, ByteArray.size_extract, ba_extract, ba_extract]
  have e1 : min off img.bytes.size - 0 = off := by omega
  have e2 : min img.bytes.size img.bytes.size - (off + src.bytes.size) =
      img.bytes.size - (off + src.bytes.size) := by omega
  rw [e1, e2]
  by_cases h1 : k < off
  · have c1 : k < off + src.bytes.size := by omega
    have c2 : ¬(off ≤ k ∧ k < off + src.bytes.size) := by omega
    erw [if_neg c2]; simp only [c1, h1, if_true, if_false, Nat.zero_add]
  · by_cases h2 : k < off + src.bytes.size
    · have c2 : off ≤ k ∧ k < off + src.bytes.size := by omega
      erw [if_pos c2]; simp only [h1, h2, if_true, if_false]
    · have c2 : ¬(off ≤ k ∧ k < off + src.bytes.size) := by omega
      erw [if_neg c2]; simp only [h2, if_false]
      by_cases h3 : k < img.bytes.size
      · have c3 : k - (off + src.bytes.size) < img.bytes.size - (off + src.bytes.size) := by omega
        rw [if_pos c3, show off + src.bytes.size + (k - (off + src.bytes.size)) = k by omega]
      · have c3 : ¬(k - (off + src.bytes.size) < img.bytes.size - (off + src.bytes.size)) := by omega
        rw [if_neg c3, ba_ge _ _ (by omega)]

theorem cell_placeImage (img : Image) (off : Nat) (src : Image) (hI : img.written.size = img.bytes.size)
    (hS : src.written.size = src.bytes.size) (h : off + src.size ≤ img.size) (k : Nat) :
    cell (img.placeImage off src) k = if off ≤ k ∧ k < off + src.size then cell src (k - off) else cell img k := by
  unfold cell; rw [W_placeImage img off src hI hS h, bytes_placeImage img off src h]
  split <;> rfl

theorem good_placeImage (img : Image) (off : Nat) (src : Image) (hI : Good img) (hS : Good src)
    (h : off + src.size ≤ img.size) : Good (img.placeImage off src) := by
  refine ⟨?_, fun k hk => ?_⟩
  · unfold Image.placeImage; dsimp only; unfold Image.size at h
    simp only [Array.size_append, Array.size_extract, ByteArray.size_append, ByteArray.size_extract, hI.1, hS.1]
  · rw [W_placeImage img off src hI.1 hS.1 h] at hk
    rw [bytes_placeImage img off src h]
    split
    · rename_i h1; rw [if_pos h1] at hk; exact hS.2 _ hk
    · rename_i h1; rw [if_neg h1] at hk; exact hI.2 k hk

theorem cell_pad8 (img : Image) (hI : img.written.size = img.bytes.size) (k : Nat) :
    cell img.pad8 k = cell img k := by
  unfold Image.pad8
  rw [cell_append _ _ hI, cell_zeros]
  split
  · rfl
  · rename_i h; rw [cell_ge img hI k (by omega)]

theorem good_pad8 (img : Image) (hI : Good img) : Good img.pad8 :=
  good_append _ _ hI (good_zeros _)

/-! ## Stores -/

theorem lastStore_append (ws1 ws2 : List (Nat × ByteArray)) (p : Nat) :
    lastStore (ws1 ++ ws2) p = (lastStore ws2 p).or (lastStore ws1 p) := by
  induction ws1 with
  | nil => simp [lastStore]
  | cons w ws1 ih =>
    obtain ⟨a, b⟩ := w
    simp only [List.cons_append, lastStore, ih]
    cases lastStore ws2 p <;> simp

theorem lastStore_single (a : Nat) (b : ByteArray) (p : Nat) :
    lastStore [(a, b)] p = if a ≤ p ∧ p < a + b.size then some b[p - a]! else none := by
  simp [lastStore]

/-- The last store at each address is exactly `T` there. -/
def Realizes (ws : List (Nat × ByteArray)) (T : Nat → Option UInt8) : Prop := ∀ p, lastStore ws p = T p

theorem realizes_nil : Realizes [] (fun _ => none) := fun _ => rfl

theorem realizes_append {ws1 ws2 : List (Nat × ByteArray)} {T1 T2 : Nat → Option UInt8}
    (h1 : Realizes ws1 T1) (h2 : Realizes ws2 T2) : Realizes (ws1 ++ ws2) (fun p => (T2 p).or (T1 p)) := by
  intro p; rw [lastStore_append, h1, h2]

theorem realizes_single (a : Nat) (b : ByteArray) : Realizes [(a, b)] (imgT a (Image.data b)) := by
  intro p
  rw [lastStore_single]
  unfold imgT
  rw [cell_data]
  by_cases h1 : a ≤ p
  · rw [if_pos h1]
    by_cases h2 : p - a < b.size
    · rw [if_pos ⟨h1, by omega⟩, if_pos h2]
    · rw [if_neg (by omega), if_neg h2]
  · rw [if_neg (by omega), if_neg h1]

theorem realizes_congr {ws : List (Nat × ByteArray)} {T T' : Nat → Option UInt8} (h : Realizes ws T)
    (he : ∀ p, T p = T' p) : Realizes ws T' := fun p => (h p).trans (he p)

/-- What a store list realizing an image at `a` says of memory. -/
theorem holdsWritten_of (m' : Memory) (ws : List (Nat × ByteArray)) (a : Nat) (img : Image)
    (hm : HoldsStores m' ws) (hr : Realizes ws (imgT a img)) (hI : img.written.size = img.bytes.size) :
    HoldsWritten m' a img := by
  intro k _ hw
  apply hm
  rw [hr (a + k)]
  unfold imgT cell W
  rw [if_pos (by omega), show a + k - a = k by omega, if_pos hw]

/-- Every byte of a good image at `a` from the stores, padding 0. -/
theorem getD_of (ws : List (Nat × ByteArray)) (a : Nat) (img : Image) (hr : Realizes ws (imgT a img))
    (hg : Good img) (k : Nat) : (lastStore ws (a + k)).getD 0 = img.bytes[k]! := by
  rw [hr (a + k)]
  unfold imgT cell
  rw [if_pos (by omega), show a + k - a = k by omega]
  cases hw : W img k
  · rw [hg.2 k hw]; rfl
  · rfl

end Ssz.Proofs.Reference.DecodeStores
