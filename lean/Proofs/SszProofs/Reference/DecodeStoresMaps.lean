import SszProofs.Reference.DecodeStoresLayout

/-!
Byte maps for the stores of a container: `orM` (the later map over the earlier), the
maps of the fixed fields (`fixMacc`) and of the variable fields' parts and `PartRef`s
(`varMacc`), in field order, and the image lemmas they need (`placeImage` over an empty
range, `place`, the caller's header).
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Proofs.Reference.DecodeComposes

abbrev Mp := Nat → Option UInt8

/-- The map `A` over the map `B`. -/
def orM (A B : Mp) : Mp := fun p => (A p).or (B p)

def noneM : Mp := fun _ => none

/-- No byte of `M` in `[lo, hi)`. -/
def Vanish (M : Mp) (lo hi : Nat) : Prop := ∀ p, lo ≤ p → p < hi → M p = none

theorem or_assoc' (a b c : Option UInt8) : (a.or b).or c = a.or (b.or c) := by cases a <;> rfl

theorem orM_assoc (A B C : Mp) (p : Nat) : orM (orM A B) C p = orM A (orM B C) p := or_assoc' _ _ _

theorem or_none (a : Option UInt8) : a.or none = a := by cases a <;> rfl

theorem realizes_orM {ws1 ws2 : List (Nat × ByteArray)} {T1 T2 : Mp} (h1 : Realizes ws1 T1) (h2 : Realizes ws2 T2) :
    Realizes (ws1 ++ ws2) (orM T2 T1) := realizes_append h1 h2

/-! ## Images as total functions -/

/-- The in-place image of `x` at node `j` (default when there is none). -/
def imgOfF (D : Descriptor) (j : Nat) (x : Value) : Image :=
  (fixedImage D (2 * (D.nodesCount - j) + 2) j x).getD default

/-- The part of `x` at node `j` and its count (default when there is none). -/
def partOf (D : Descriptor) (j : Nat) (x : Value) : Image × Nat :=
  (partImage D (2 * (D.nodesCount - j) + 2) j x).getD default

theorem imgOfF_of {D : Descriptor} {j : Nat} {x : Value} {img : Image} (h : ImgF D j x img) : imgOfF D j x = img := by
  unfold imgOfF; rw [h _ (Nat.le_refl _)]; rfl

theorem partOf_of {D : Descriptor} {j : Nat} {x : Value} {pc : Image × Nat} (h : ImgP D j x pc) :
    partOf D j x = pc := by
  unfold partOf; rw [h _ (by split <;> omega)]; rfl

/-! ## Field maps -/

/-- The fixed fields' images over `T`, in field order. -/
def fixMacc (D : Descriptor) (v : Nat) : Mp → List TypeField → List (Option Value) → Mp
  | T, f :: fs, some x :: sl => fixMacc D v (orM (imgT (v + f.memOffset) (imgOfF D f.node x)) T) fs sl
  | T, _ :: fs, none :: sl => fixMacc D v T fs sl
  | T, _, _ => T

/-- A variable field's part at `nx` and its `PartRef` (offset from `v`). -/
def varPiece (D : Descriptor) (v nx : Nat) (f : TypeField) (x : Value) : Mp :=
  orM (imgT nx (partOf D f.node x).1)
    (imgT (v + f.memOffset) (Image.data (partRefBytes (nx - v) (partOf D f.node x).2)))

/-- The variable fields' parts from `nx` and their `PartRef`s over `T`, in field order. -/
def varMacc (D : Descriptor) (v : Nat) : Mp → Nat → List TypeField → List Value → Mp
  | T, nx, f :: fs, x :: xs =>
    varMacc D v (orM (varPiece D v nx f x) T) (nx + roundUp8 (partOf D f.node x).1.size) fs xs
  | T, _, _, _ => T

theorem fixMacc_shift (D : Descriptor) (v : Nat) :
    ∀ (fs : List TypeField) (sl : List (Option Value)) (T : Mp),
      fixMacc D v T fs sl = orM (fixMacc D v noneM fs sl) T
  | f :: fs, some x :: sl, T => by
    simp only [fixMacc]
    rw [fixMacc_shift D v fs sl, fixMacc_shift D v fs sl (orM _ noneM)]
    funext p; simp only [orM, noneM, or_none, or_assoc']
  | _ :: fs, none :: sl, T => by simp only [fixMacc]; exact fixMacc_shift D v fs sl T
  | [], _, T => by funext p; simp [fixMacc, orM, noneM]
  | _ :: _, [], T => by funext p; simp [fixMacc, orM, noneM]

theorem varMacc_shift (D : Descriptor) (v : Nat) :
    ∀ (fs : List TypeField) (xs : List Value) (T : Mp) (nx : Nat),
      varMacc D v T nx fs xs = orM (varMacc D v noneM nx fs xs) T
  | f :: fs, x :: xs, T, nx => by
    simp only [varMacc]
    rw [varMacc_shift D v fs xs, varMacc_shift D v fs xs (orM _ noneM)]
    funext p; simp only [orM, noneM, or_none, or_assoc']
  | [], _, T, nx => by funext p; simp [varMacc, orM, noneM]
  | _ :: _, [], T, nx => by funext p; simp [varMacc, orM, noneM]

/-! ## Image lemmas -/

/-- Placing an image over bytes that hold nothing. -/
theorem imgT_placeImage (img src : Image) (off a : Nat) (hI : img.written.size = img.bytes.size)
    (hS : src.written.size = src.bytes.size) (h : off + src.size ≤ img.size)
    (hv : Vanish (imgT a img) (a + off) (a + off + src.size)) (p : Nat) :
    imgT a (img.placeImage off src) p = orM (imgT (a + off) src) (imgT a img) p := by
  unfold orM
  by_cases h1 : a + off ≤ p ∧ p < a + off + src.size
  · rw [hv p h1.1 h1.2, or_none]
    unfold imgT
    rw [if_pos (by omega), if_pos h1.1, cell_placeImage img off src hI hS h, if_pos (by omega)]
    congr 1; omega
  · have h2 : imgT (a + off) src p = none := by
      by_cases h3 : a + off ≤ p
      · exact imgT_ge src hS _ _ (by omega)
      · exact imgT_lt src _ _ (by omega)
    rw [h2]
    show _ = imgT a img p
    unfold imgT
    by_cases h3 : a ≤ p
    · rw [if_pos h3, if_pos h3, cell_placeImage img off src hI hS h, if_neg (by omega)]
    · rw [if_neg h3, if_neg h3]

/-- Placing written bytes. -/
theorem imgT_place (img : Image) (off : Nat) (src : ByteArray) (a : Nat) (hI : img.written.size = img.bytes.size)
    (h : off + src.size ≤ img.size) (p : Nat) :
    imgT a (img.place off src) p = orM (imgT (a + off) (Image.data src)) (imgT a img) p := by
  unfold orM imgT
  rw [cell_data]
  by_cases h3 : a ≤ p
  · rw [if_pos h3, if_pos h3, cell_place img off src hI h]
    by_cases h1 : off ≤ p - a ∧ p - a < off + src.size
    · rw [if_pos h1, if_pos (by omega), if_pos (by omega), show p - (a + off) = p - a - off by omega]; rfl
    · rw [if_neg h1]
      by_cases h4 : a + off ≤ p
      · rw [if_pos h4, if_neg (by omega)]; rfl
      · rw [if_neg h4]; rfl
  · rw [if_neg h3, if_neg h3, if_neg (by omega)]; rfl

theorem setf (k : Nat) : ∀ (l : List Nat) (arr : Array Bool),
    (l.foldl (fun w j => w.set! j false) arr)[k]?.getD false = if k ∈ l then false else arr[k]?.getD false
  | [], arr => by simp
  | j :: l, arr => by
    rw [List.foldl_cons, setf k l]
    simp only [List.mem_cons]
    by_cases h1 : k ∈ l
    · simp [h1]
    · rw [if_neg h1]
      show (arr.setIfInBounds j false)[k]?.getD false = _
      rw [Array.getElem?_setIfInBounds]
      by_cases h2 : j = k
      · subst h2; simp; split <;> rfl
      · simp [h2, Ne.symm h2, h1]

/-- The caller's header: the first 8 bytes not written. -/
theorem cell_keepHeader (img : Image) (k : Nat) : cell (keepHeader img) k = if k < 8 then none else cell img k := by
  unfold cell W keepHeader
  dsimp only
  rw [setf k (List.range 8) img.written]
  by_cases h : k < 8
  · rw [if_pos (List.mem_range.mpr h), if_pos h]; rfl
  · rw [if_neg (fun hm => h (List.mem_range.mp hm)), if_neg h]

theorem keepHeader_size (img : Image) : (keepHeader img).size = img.size := by
  unfold keepHeader Image.size; dsimp only

end Ssz.Proofs.Reference.DecodeStores
