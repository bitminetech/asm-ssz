import SszProofs.Reference.DecodeStoresBase

/-!
Image algebra for the stores part of `DecodeComposes`: `imgT` of an appended image and
of a concatenation, and `Good` of a concatenation.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference

theorem append_assoc' (A B C : Image) : (A.append B).append C = A.append (B.append C) := by
  simp [Image.append, ByteArray.append_assoc, Array.append_assoc]

theorem zeros0_append (A : Image) : (Image.zeros 0).append A = A := by
  cases A
  simp only [Image.append, Image.zeros, Image.mk.injEq]
  constructor
  · show ByteArray.empty ++ _ = _; exact ByteArray.empty_append
  · simp

theorem foldl_append (l : List Image) : ∀ (A : Image), l.foldl Image.append A = A.append (Image.concat l) := by
  induction l with
  | nil =>
    intro A
    simp only [List.foldl_nil, Image.concat]
    cases A
    simp only [Image.append, Image.zeros, Image.mk.injEq]
    constructor
    · show _ = _ ++ ByteArray.empty; exact ByteArray.append_empty.symm
    · simp
  | cons x rest ih =>
    intro A
    simp only [List.foldl_cons, Image.concat]
    rw [ih, ih (Image.zeros 0 |>.append x), zeros0_append, append_assoc']

theorem concat_cons (x : Image) (rest : List Image) : Image.concat (x :: rest) = x.append (Image.concat rest) := by
  show List.foldl Image.append (Image.zeros 0) (x :: rest) = _
  rw [List.foldl_cons, foldl_append, zeros0_append]

theorem concat_nil : Image.concat [] = Image.zeros 0 := rfl

theorem good_concat : ∀ (imgs : List Image), (∀ x ∈ imgs, Good x) → Good (Image.concat imgs)
  | [], _ => good_zeros 0
  | x :: rest, h => by
    rw [concat_cons]
    exact good_append _ _ (h x (List.mem_cons_self ..)) (good_concat rest (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- An appended image at `a`: the second part at `a + A.size`, over the first. -/
theorem imgT_append (A B : Image) (hA : A.written.size = A.bytes.size) (a p : Nat) :
    imgT a (A.append B) p = (imgT (a + A.size) B p).or (imgT a A p) := by
  unfold imgT
  rw [cell_append A B hA]
  by_cases h1 : a ≤ p
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : p - a < A.size
    · rw [if_pos h2, if_neg (by omega)]; rfl
    · rw [if_neg h2, if_pos (by omega), cell_ge A hA _ (by omega), show p - a - A.size = p - (a + A.size) by omega]
      cases cell B (p - (a + A.size)) <;> rfl
  · rw [if_neg h1, if_neg h1, if_neg (by omega)]; rfl

theorem imgT_zeros (a n p : Nat) : imgT a (Image.zeros n) p = none := by
  unfold imgT; rw [cell_zeros]; split <;> rfl

theorem imgT_pad8 (img : Image) (hI : img.written.size = img.bytes.size) (a p : Nat) :
    imgT a img.pad8 p = imgT a img p := by
  unfold imgT; rw [cell_pad8 img hI]

theorem imgT_ge (img : Image) (hI : img.written.size = img.bytes.size) (a p : Nat) (h : a + img.size ≤ p) :
    imgT a img p = none := by
  unfold imgT; rw [cell_ge img hI _ (by omega)]; split <;> rfl

theorem imgT_lt (img : Image) (a p : Nat) (h : p < a) : imgT a img p = none := by
  unfold imgT; rw [if_neg (by omega)]

end Ssz.Proofs.Reference.DecodeStores
