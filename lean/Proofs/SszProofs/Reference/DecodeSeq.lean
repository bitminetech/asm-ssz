import SszProofs.Reference.DecodeBasic

/-!
Sequences of elements: the v0.1.0 loop `readElems` over spans read in turn
from the stream agrees with EthLib's `mapM` over the slices those spans cut.
-/
namespace Ssz.Proofs.Reference.DecodeSeq

open EthLib.Serialization.Ssz Ssz.Reference Ssz.Proofs.Reference.DecodeHelpers

/-- The slices that spans cut from the stream, in turn from `pos`. -/
def slicesOf (data : ByteArray) : Nat → List Nat → List ByteArray
  | _, [] => []
  | pos, s :: rest => slice data pos s :: slicesOf data (pos + s) rest

theorem toOption_map {α β ε : Type} (f : α → β) (r : Except ε α) :
    (r.map f).toOption = r.toOption.map f := by
  cases r <;> rfl

theorem mapM_cons_toOption {α β ε : Type} (f : α → Except ε β) (a : α) (l : List α) :
    ((a :: l).mapM f).toOption = (f a).toOption.bind fun b => (l.mapM f).toOption.map (b :: ·) := by
  rw [List.mapM_cons]
  cases f a <;> cases l.mapM f <;> rfl

theorem readElems_eqn (e : Desc) (data : ByteArray) (helem : ∀ p s, Eqn e data p s) :
    ∀ (ss : List Nat) (pos : Nat), pos ≤ data.size →
      (V010.readElems e data pos ss).toOption =
        if pos + ss.sum ≤ data.size then
          ((slicesOf data pos ss).mapM (deserialize e)).toOption.map (·, pos + ss.sum)
        else none
  | [], pos, hpos => by
    rw [V010.readElems]
    simp [hpos, slicesOf, Except.toOption, pure, Except.pure]
  | s :: rest, pos, hpos => by
    rw [V010.readElems]
    have he := helem pos s hpos
    cases hd : V010.deser e data pos s with
    | error f =>
      rw [hd] at he
      simp only [Except.toOption] at he
      show none = _
      split
      · rename_i hfit
        rw [if_pos (by simp at hfit; omega)] at he
        rw [slicesOf, mapM_cons_toOption]
        cases hx : deserialize e (slice data pos s) with
        | error _ => rfl
        | ok v => rw [hx] at he; simp [Except.toOption] at he
      · rfl
    | ok vp =>
      obtain ⟨v, p⟩ := vp
      rw [hd] at he
      simp only [Except.toOption] at he
      split at he
      · rename_i hfit
        cases hx : deserialize e (slice data pos s) with
        | error _ => rw [hx] at he; simp [Except.toOption] at he
        | ok w =>
          rw [hx] at he
          simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          show ((V010.readElems e data (pos + s) rest).map _).toOption = _
          rw [toOption_map, readElems_eqn e data helem rest (pos + s) hfit]
          simp only [List.sum_cons, slicesOf]
          rw [mapM_cons_toOption, hx]
          by_cases hall : pos + s + rest.sum ≤ data.size
          · have hall' : pos + (s + rest.sum) ≤ data.size := by omega
            cases (slicesOf data (pos + s) rest).mapM (deserialize e) <;>
              simp [Except.toOption, Nat.add_assoc, hall, hall']
          · have hall' : ¬pos + (s + rest.sum) ≤ data.size := by omega
            simp [hall, hall']
      · simp at he

end Ssz.Proofs.Reference.DecodeSeq
