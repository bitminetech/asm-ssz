import SszProofs.Reference.GindexArith
import SszReference.Progressive.Gindex

/-!
The spine turn of the node walk of `ssz_get_generalized_index` (`Reference.spineTurn`, label 65
of the assembly) against EthLib: for a chunk `c` below 2^64 the turn gives the index EthLib
builds with `gindexConcat A (progressiveChunkGindex c)`, or sets the overflow flag exactly when
that index needs more than 64 bits.
-/
namespace Ssz.Proofs.Reference.GindexSpine

open Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Proofs.Reference.GindexArith

/-- EthLib's `progressiveChunkGindex` is at least 1 (it is the right argument of a splice). -/
theorem progressiveChunkGindex_pos {c : Nat} (hc : c < 2 ^ 64) : 1 ≤ progressiveChunkGindex c := by
  rw [← spineAppend_two c hc]
  unfold spineAppend
  simp only
  have h1 := Nat.two_pow_pos ((Ssz.Reference.spineWalk c 0).2 / 2)
  have h2 := Nat.two_pow_pos (Ssz.Reference.spineWalk c 0).2
  have h3 : 0 < ((2 * 2 ^ ((Ssz.Reference.spineWalk c 0).2 / 2) + (2 ^ ((Ssz.Reference.spineWalk c 0).2 / 2) - 1)) * 2) *
      2 ^ (Ssz.Reference.spineWalk c 0).2 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h2
  omega

/-- The exact index after a spine step from `A`. -/
theorem cat_spine {A c : Nat} (hA : 1 ≤ A) (hc : c < 2 ^ 64) :
    cat A (progressiveChunkGindex c) = spineIndex A c := by
  have h1 := spineIndex_concat (g0 := A) hA hc
  have h2 := concat_eq A (progressiveChunkGindex c) hA (progressiveChunkGindex_pos hc)
  rw [h1] at h2
  exact (Except.ok.inj h2).symm

theorem rel_spine (st : GState) (A c next : Nat) (pk : Bool) (hA : 1 ≤ A) (hrel : Rel st.index st.over A)
    (hc : c < 2 ^ 64) :
    Rel (spineTurn st c next pk).index (spineTurn st c next pk).over (cat A (progressiveChunkGindex c)) := by
  rw [cat_spine hA hc]
  have hbig : A ≤ spineIndex A c := by
    have := cat_spine hA hc
    unfold cat at this
    have h3 := Nat.le_mul_of_pos_right A (Nat.two_pow_pos (Nat.log2 (progressiveChunkGindex c)))
    omega
  unfold spineTurn
  by_cases ho : st.over = true
  · rw [if_pos ho]
    right
    refine ⟨rfl, ?_⟩
    rcases hrel with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [ho] at h2; simp at h2; omega
    · omega
  · have ho' : st.over = false := by simpa using ho
    rw [if_neg ho]
    have hx : st.index = A ∧ A < 2 ^ 64 := by
      rcases hrel with ⟨h1, h2⟩ | ⟨h1, _⟩
      · rw [ho'] at h2
        have : A < 2 ^ 64 := by simpa using h2
        exact ⟨by rw [h1, Nat.mod_eq_of_lt this], this⟩
      · rw [ho'] at h1; cases h1
    obtain ⟨hxA, hlt⟩ := hx
    have hiff := spineIndex_lt_iff hA hc
    have hlog : Nat.log2 st.index = Nat.log2 A := by rw [hxA]
    split
    · rename_i hle
      left
      rw [hlog] at hle
      have hl : spineIndex A c < 2 ^ 64 := hiff.mpr hle
      simp only
      exact ⟨by rw [hxA, Nat.mod_eq_of_lt hl], by simpa using hl⟩
    · rename_i hnle
      rw [hlog] at hnle
      have hl : ¬ spineIndex A c < 2 ^ 64 := fun h => hnle (hiff.mp h)
      right
      exact ⟨rfl, by omega⟩

end Ssz.Proofs.Reference.GindexSpine
