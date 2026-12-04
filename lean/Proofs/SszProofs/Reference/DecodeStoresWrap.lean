import SszProofs.Reference.DecodeStoresCont

/-!
From the stores of a part or of a container's fields to the stores of one call
(`SRes`): a value in place, a nested value (its size header stored last, label 288),
and the caller's value at `SSZ_FORM_TOP` (no header store, `keepHeader`).
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor}

theorem formNested_ne_top : formNested ≠ formTop := by decide

/-- A nested or top value from the stores of its body. -/
theorem wrap_nested {i : Nat} {s : SlotRef} {st st1 st' : DState} {v : Value} (ws : List (Nat × ByteArray))
    (body : Image) (hg : Good body) (h8 : 8 ≤ body.size) (hsz : body.size = st1.next - s.p)
    (hvan : Vanish (imgT s.p body) s.p (s.p + 8)) (hR : Realizes ws (imgT s.p body))
    (himg : ∀ img, ImgV D i v img → img = body.place 0 (u64Bytes body.size))
    (hform : s.form = formNested ∨ s.form = formTop) (hfin : decFinish s (.ok st1) = .ok st')
    (hws : st1.writes = st.writes ++ ws) :
    ∃ ws', st'.writes = st.writes ++ ws' ∧ SRes D i s st.next v ws' := by
  have hpl : s.form ≠ formPlace := by rcases hform with h | h <;> rw [h] <;> decide
  have hle : 0 + (u64Bytes body.size).size ≤ body.size := by rw [DecodeComposes.u64Bytes_size]; omega
  have hplaced : ∀ p, imgT s.p (body.place 0 (u64Bytes body.size)) p =
      orM (imgT s.p (Image.data (u64Bytes body.size))) (imgT s.p body) p := by
    intro p; rw [imgT_place body 0 _ s.p hg.1 hle p, Nat.add_zero]
  rw [finish_ok] at hfin
  rcases hform with hn | ht
  · rw [if_pos hn] at hfin
    cases hfin
    refine ⟨ws ++ [(s.p, u64Bytes (st1.next - s.p))], by simp [DState.store, hws], ?_⟩
    unfold SRes
    rw [if_neg hpl]
    intro img h
    rw [himg img h]
    have hnt : ¬s.form = formTop := by rw [hn]; exact formNested_ne_top
    simp only [hnt, if_false]
    refine ⟨good_place _ _ _ hg hle, ?_⟩
    rw [← hsz]
    exact realizes_congr (realizes_orM hR (realizes_single _ _)) (fun p => (hplaced p).symm)
  · rw [if_neg (by rw [ht]; decide)] at hfin
    cases hfin
    refine ⟨ws, hws, ?_⟩
    unfold SRes
    rw [if_neg hpl]
    intro img h
    rw [himg img h]
    simp only [ht, if_true]
    refine ⟨good_place _ _ _ hg hle, realizes_congr hR (fun p => ?_)⟩
    unfold imgT
    rw [cell_keepHeader]
    by_cases h1 : s.p ≤ p
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : p - s.p < 8
      · rw [if_pos h2]
        have := hvan p h1 (by omega)
        unfold imgT at this; rw [if_pos h1] at this; exact this
      · rw [if_neg h2, cell_place body 0 _ hg.1 hle, if_neg (by rw [DecodeComposes.u64Bytes_size]; omega)]
    · rw [if_neg h1, if_neg h1]

/-- The body of a nested value that is not a container: its `PartRef` at 8, its part at 24. -/
def partBody (part : Image) (count : Nat) : Image :=
  (((Image.zeros 24).place 8 (partRefBytes 24 count)).append part).pad8

theorem nestedOf_eq (part : Image) (count : Nat) :
    nestedOf part count = (partBody part count).place 0 (u64Bytes (partBody part count).size) := rfl

theorem partBody_facts (a : Nat) (part : Image) (count : Nat) (hg : Good part) (ws : List (Nat × ByteArray))
    (hR : Realizes ws (partAt (a + 8) a (a + 24) (part, count))) :
    Good (partBody part count) ∧ 8 ≤ (partBody part count).size ∧
      (partBody part count).size = 24 + roundUp8 part.size ∧
      Vanish (imgT a (partBody part count)) a (a + 8) ∧ Realizes ws (imgT a (partBody part count)) := by
  have hle : 8 + (partRefBytes 24 count).size ≤ (Image.zeros 24).size := by
    rw [DecodeComposes.partRefBytes_size, DecodeComposes.zeros_size]; decide
  have hg0 : Good ((Image.zeros 24).place 8 (partRefBytes 24 count)) := good_place _ _ _ (good_zeros _) hle
  have hs0 : ((Image.zeros 24).place 8 (partRefBytes 24 count)).size = 24 := by
    rw [size_place _ _ _ hle, DecodeComposes.zeros_size]
  have hmap : ∀ p, imgT a (partBody part count) p = partAt (a + 8) a (a + 24) (part, count) p := by
    intro p
    unfold partBody
    rw [imgT_pad8 _ (good_append _ _ hg0 hg).1, imgT_append _ _ hg0.1, hs0,
      imgT_place _ 8 _ a (good_zeros _).1 hle p]
    unfold partAt orM
    rw [imgT_zeros]
    rw [show a + 24 - a = 24 by omega, or_none]
  have hsz : (partBody part count).size = 24 + roundUp8 part.size := by
    unfold partBody
    rw [DecodeComposes.pad8_size, DecodeComposes.append_size, hs0]; unfold roundUp8; omega
  refine ⟨good_pad8 _ (good_append _ _ hg0 hg), by rw [hsz]; omega, hsz, fun p h1 h2 => ?_,
    realizes_congr hR (fun p => (hmap p).symm)⟩
  rw [hmap p]
  unfold partAt
  rw [imgT_lt _ _ _ (by omega), imgT_lt _ _ _ (by omega)]; rfl

end Ssz.Proofs.Reference.DecodeStores
