import SszReference.Progressive.ActiveFields
import EthLib.Serialization.Ssz.Type.Paths

/-!
The n-th field of a progressive container sits at the n-th layout position: for strictly rising
positions `ps`, EthLib's `layoutPosition` of the layout `activeBits ps` gives `ps[n]` for a field
`n` of the container, and `noSuchField` past the last field.
-/
namespace Ssz.Proofs.Reference.GindexLayout

open EthLib.Serialization.Ssz Ssz.Reference

theorem activePosition_range (m : Nat) : ∀ (o : Nat) (ps : List Nat), ps.Pairwise (· < ·) →
    (∀ p ∈ ps, o ≤ p ∧ p < o + m) → ∀ s (hs : s < ps.length),
      activePosition ((List.range m).map fun i => decide (o + i ∈ ps)) s = some (ps[s] - o) := by
  induction m with
  | zero =>
    intro o ps _ hall s hs
    cases ps with
    | nil => simp at hs
    | cons p tl => have := hall p (by simp); omega
  | succ m ih =>
    intro o ps hps hall s hs
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hrest : (List.range m).map ((fun i => decide (o + i ∈ ps)) ∘ Nat.succ) =
        (List.range m).map (fun i => decide ((o + 1) + i ∈ ps)) := by
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, show o + Nat.succ i = o + 1 + i by omega]
    rw [hrest]
    by_cases ho : o ∈ ps
    · cases ps with
      | nil => simp at ho
      | cons p tl =>
        have hpo : p = o := by
          rcases List.mem_cons.mp ho with h | h
          · exact h.symm
          · have := (List.pairwise_cons.mp hps).1 o h
            have := (hall p (by simp)).1
            omega
        subst hpo
        have hall' : ∀ q ∈ tl, p + 1 ≤ q ∧ q < p + 1 + m := by
          intro q hq
          have h1 := (List.pairwise_cons.mp hps).1 q hq
          have h2 := (hall q (by simp [hq])).2
          omega
        cases s with
        | zero =>
          simp [activePosition]
        | succ s' =>
          have := ih (p + 1) tl (List.pairwise_cons.mp hps).2 hall' s' (by simpa using hs)
          rw [show decide (p + 0 ∈ p :: tl) = true by simp]
          simp only [List.getElem_cons_succ]
          simp only [activePosition]
          have hcongr : (List.range m).map (fun i => decide (p + 1 + i ∈ p :: tl)) =
              (List.range m).map (fun i => decide (p + 1 + i ∈ tl)) := by
            apply List.map_congr_left
            intro i _
            simp [List.mem_cons, show p + 1 + i ≠ p by omega]
          rw [hcongr, this]
          have h3 := (hall' _ (List.getElem_mem (by simpa using hs))).1
          simp only [Option.map_some]
          congr 1
          omega
    · have hall' : ∀ p ∈ ps, o + 1 ≤ p ∧ p < o + 1 + m := by
        intro p hp
        have h1 := (hall p hp).1
        have h2 := (hall p hp).2
        have : p ≠ o := fun h => ho (h ▸ hp)
        omega
      have := ih (o + 1) ps hps hall' s hs
      simp only [Nat.add_zero, decide_eq_false_iff_not.mpr ho, activePosition]
      rw [this]
      have h3 := (hall' _ (List.getElem_mem hs)).1
      simp only [Option.map_some]
      congr 1
      omega

theorem le_last : ∀ (ps : List Nat), ps.Pairwise (· < ·) → ∀ p ∈ ps, p ≤ ps.getLast?.getD 0
  | [], _, p, hp => by simp at hp
  | [a], _, p, hp => by simp at hp; simp [hp]
  | a :: b :: tl, h, p, hp => by
    have hb := le_last (b :: tl) (List.pairwise_cons.mp h).2
    rw [List.getLast?_cons_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · have := (List.pairwise_cons.mp h).1 b (by simp)
      have := hb b (by simp)
      omega
    · exact hb p hp'

theorem layoutPosition_activeBits (ps : List Nat) (hps : ps.Pairwise (· < ·)) (s : Nat) (hs : s < ps.length) :
    layoutPosition (activeBits ps) s = .ok ps[s] := by
  have h := activePosition_range (ps.getLast?.getD 0 + 1) 0 ps hps
    (fun p hp => ⟨Nat.zero_le _, by have := le_last ps hps p hp; omega⟩) s hs
  unfold layoutPosition activeBits
  simp only [Nat.zero_add] at h
  rw [h]
  simp

end Ssz.Proofs.Reference.GindexLayout
