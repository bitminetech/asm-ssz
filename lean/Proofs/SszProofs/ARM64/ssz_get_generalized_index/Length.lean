import SszProofs.ARM64.ssz_get_generalized_index.Model

/-!
Step counts of the model of `ssz_get_generalized_index`: at most 60 steps per
loop pass, so at most 60 per pass of the loop.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64

set_option maxRecDepth 100000

theorem tail_len (x5 x6 x8 x16 : BitVec 64) (l : Lp) : (tail x5 x6 x8 x16 l).1.length ≤ 20 := by
  have a : (t50 x5).1.length ≤ 6 := by unfold t50; split_ifs <;> simp [Ps]
  have b : ∀ c y z, (t51 c y z).1.length ≤ 2 := by intro c y z; unfold t51; split_ifs <;> simp [Ps]
  have c : ∀ y z, (t52 x6 x8 y z).1.length ≤ 9 := by intro y z; unfold t52; split_ifs <;> simp [Ps]
  have b' := b (t50 x5).2 l.x1 l.x15
  have c' := c (t51 (t50 x5).2 l.x1 l.x15).2.1 (t51 (t50 x5).2 l.x1 l.x15).2.2
  simp only [tail, List.length_append, Ps, List.length_map, List.length_cons, List.length_nil]
  omega

theorem pre_len (e : List MEv) (r : List MEv × Out) : (pre e r).1.length = e.length + r.1.length := by
  simp [pre]

theorem vecPath_len (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 x5 x6 : BitVec 64) (l : Lp) :
    (vecPath K rd x4 x5 x6 l).1.length ≤ 32 := by
  have t := tail_len x5 x6 (packed x4 (vecSz rd (vecEn K rd l)).2) (vecEn K rd l) l
  have v : (vecSz rd (vecEn K rd l)).1.length ≤ 1 := by unfold vecSz; split_ifs <;> simp
  unfold vecPath
  rw [pre_len]
  simp only [List.length_append, Ps, List.length_map, List.length_cons, List.length_nil]
  omega

theorem elemPath_len (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 x5 x6 x7 : BitVec 64) (l : Lp) :
    (elemPath K rd x4 x5 x6 x7 l).1.length ≤ 42 := by
  unfold elemPath
  split_ifs
  · simp [Ps]
  all_goals rw [pre_len]
  all_goals first
    | (have := vecPath_len K rd x4 x5 x6 l; simp only [Ps, List.length_map, List.length_cons, List.length_nil]; omega)
    | (have := tail_len x5 x6 (x4 >>> 5) l.x11 { l with x3 := 1#64 }
       simp only [Ps, List.length_map, List.length_cons, List.length_nil]; omega)
    | (have := tail_len x5 x6 (x4 >>> 8) l.x11 { l with x3 := 1#64 }
       simp only [Ps, List.length_map, List.length_cons, List.length_nil]; omega)

theorem fieldPath_len (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 x5 x6 x7 : BitVec 64) (l : Lp) :
    (fieldPath K rd x4 x5 x6 x7 l).1.length ≤ 30 := by
  unfold fieldPath
  split_ifs
  · simp [Ps]
  · rw [pre_len]
    have := tail_len x5 x6 x4 (K.x9 + rd (K.x10 + ((rd (l.x11 + 16#64) + x4) <<< 5)) * 72#64) l
    simp only [List.length_cons, List.length_nil]; omega

theorem lenTail_len (K : Kc) (l : Lp) : (lenTail K l).1.length ≤ 7 := by
  unfold lenTail
  split_ifs <;> simp [Ps]

theorem lenPath_len (K : Kc) (x5 : BitVec 64) (l : Lp) : (lenPath K x5 l).1.length ≤ 13 := by
  have a : (lenK x5).1.length ≤ 6 := by unfold lenK; split_ifs <;> simp [Ps]
  have b := lenTail_len K l
  unfold lenPath
  dsimp only
  split_ifs
  · rw [pre_len]; omega
  · dsimp only; omega

theorem actPath_len (K : Kc) (rd : BitVec 64 → BitVec 64) (x5 : BitVec 64) (l : Lp) :
    (actPath K rd x5 l).1.length ≤ 13 := by
  have b := lenTail_len K l
  unfold actPath
  split_ifs
  · rw [pre_len]; simp only [List.length_cons, List.length_nil]; omega
  · simp
  · simp [Ps]

theorem spLoop_len : ∀ (n : Nat) (x6 x8 : BitVec 64), (spLoop n x6 x8).1.length ≤ 9 * n
  | 0, x6, x8 => by simp [spLoop]
  | n + 1, x6, x8 => by
    rw [spLoop]
    by_cases h1 : x6.toNat < 64
    · rw [if_pos h1]
      by_cases h2 : (shift64 1#64 .LSL x6.toNat).toNat ≤ x8.toNat
      · rw [if_pos h2]
        have := spLoop_len n (x6 + 2#64) (x8 - shift64 1#64 .LSL x6.toNat)
        simp only [List.length_append, Ps, List.length_map, List.length_cons, List.length_nil]
        omega
      · rw [if_neg h2]
        simp [Ps] <;> omega
    · rw [if_neg h1]
      simp [Ps] <;> omega

theorem spD_len (d rem x1 x15 : BitVec 64) : (spD d rem x1 x15).1.length ≤ 11 := by
  unfold spD
  split_ifs <;> simp [Ps]

theorem sp65_len (x8 x16 : BitVec 64) (l : Lp) : (sp65 x8 x16 l).1.length ≤ 328 := by
  have a := spLoop_len 33 0#64 x8
  have b := spD_len (spLoop 33 0#64 x8).2.1 (spLoop 33 0#64 x8).2.2
    (spB (spLoop 33 0#64 x8).2.1 (l.x1 ||| shift64 l.x15 .LSR 63) (l.x15 <<< 1)).1
    (spB (spLoop 33 0#64 x8).2.1 (l.x1 ||| shift64 l.x15 .LSR 63) (l.x15 <<< 1)).2
  simp only [sp65, List.length_append, Ps, List.length_map, List.length_cons, List.length_nil]
  omega

theorem spCont_len (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 : BitVec 64) (l : Lp) :
    (spCont K rd x4 l).1.length ≤ 340 := by
  unfold spCont
  dsimp only
  split_ifs
  · simp
  · rw [pre_len]
    exact le_trans (Nat.add_le_add_left (sp65_len _ _ l) _) (by simp)

theorem spBits_len (x4 : BitVec 64) (l : Lp) : (spBits x4 l).1.length ≤ 332 := by
  unfold spBits
  rw [pre_len]
  exact le_trans (Nat.add_le_add_left (sp65_len _ _ _) _) (by simp [Ps])

theorem spList_len (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 : BitVec 64) (l : Lp) :
    (spList K rd x4 l).1.length ≤ 340 := by
  unfold spList
  rw [pre_len]
  have v : (spSz rd (vecEn K rd l)).1.length ≤ 1 := by unfold spSz; split_ifs <;> simp
  refine le_trans (Nat.add_le_add_left (sp65_len _ _ l) _) ?_
  simp only [List.length_append, Ps, List.length_map, List.length_cons, List.length_nil]
  omega

theorem spinePath_len (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 x5 : BitVec 64) (l : Lp) :
    (spinePath K rd x4 x5 l).1.length ≤ 344 := by
  unfold spinePath
  rw [pre_len]
  have c := spCont_len K rd x4 l
  have b := spBits_len x4 l
  have a := spList_len K rd x4 l
  split_ifs
  · simp only [Ps, List.length_map, List.length_cons, List.length_nil]; omega
  · rw [pre_len]; simp only [Ps, List.length_map, List.length_cons, List.length_nil]; omega
  · rw [pre_len]; simp only [Ps, List.length_map, List.length_cons, List.length_nil]; omega

theorem posPath_len (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 x5 : BitVec 64) (l : Lp) :
    (posPath K rd x4 x5 l).1.length ≤ 347 := by
  have s := spinePath_len K rd x4 x5 l
  unfold posPath
  dsimp only
  split_ifs
  · rw [pre_len]; simp only [List.length_cons, List.length_nil]; omega
  · rw [pre_len]
    have := fieldPath_len K rd x4 x5 (dep (rd (l.x11 + 56#64))) (rd (l.x11 + 8#64)) l
    simp only [List.length_cons, List.length_nil]; omega
  · rw [pre_len]
    have := elemPath_len K rd x4 x5 (dep (rd (l.x11 + 56#64))) (rd (l.x11 + 8#64)) l
    simp only [List.length_cons, List.length_nil]; omega

theorem iter_len (K : Kc) (rd : BitVec 64 → BitVec 64) (l : Lp) : (iter K rd l).1.length ≤ 400 := by
  unfold iter; dsimp only
  by_cases h1 : K.x13.toNat ≤ l.x14.toNat
  · rw [if_pos h1]; simp [Ps]
  rw [if_neg h1]
  by_cases h3 : l.x3 = 0#64
  · rw [if_pos h3]
    by_cases h5 : (rd l.x11).toNat ≤ 2
    · rw [if_pos h5]; simp [Ps]
    rw [if_neg h5, pre_len]
    have hp := posPath_len K rd (rd (K.x12 + l.x14 <<< 3)) (rd l.x11) l
    have hl := lenPath_len K (rd l.x11) l
    have ha := actPath_len K rd (rd l.x11) l
    split
    · simp only [List.length_append, Ps, List.length_map, List.length_cons, List.length_nil]; omega
    · rw [pre_len]
      split <;> simp only [List.length_append, Ps, List.length_map, List.length_cons, List.length_nil] <;> omega
  · rw [if_neg h3]; simp [Ps]

theorem loop_len (K : Kc) (rd : BitVec 64 → BitVec 64) : ∀ fuel l, (loop K rd fuel l).1.length ≤ 400 * fuel
  | 0, _ => by simp [loop]
  | fuel + 1, l => by
    have hi := iter_len K rd l
    simp only [loop]
    split
    · rename_i e l' he
      rw [he] at hi
      rw [pre_len]
      have := loop_len K rd fuel l'
      simp only at hi; rw [Nat.mul_succ]; omega
    · rename_i res _
      omega

end Ssz.ARM64.ssz_get_generalized_index
