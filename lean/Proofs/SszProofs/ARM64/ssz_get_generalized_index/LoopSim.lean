import SszProofs.ARM64.ssz_get_generalized_index.IterSim
import SszProofs.Reference.GindexRel

/-!
The model loop of `ssz_get_generalized_index` against `Ssz.Reference.gindexRun`
(`loop_sim`): by induction over the steps left, with the walk invariant
`GindexStep.Inv` carried by `GindexRel.step_rel`.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Crypto.Baseline Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.GindexStep Ssz.Proofs.Reference.GindexRel Ssz.Proofs.Reference.MerkleSeq

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The steps from number `k` on. -/
def restSteps (m : Crypto.Baseline.Memory) (path k : Nat) : List Nat :=
  (List.range (pathCount m path - k)).map fun j => stepAt m path (k + j)

theorem rest_cons (m : Crypto.Baseline.Memory) (path k : Nat) (hk : k < pathCount m path) :
    restSteps m path k = stepAt m path k :: restSteps m path (k + 1) := by
  unfold restSteps
  rw [show pathCount m path - k = (pathCount m path - (k + 1)) + 1 by omega, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, Nat.succ_eq_add_one]
  congr 1; omega

theorem rest_nil (m : Crypto.Baseline.Memory) (path k : Nat) (hk : pathCount m path ≤ k) : restSteps m path k = [] := by
  unfold restSteps; rw [show pathCount m path - k = 0 by omega]; rfl

theorem rest_zero (m : Crypto.Baseline.Memory) (path : Nat) : restSteps m path 0 = pathSteps m path := by
  unfold restSteps pathSteps stepAt; simp

theorem rest_empty (m : Crypto.Baseline.Memory) (path k : Nat) (hk : k < pathCount m path) :
    (restSteps m path (k + 1)).isEmpty = decide (k + 1 = pathCount m path) := by
  unfold restSteps
  by_cases e : k + 1 = pathCount m path
  · rw [show pathCount m path - (k + 1) = 0 by omega]; simp [e]
  · rw [show pathCount m path - (k + 1) = (pathCount m path - (k + 2)) + 1 by omega, List.range_succ_eq_map]
    simp [e]

theorem next_inv {D : Descriptor} (hN : AllValid D) {st : GState} {dd : EthLib.Serialization.Ssz.Desc} {A : Nat}
    (hinv : Inv D st dd A) {s : Nat} (hs64 : s < 2 ^ 64) {last : Bool} {st' : GState} (h : gindexStep D st s last = .next st') :
    ∃ child A', Inv D st' child A' := by
  rcases step_rel D hN st dd A hinv s last hs64 with ⟨_, _, hf⟩ | ⟨_, _, _, hst, hfl⟩ | ⟨_, child, st'', _, _, hn, hi⟩
  · rw [h] at hf; cases hf
  · cases last
    · have := hfl rfl; rw [h] at this; cases this
    · obtain ⟨_, hs, _⟩ := hst rfl; rw [h] at hs; cases hs
  · rw [h] at hn; cases hn; exact ⟨child, _, hi⟩

section

variable {m : Crypto.Baseline.Memory} {d path : Nat} {rd : BitVec 64 → BitVec 64} {K : Kc}

/-- How the loop ends against how the walk ends. -/
def LoopEnd (res : List MEv × Out) : Except Nat GState → Prop
  | .error c => ∃ o, res.2 = .fail o ∧ failStatus o = BitVec.ofNat 64 c ∧ c < 2 ^ 64 ∧
    (o = 3320 ∨ o = 3328 ∨ o = 3336 ∨ o = 3344 ∨ o = 3352)
  | .ok st => ∃ l, res.2 = .done l ∧ MRel l.x1 l.x15 st.index st.over ∧ st.index < 2 ^ 64

theorem loop_sim (w : W m d path rd K) : ∀ (j fuel : Nat) {st : GState} {dd : EthLib.Serialization.Ssz.Desc}
    {A : Nat} {l : Lp} {k : Nat}, pathCount m path - k = j → k ≤ pathCount m path → j + 1 ≤ fuel →
    Inv (descriptorAt m d) st dd A → LRel (descriptorAt m d) l st k →
    LoadsOk m d path (loop K rd fuel l).1 ∧
      LoopEnd (loop K rd fuel l) (gindexRun (descriptorAt m d) st (restSteps m path k))
  | j, 0, _, _, _, _, _, _, _, hf, _, _ => absurd hf (by omega)
  | 0, fuel + 1, st, dd, A, l, k, hj, hk, _, hinv, hl => by
    have hcnt : pathCount m path < 2 ^ 64 := u64_lt _ _
    have fin : K.x13.toNat ≤ l.x14.toNat := by
      rw [w.k13, hl.x14, bv_toNat _ hcnt, bv_toNat _ (by omega)]; omega
    have hI : iter K rd l = (Ps [2600, 2604], .done l) := by unfold iter; rw [if_pos fin]
    rw [rest_nil m path k (by omega)]
    simp only [loop, hI]
    exact ⟨loadsOk_ps _, l, rfl, hl.rel, hl.idx⟩
  | j + 1, fuel + 1, st, dd, A, l, k, hj, hk, hf, hinv, hl => by
    have hk' : k < pathCount m path := by omega
    obtain ⟨lo, co⟩ := iter_sim (rd := rd) w hinv hl hk'
    rw [rest_cons m path k hk']
    simp only [gindexRun]
    rw [rest_empty m path k hk']
    simp only [loop]
    generalize hI : iter K rd l = res at lo co
    obtain ⟨e, out⟩ := res
    cases hS : gindexStep (descriptorAt m d) st (stepAt m path k) (decide (k + 1 = pathCount m path)) with
    | next st' =>
      rw [hS] at co
      cases out with
      | next l' =>
        simp only [Corr] at co
        obtain ⟨child, A', hinv'⟩ := next_inv (w.valid.2.2.2.2.2.2.2.2.1) hinv (u64_lt _ _) hS
        obtain ⟨lo', le'⟩ := loop_sim w j fuel (by omega) (by omega) (by omega) hinv' co
        refine ⟨?_, ?_⟩
        · simp only [pre]; exact loadsOk_append lo lo'
        · exact le'
      | done _ => simp only [Corr] at co
      | fail _ => simp only [Corr] at co
    | stop st' =>
      rw [hS] at co
      cases out with
      | done l' => exact ⟨lo, l', rfl, co.1, co.2⟩
      | next _ => simp only [Corr] at co
      | fail _ => simp only [Corr] at co
    | fail c =>
      rw [hS] at co
      cases out with
      | fail o => exact ⟨lo, o, rfl, co.1, co.2.1, co.2.2⟩
      | next _ => simp only [Corr] at co
      | done _ => simp only [Corr] at co

end

end Ssz.ARM64.ssz_get_generalized_index
