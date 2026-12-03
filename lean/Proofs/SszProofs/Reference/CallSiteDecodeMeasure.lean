import SszProofs.Reference.CallSiteDecodeResult

/-!
Call-site lemmas, decode part 6: `ssz_decode_value` → `ssz_decode_value` in measure mode
(`ctx.write` 0), every call site of `DecCall`.

The caller (`he : DecodeValue.entry m a`) runs the walk at fuel `valueFuel = F + 1` with
`F = 4 × nodes + 7` from `⟨pos, next, []⟩`; `h : DecCall …` names the child call `(j, t, sc)`
from the walk state `st'`. With the call memory `ChildSetup m m' a sl t sc st'`:
(a) the child's entry at `m'` (for any ghost room); (b) the child's result is the caller's
walk verdict for the call (`child_result`); (c) the child reads the caller's bytes or the
child slot, and writes only `cursor`. The child meets `MOk` at fuel `F` (`call_mok`), the
condition of the caller's walk one level down.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.DecodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes
  Ssz.Proofs.Reference.DecodeEntry Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.CallSite.Measure
  Ssz.Proofs.Reference.CallSite.DecodeRel

/-- The walk fuel of a caller's children. -/
abbrev childFuel (D : Descriptor) : Nat := 4 * D.nodesCount + 7

theorem valueFuel_eq (D : Descriptor) : valueFuel D = childFuel D + 1 := by unfold valueFuel childFuel; omega

/-- The child calls of the caller's top step, from the caller's entry state. -/
abbrev TopCall (m : Memory) (a : DArgs) (j : Nat) (t : SlotRef) (sc : Nat) (st' : DState) : Prop :=
  DecCall (DecodeValue.D m a) m (DecodeValue.endAddr m a) (childFuel (DecodeValue.D m a)) (DecodeValue.nodeIndex m a)
    (DecodeValue.slotRef m a) (DecodeValue.scope m a) ⟨DecodeValue.pos m a, DecodeValue.next m a, []⟩ j t sc st'

section
variable {m m' : Memory} {a : DArgs} {j sl room : Nat} {t : SlotRef} {sc : Nat} {st' : DState}

/-- Both modes: the child call meets `CallOk` at the children's fuel, with levels at most the
caller's (fewer except at label 30). -/
theorem top_callOk (he : DecodeValue.entry m a) (h : TopCall m a j t sc st') :
    CallOk (DecodeValue.D m a) (DecodeValue.endAddr m a) (DecodeValue.pos m a) (childFuel (DecodeValue.D m a))
        j t sc st' ∧
      levelsOf (DecodeValue.D m a) j ≤ levelsOf (DecodeValue.D m a) (DecodeValue.nodeIndex m a) := by
  obtain ⟨hco, hN, hE, _⟩ := callOk_of_entry m a he []
  have hco' : CallOk (DecodeValue.D m a) (DecodeValue.endAddr m a) (DecodeValue.pos m a)
      (childFuel (DecodeValue.D m a) + 1) (DecodeValue.nodeIndex m a) (DecodeValue.slotRef m a)
      (DecodeValue.scope m a) ⟨DecodeValue.pos m a, DecodeValue.next m a, []⟩ := by
    rw [← valueFuel_eq]; exact hco
  refine ⟨call_ok hN hE hco' h, ?_⟩
  rcases call_levels hN hco' h with ⟨rfl, _⟩ | hl
  · exact Nat.le_refl _
  · omega

/-- Measure mode: the child call meets `MOk` at the children's fuel. -/
theorem top_mok (he : DecodeValue.entry m a) (hw0 : DecodeValue.writes m a = false) (h : TopCall m a j t sc st') :
    MOk (DecodeValue.D m a) (DecodeValue.endAddr m a) (DecodeValue.pos m a) (childFuel (DecodeValue.D m a))
      j t sc st' := by
  obtain ⟨hmok, hN, hE, hV⟩ := DecodeEntry3.mok_of_entry m a he hw0 []
  rw [valueFuel_eq] at hmok
  exact call_mok hN hE hV hmok h

set_option maxHeartbeats 1000000 in
/-- `ssz_decode_value` → `ssz_decode_value`, measure mode: (a) the child's entry at `m'`;
(b) the child's result as the caller's walk verdict; (c) reads and writes inside the caller's. -/
theorem measure_call (he : DecodeValue.entry m a) (hw0 : DecodeValue.writes m a = false)
    (hs : ChildSetup m m' a sl t sc st') (h : TopCall m a j t sc st') (room : Nat) :
    DecodeValue.entry m' (childArgs m a j sl room) ∧
    (∀ status m'', DecodeValue.result m' (childArgs m a j sl room) status m'' →
      match decWalk (DecodeValue.D m a) m (DecodeValue.endAddr m a) (childFuel (DecodeValue.D m a)) j t sc st' with
      | .error c => status = c
      | .ok st'' => status = Status.OK ∧ HoldsU64 m'' a.cursor st''.pos ∧ HoldsU64 m'' (a.cursor + 8) st''.next) ∧
    (∀ p, DecodeValue.readable m' (childArgs m a j sl room) p → DecodeValue.readable m a p ∨ Within sl 32 p) ∧
    (∀ p, DecodeValue.writable m' (childArgs m a j sl room) p → DecodeValue.writable m a p) := by
  obtain ⟨hco, hlev⟩ := top_callOk he h
  have hmb := (top_mok he hw0 h).2
  obtain ⟨hx, _⟩ := id he
  obtain ⟨_, _, hr, _, hp, hn, hend, hwr⟩ := child_nums (j := j) (room := room) hx hs
  have hnode := child_nodeOf (room := room) hx hs hco.1.1.1
  have hp0 := hco.1.2.1
  have hpe := hco.1.1.2.2.2.1
  refine ⟨child_entry_core he hs hco.1 hlev ?_ ?_ ?_, fun status m'' hres => ?_,
    fun p hp' => child_readable he hs hp0 hpe p hp', fun p hp' => ?_⟩
  · rw [DecodeValue.writeRegion_iff, hwr, hw0]; intro h'; cases h'
  · rw [DecodeValue.writeOk_iff, hwr, hw0]; intro h'; cases h'
  · rw [DecodeValue.measureOk_iff, hnode, hr, hn, hp, hend]
    intro _
    unfold MB at hmb
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rw [if_pos h0] at hmb; exact hmb
    · rw [if_neg (fun h' => h' h0)] at hmb; exact hmb
  · have hb := child_result (room := room) he hs hco status m'' hres
    generalize decWalk (DecodeValue.D m a) m (DecodeValue.endAddr m a) (childFuel (DecodeValue.D m a)) j t sc st' = W
      at hb ⊢
    cases W with
    | error c => exact hb
    | ok st'' => exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
  · rcases hp' with hp' | ⟨hw1, _⟩
    · exact Or.inl hp'
    · rw [hwr, hw0] at hw1; cases hw1

end

end Ssz.Proofs.Reference.CallSite.DecodeChild
