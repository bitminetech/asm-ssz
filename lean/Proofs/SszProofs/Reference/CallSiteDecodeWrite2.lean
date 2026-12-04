import SszProofs.Reference.CallSiteDecodeWrite

/-!
Call-site lemmas, decode part 8: `ssz_decode_value` → `ssz_decode_value` in write mode, the
edge lemma `write_call` (see `CallSiteDecodeWrite` for the plan).
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.DecodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes
  Ssz.Proofs.Reference.DecodeEntry Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.CallSite.Measure
  Ssz.Proofs.Reference.CallSite.DecodeRel

section
variable {m m' : Memory} {a : DArgs} {j sl : Nat} {t : SlotRef} {sc : Nat} {st' : DState}

set_option maxHeartbeats 4000000 in
/-- `ssz_decode_value` → `ssz_decode_value`, write mode: with the interval `[v, N)` of the
caller's walk (the child meets `AccOk` for it) and the ghost room `childRoom`: (a) the
child's entry at `m'`; (b) the child's result as the caller's walk verdict, with the images
the call's reference writes; (c) the child reads the caller's bytes or the child slot and
writes inside the caller's writable bytes. -/
theorem write_call (he : DecodeValue.entry m a) (hw1 : DecodeValue.writes m a = true)
    (hs : ChildSetup m m' a sl t sc st') (h : TopCall m a j t sc st') :
    ∃ v N, AccOk (DecodeValue.D m a) m (DecodeValue.endAddr m a) (DecodeValue.pos m a) v N
        (childFuel (DecodeValue.D m a)) j t sc st' ∧
      DecodeValue.entry m' (childArgs m a j sl (childRoom (DecodeValue.D m a) j t st' N)) ∧
      (∀ status m'', DecodeValue.result m' (childArgs m a j sl (childRoom (DecodeValue.D m a) j t st' N)) status m'' →
        match decWalk (DecodeValue.D m a) m (DecodeValue.endAddr m a) (childFuel (DecodeValue.D m a)) j t sc st' with
        | .error c => status = c
        | .ok st'' => status = Status.OK ∧ HoldsU64 m'' a.cursor st''.pos ∧
            HoldsU64 m'' (a.cursor + 8) st''.next ∧
            (DecodeValue.writes m a = true → ∃ r, decodeValue (DecodeValue.D m a) m j t sc st'.pos st'.next
              (DecodeValue.endAddr m a) = .ok r ∧ ∀ w ∈ r.writes, HoldsWritten m'' w.1 w.2)) ∧
      (∀ p, DecodeValue.readable m' (childArgs m a j sl (childRoom (DecodeValue.D m a) j t st' N)) p →
        DecodeValue.readable m a p ∨ Within sl 32 p) ∧
      (∀ p, DecodeValue.writable m' (childArgs m a j sl (childRoom (DecodeValue.D m a) j t st' N)) p →
        DecodeValue.writable m a p) := by
  obtain ⟨_, r0, _, _, v, N, hN64, hNv, hmap, hstep⟩ := DecodeEntry3.write_inside_entry m a he hw1
  obtain ⟨hco, hlev⟩ := top_callOk he h
  obtain ⟨hco0, hN, hE, _⟩ := callOk_of_entry m a he []
  have hco0' : CallOk (DecodeValue.D m a) (DecodeValue.endAddr m a) (DecodeValue.pos m a)
      (childFuel (DecodeValue.D m a) + 1) (DecodeValue.nodeIndex m a) (DecodeValue.slotRef m a)
      (DecodeValue.scope m a) ⟨DecodeValue.pos m a, DecodeValue.next m a, []⟩ := by
    rw [← valueFuel_eq]; exact hco0
  have hacc := call_acc hN hE hstep h
  refine ⟨v, N, hacc, ?_⟩
  obtain ⟨hfit, hreg, st'', hw'', hnx'', _⟩ := room_clause hN hE _ j t sc st' hacc (by omega)
  obtain ⟨hx, _⟩ := id he
  have hi' := DecodeEntry3.nodeIndex_lt_of_entry m a he
  obtain ⟨_, hap, _⟩ := (DecodeValue.writeRegion_iff m a).mp (DecodeEntry3.writeRegion_of_entry m a he) hw1
  generalize hRm : childRoom (DecodeValue.D m a) j t st' N = R
  obtain ⟨_, _, hr, _, hp, hn, hend, hwr⟩ := child_nums (j := j) (room := R) hx hs
  have hj := hco.1.1.1
  have hp0 := hco.1.2.1
  have hpe := hco.1.1.2.2.2.1
  have hform := hco.1.1.2.1
  have hwf := hco.1.1.2.2.1
  have hinp := child_inPlace hx hs hj R
  have hroom : (childArgs m a j sl R).room = R := rfl
  have hle1 : t.form = formPlace → (nodeRec (DecodeValue.D m a) j).sszSize = 0 → st'.next ≤ N := by
    intro hpl h0; rw [if_pos hpl] at hfit; exact (hfit.2 h0).1
  have hle2 : t.form ≠ formPlace → t.p ≤ N := by
    intro hpl; rw [if_neg hpl] at hfit; exact hfit.1
  have href := child_reference (j := j) (room := R) he hs hp0 hpe
  obtain ⟨re, ro⟩ := DecodeRef.ref_walk (m := m) hN hE hx.1 rfl hco
  obtain ⟨r, hR, hrn⟩ : ∃ r, decodeValue (DecodeValue.D m a) m j t sc st'.pos st'.next (DecodeValue.endAddr m a) =
      .ok r ∧ r.next = st''.next := by
    cases hR : decodeValue (DecodeValue.D m a) m j t sc st'.pos st'.next (DecodeValue.endAddr m a) with
    | error c => rw [(re c).mp hR] at hw''; cases hw''
    | ok r =>
      obtain ⟨st2, h2, _, n2⟩ := ro r hR
      rw [hw''] at h2; cases h2
      exact ⟨r, rfl, n2.symm⟩
  have hfixnx : (nodeRec (DecodeValue.D m a) j).sszSize ≠ 0 → st''.next = st'.next :=
    fun h0 => (fixed_acc hN hE _ j t sc st' st'' hco h0 hw'').1
  have hvarN : (nodeRec (DecodeValue.D m a) j).sszSize = 0 → st''.next ≤ N := by
    intro h0; rcases hnx'' with h1 | h1
    · exact absurd h0 h1
    · exact h1
  have hNlt : (nodeRec (DecodeValue.D m a) j).sszSize = 0 → N < 2 ^ 64 :=
    fun h0 => hNv (call_var hN hco0' h h0)
  have hcn := hs.cnext.1
  have hr64 : r.next < 2 ^ 64 := by
    by_cases h0 : (nodeRec (DecodeValue.D m a) j).sszSize = 0
    · have := hvarN h0; have := hNlt h0; omega
    · rw [hrn, hfixnx h0]; exact hcn
  -- the child's region lies in `[v, N)`, so in the caller's region
  have hin : ∀ q, DecodeValue.valueRegion m' (childArgs m a j sl R) q → DecodeValue.valueRegion m a q := by
    intro q hq
    rw [← hRm] at hq
    have hrg := child_vr hx hs rfl hj hle1 hle2 q hq
    obtain ⟨h1, h2⟩ := hreg _ hrg
    exact parent_region m a hi' hmap q h1 h2
  refine ⟨child_entry_core he hs hco.1 hlev ?_ ?_ ?_ (child_writeAligned he hs h R)
    (child_placeBase he h), fun status m'' hres => child_result he hs hco status m'' hres,
    fun p hp' => child_readable he hs hp0 hpe p hp', fun p hp' => ?_⟩
  · -- WriteRegion
    rw [DecodeValue.writeRegion_iff, hwr, hr, hn, hinp, hroom, href]
    intro _
    refine ⟨?_, fun q hq => ?_, fun r' hr' w hw k hk => ?_⟩
    · by_cases hpl : t.form = formPlace
      · rw [if_pos hpl]
        rw [if_pos hpl] at hfit
        unfold inPlaceOf at hfit
        rw [if_pos hpl] at hfit
        refine ⟨hfit.1, ?_⟩
        rw [← hRm]; unfold childRoom; rw [if_pos hpl]
        by_cases hs0 : (nodeRec (DecodeValue.D m a) j).sszSize ≠ 0
        · rw [if_pos hs0]; unfold Fits; omega
        · rw [if_neg hs0]; exact (hfit.2 (by omega)).2
      · rw [if_neg hpl]
        rw [if_neg hpl] at hfit
        rw [← hRm]; unfold childRoom; rw [if_neg hpl]; exact hfit.2
    · have hpar := hin q hq
      obtain ⟨n1, _, n3, n4⟩ := hap q hpar
      have h4 : ¬sharedReads m' a.ctx a.desc q := by rw [sharedReads_frame hx.1 hx.2 hs.shared]; exact n4
      rw [hp, hend]
      exact ⟨n1, hs.slVal hw1 q hpar, fun hw => n3 (within_mono hp0 (by omega) hw), h4⟩
    · rw [hR] at hr'
      cases hr'
      have hq := DecodeRef.ref_region hN hE hj hform hwf hpe r hR w hw k hk
      unfold DecodeValue.valueRegion
      rw [hr, hinp, hn, hroom, ← hRm]
      unfold childRoom Within
      by_cases hpl : t.form = formPlace
      · rw [if_pos hpl] at hq hfit ⊢
        rw [if_pos hpl]
        unfold inPlaceOf at hq hfit
        rw [if_pos hpl] at hq hfit
        by_cases hs0 : (nodeRec (DecodeValue.D m a) j).sszSize ≠ 0
        · rw [if_pos hs0] at hq hfit ⊢
          rw [if_pos hs0]
          have hfx := hfixnx hs0
          rcases hq with hq | hq
          · have hq64 : w.1 + k < 2 ^ 64 := by unfold Fits at hfit; omega
            rw [addr_toNat _ hq64]; left; exact hq
          · omega
        · rw [if_neg hs0] at hq hfit ⊢
          rw [if_neg hs0]
          have := hle1 hpl (by omega)
          have := hvarN (by omega)
          rcases hq with hq | hq
          · have hq64 : w.1 + k < 2 ^ 64 := by unfold Fits at hfit; omega
            rw [addr_toNat _ hq64]; left; exact hq
          · have hq64 : w.1 + k < 2 ^ 64 := by omega
            rw [addr_toNat _ hq64]; right; omega
      · rw [if_neg hpl] at hq ⊢
        rw [if_neg hpl]
        have hs0 : (nodeRec (DecodeValue.D m a) j).sszSize = 0 := by
          rcases hform with h' | ⟨h', _⟩
          · exact absurd h' hpl
          · exact h'
        have := hle2 hpl
        have := hvarN hs0
        have hq64 : w.1 + k < 2 ^ 64 := by omega
        rw [addr_toNat _ hq64]; omega
  · -- WriteOk
    rw [DecodeValue.writeOk_iff, hwr, href, hr, hn, hroom]
    intro _
    refine ⟨r, hR, hr64, ?_⟩
    rw [← hRm]; unfold childRoom
    by_cases hpl : t.form = formPlace
    · rw [if_pos hpl, if_pos hpl]
      by_cases hs0 : (nodeRec (DecodeValue.D m a) j).sszSize ≠ 0
      · rw [if_pos hs0, hrn, hfixnx hs0]; omega
      · rw [if_neg hs0, hrn]
        have := hvarN (by omega); have := hle1 hpl (by omega); omega
    · rw [if_neg hpl, if_neg hpl]
      have hs0 : (nodeRec (DecodeValue.D m a) j).sszSize = 0 := by
        rcases hform with h' | ⟨h', _⟩
        · exact absurd h' hpl
        · exact h'
      rw [hrn]
      have := hvarN hs0; have := hle2 hpl; omega
  · -- MeasureOk: write mode
    rw [DecodeValue.measureOk_iff, hwr, hw1]; intro h'; cases h'
  · -- writable
    rcases hp' with hp' | ⟨hw, hvr⟩
    · exact Or.inl hp'
    · exact Or.inr ⟨hw1, hin p hvr⟩

end

end Ssz.Proofs.Reference.CallSite.DecodeChild
