import SszProofs.Reference.CallSiteDecodeChild

/-!
Call-site lemmas, decode part 5: the parts of a child call of `ssz_decode_value` that need no
mode.

- `child_nodeOf`: the child's node record at `m'` is `nodeRec` of the walk's node `j`.
- `child_reference`: the child's reference at `m'` is `decodeValue` at the caller's entry
  memory `m`, for the walk's call `(j, t, sc)` from `st'`.
- `child_result` (part (b)): from the child's contract result, the caller's walk verdict for
  the call (`decWalk` at fuel `F` from `st'`): on a refusal the same status; on acceptance
  status 0, `cursor.pos` and `cursor.next` of the walk's state after the call, and (write
  mode) every image the reference of the call writes, in `m''`.
- `child_readable` (part (c), reads): the child reads the caller's bytes or the child slot.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.DecodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes
  Ssz.Proofs.Reference.DecodeEntry Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.CallSite.Measure

section
variable {m m' : Memory} {a : DArgs} {j sl room : Nat} {t : SlotRef} {sc : Nat} {st' : DState}

theorem child_nodeOf (hx : Context m a.ctx a.desc) (hs : ChildSetup m m' a sl t sc st')
    (hj : j < (DecodeValue.D m a).nodesCount) :
    DecodeValue.nodeOf m' (childArgs m a j sl room) = nodeRec (DecodeValue.D m a) j := by
  obtain ⟨hS, hi, _⟩ := child_nums (j := j) (room := room) hx hs
  unfold DecodeValue.nodeOf
  rw [hi, ← (DescSame.node hS j).symm]
  show ((DecodeValue.D m a).node? j).getD default = _
  rw [DecodeEntry2.node_of_lt hj]; rfl

theorem child_reference (he : DecodeValue.entry m a) (hs : ChildSetup m m' a sl t sc st')
    (hp0 : DecodeValue.pos m a ≤ st'.pos) (hpe : st'.pos ≤ DecodeValue.endAddr m a) :
    DecodeValue.reference m' (childArgs m a j sl room) =
      decodeValue (DecodeValue.D m a) m j t sc st'.pos st'.next (DecodeValue.endAddr m a) := by
  obtain ⟨hx, _, _, _, _, _, _, hpf, _⟩ := id he
  obtain ⟨hS, hi, hr, hsc, hp, hn, hend, _⟩ := child_nums (j := j) (room := room) hx hs
  have hb : SameBytes m m' st'.pos (DecodeValue.endAddr m a - st'.pos) := by
    have h0 := sameBytes_of_agree hs.enc hpf
    exact sb_sub h0 hp0 (by omega)
  unfold DecodeValue.reference
  rw [hi, hr, hsc, hp, hn, hend]
  exact decodeValue_frame hS _ _ _ _ _ _ hb

/-- Part (b): the child's result as the caller's walk verdict for the call. -/
theorem child_result (he : DecodeValue.entry m a) (hs : ChildSetup m m' a sl t sc st') {F : Nat}
    (hco : CallOk (DecodeValue.D m a) (DecodeValue.endAddr m a) (DecodeValue.pos m a) F j t sc st')
    (status : Nat) (m'' : Memory) (hres : DecodeValue.result m' (childArgs m a j sl room) status m'') :
    match decWalk (DecodeValue.D m a) m (DecodeValue.endAddr m a) F j t sc st' with
    | .error c => status = c
    | .ok st'' => status = Status.OK ∧ HoldsU64 m'' a.cursor st''.pos ∧ HoldsU64 m'' (a.cursor + 8) st''.next ∧
        (DecodeValue.writes m a = true → ∃ r, decodeValue (DecodeValue.D m a) m j t sc st'.pos st'.next
          (DecodeValue.endAddr m a) = .ok r ∧ ∀ w ∈ r.writes, HoldsWritten m'' w.1 w.2) := by
  obtain ⟨hx, _⟩ := id he
  obtain ⟨_, _, _, _, _, _, _, hwr⟩ := child_nums (j := j) (room := room) hx hs
  obtain ⟨hN, hE, _⟩ : MerkleSeq.AllValid (DecodeValue.D m a) ∧ (DecodeValue.D m a).NoEmptyVector ∧ True := by
    obtain ⟨_, hN, hE, _⟩ := callOk_of_entry m a he []
    exact ⟨hN, hE, trivial⟩
  have href := child_reference (j := j) (room := room) he hs hco.1.2.1 hco.1.1.2.2.2.1
  obtain ⟨re, ro⟩ := DecodeRef.ref_walk (m := m) hN hE hx.1 rfl hco
  unfold DecodeValue.result at hres
  rw [href, hwr] at hres
  clear href he
  generalize decodeValue (DecodeValue.D m a) m j t sc st'.pos st'.next (DecodeValue.endAddr m a) = R at re ro hres ⊢
  generalize decWalk (DecodeValue.D m a) m (DecodeValue.endAddr m a) F j t sc st' = W at re ro
  cases W with
  | error c =>
    have := (re c).mpr rfl
    subst this
    exact hres
  | ok st'' =>
    cases R with
    | error c => exact absurd ((re c).mp rfl) (by intro h; cases h)
    | ok r =>
      obtain ⟨st2, h2, p2, n2⟩ := ro r rfl
      cases h2
      obtain ⟨h1, h3, h4, h5⟩ := hres
      refine ⟨h1, by rw [p2]; exact h3, by rw [n2]; exact h4, fun hw => ⟨r, rfl, h5 hw⟩⟩

/-- Part (c), reads: the child reads the caller's readable bytes or the child slot. -/
theorem child_readable (he : DecodeValue.entry m a) (hs : ChildSetup m m' a sl t sc st')
    (hp0 : DecodeValue.pos m a ≤ st'.pos) (hpe : st'.pos ≤ DecodeValue.endAddr m a) (p : Address)
    (hp : DecodeValue.readable m' (childArgs m a j sl room) p) :
    DecodeValue.readable m a p ∨ Within sl 32 p := by
  obtain ⟨hx, _⟩ := id he
  obtain ⟨_, _, _, _, hpp, _, hend, _⟩ := child_nums (j := j) (room := room) hx hs
  rcases hp with hp | hp | hp | hp
  · left; left
    have h := sharedReads_frame hx.1 hx.2 hs.shared
    have h' : sharedReads m' a.ctx a.desc p := hp
    rw [h] at h'; exact h'
  · right; exact hp
  · left; right; right; left; exact hp
  · left; right; right; right
    rw [hpp, hend] at hp
    exact within_mono hp0 (by omega) hp

end

end Ssz.Proofs.Reference.CallSite.DecodeChild
