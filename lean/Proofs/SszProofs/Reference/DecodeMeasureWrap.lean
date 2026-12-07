import SszProofs.Reference.CallSiteDecodeResult
import SszProofs.Reference.CallSiteDecodeMeasure
import SszProofs.Reference.DecodeRequests2

/-!
`ssz_decode_value`, measure mode (`ctx.write` 0): a fixed-size child whose slot address
`p` or cursor `next` is 2^64 or more as a walk number.

The walk (`decWalk`, `TopCall`) carries `slot.p` and `cursor.next` as natural numbers; the
routine holds them as 64-bit words and, in measure mode, forms no address from either
(`COPY_IN`, `WRITE_PARTREF`, the delimiter clear and the size store at label 288 all skip when
`ctx.write` is 0; the same on ARM64, x86-64 and RISC-V). A fixed-size child in place is called
with `t.p mod 2^64` and `st'.next mod 2^64`. Its verdict does not depend on either number
(`walk_slot_indep`), so the caller's walk is the child's result for the wrapped call
(`wrap_call`).

- `wrapSlot`, `wrapState`: the slot and walk state of the wrapped call.
- `walk_slot_indep`: two calls of the same node, scope and `pos`, with slots of one form, have the
  same refusal or the same `pos`, and (fixed size in place) leave `next` as it was.
- `callOk_wrap`: the wrapped call meets `CallOk` when the call does.
- `wrap_entry`: the child's entry and result for any `ChildSetup` and `CallOk` (the ISA-neutral
  core of the RISC-V `Wrap.wrap_entry`).
- `wrap_call`: the same, with the result stated for the unwrapped call from the caller's walk.
- `roundUp8_mod`, `next_add_mod`: the 64-bit `next + ROUND8(mem × count)` of label 50 is the
  walk's sum modulo 2^64.
- `top_fit_var`, `accepted_next_lt`: the cases where no wrap occurs (variable-size child; an
  accepted call's final `next`).
-/
namespace Ssz.Proofs.Reference.DecodeMeasureWrap

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Proofs.Reference Ssz.Proofs.Reference.DecodeComposes
  Ssz.Proofs.Reference.DecodeEntry2

/-- The slot of the wrapped call: `p` modulo 2^64. -/
abbrev wrapSlot (t : SlotRef) : SlotRef := ⟨t.p % 2 ^ 64, t.b, t.form⟩

/-- The walk state of the wrapped call: `next` modulo 2^64. -/
abbrev wrapState (st : DState) : DState := ⟨st.pos, st.next % 2 ^ 64, st.writes⟩

theorem ofNat_mod64 (x : Nat) : BitVec.ofNat 64 (x % 2 ^ 64) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

/-- The walk's verdict does not depend on the slot address or on `next`. -/
theorem walk_slot_indep {D : Descriptor} {m : Memory} {e pos0 F i : Nat} (hN : MerkleSeq.AllValid D)
    (hE : D.NoEmptyVector) {s s' : SlotRef} {sc : Nat} {st st' : DState}
    (h : CallOk D e pos0 F i s sc st) (h' : CallOk D e pos0 F i s' sc st') (hf : s.form = s'.form)
    (hpos : st.pos = st'.pos) :
    match decWalk D m e F i s sc st, decWalk D m e F i s' sc st' with
    | .error c, .error c' => c = c'
    | .ok r, .ok r' => r.pos = r'.pos ∧
        ((nodeRec D i).sszSize ≠ 0 → s.form = formPlace → r.next = st.next ∧ r'.next = st'.next)
    | _, _ => False := by
  obtain ⟨⟨⟨hi, hform, ⟨dd, hdd, hwd⟩, hpe, _⟩, hp0, _, _, _⟩, hF⟩ := h
  obtain ⟨⟨⟨hi', hform', ⟨dd', hdd', hwd'⟩, hpe', _⟩, hp0', _, _, _⟩, hF'⟩ := h'
  have hdd2 : dd' = dd := by rw [hdd] at hdd'; exact (Option.some.inj hdd').symm
  subst hdd2
  have hres := walkOk_all (m := m) (show pos0 ≤ e by omega) hN hE F i s sc (st.pos - pos0) D.fuel st dd' hi hF
    hform hdd hwd (by omega) (by omega)
  have hres' := walkOk_all (m := m) (show pos0 ≤ e by omega) hN hE F i s' sc (st'.pos - pos0) D.fuel st' dd' hi' hF'
    hform' hdd' hwd (by omega) (by omega)
  have hrel : st.pos - pos0 = st'.pos - pos0 := by omega
  rw [← hrel] at hres'
  cases hv : V010.deser dd' (dat m pos0 e) (st.pos - pos0) sc with
  | error c =>
    rw [hv] at hres hres'
    rw [hres, hres']
  | ok vp =>
    obtain ⟨val, rel'⟩ := vp
    rw [hv] at hres hres'
    obtain ⟨w1, hw1, hp1, _, hA1⟩ := hres
    obtain ⟨w2, hw2, hp2, _, hA2⟩ := hres'
    rw [hw1, hw2]
    refine ⟨by omega, fun hs hpl => ?_⟩
    unfold After at hA1 hA2
    rw [if_pos hpl] at hA1
    rw [if_pos (by rw [← hf]; exact hpl)] at hA2
    rw [if_pos hs] at hA1 hA2
    exact ⟨hA1.1, hA2.1⟩

/-- The wrapped call of a fixed-size value in place meets `CallOk` when the call does. -/
theorem callOk_wrap {D : Descriptor} {e pos0 F i : Nat} {s : SlotRef} {sc : Nat} {st : DState}
    (h : CallOk D e pos0 F i s sc st) (hs : (nodeRec D i).sszSize ≠ 0) (p' n' : Nat) :
    CallOk D e pos0 F i ⟨p', s.b, s.form⟩ sc ⟨st.pos, n', st.writes⟩ := by
  obtain ⟨⟨⟨hi, hform, hwf, hpe, hpart⟩, hp0, hb1, hb2, hsc⟩, hF⟩ := h
  exact ⟨⟨⟨hi, hform, hwf, hpe, fun hp hz => absurd hz hs⟩, hp0, hb1, hb2, hsc⟩, hF⟩

section
open Ssz.Proofs.Reference.CallSite.DecodeChild
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Contract

variable {m m' : Memory} {a : DecodeValue.Args} {j sl room : Nat} {t : SlotRef} {sc : Nat} {st' : DState}

/-- Measure mode, a fixed-size child in place: the child's entry at `m'`, its result as the walk's
verdict for the call, and its reads and writes. `hs` is `ChildSetup` for the slot and cursor the
routine passes (the walk's numbers modulo 2^64), `hco` the `CallOk` of that call. -/
theorem wrap_entry (he : DecodeValue.entry m a) (hw0 : DecodeValue.writes m a = false)
    (hs : ChildSetup m m' a sl t sc st')
    (hco : CallOk (DecodeValue.D m a) (DecodeValue.endAddr m a) (DecodeValue.pos m a) (childFuel (DecodeValue.D m a))
      j t sc st')
    (hlev : levelsOf (DecodeValue.D m a) j ≤ levelsOf (DecodeValue.D m a) (DecodeValue.nodeIndex m a))
    (hfix : (nodeRec (DecodeValue.D m a) j).sszSize ≠ 0) :
    DecodeValue.entry m' (childArgs m a j sl room) ∧
    (∀ status m'', DecodeValue.result m' (childArgs m a j sl room) status m'' →
      match decWalk (DecodeValue.D m a) m (DecodeValue.endAddr m a) (childFuel (DecodeValue.D m a)) j t sc st' with
      | .error c => status = c
      | .ok st'' => status = Status.OK ∧ HoldsU64 m'' a.cursor st''.pos ∧ HoldsU64 m'' (a.cursor + 8) st''.next) ∧
    (∀ p, DecodeValue.readable m' (childArgs m a j sl room) p → DecodeValue.readable m a p ∨ Within sl 32 p) ∧
    (∀ p, DecodeValue.writable m' (childArgs m a j sl room) p → DecodeValue.writable m a p) := by
  obtain ⟨hx, _⟩ := id he
  obtain ⟨_, _, hr, _, hp, hn, hend, hwr⟩ := child_nums (j := j) (room := room) hx hs
  have hnode := child_nodeOf (room := room) hx hs hco.1.1.1
  have hp0 := hco.1.2.1
  have hpe := hco.1.1.2.2.2.1
  refine ⟨child_entry_core he hs hco.1 hlev ?_ ?_ ?_ ?_ (fun _ h0 => absurd h0 hfix), fun status m'' hres => ?_,
    fun p hp' => child_readable he hs hp0 hpe p hp', fun p hp' => ?_⟩
  · rw [DecodeValue.writeRegion_iff, hwr, hw0]; intro h'; cases h'
  · rw [DecodeValue.writeOk_iff, hwr, hw0]; intro h'; cases h'
  · rw [DecodeValue.measureOk_iff, hnode, hr, hn, hp, hend]
    intro _ h0; exact absurd h0 hfix
  · rw [DecodeValue.writeAligned_iff, hwr, hw0]; intro h'; cases h'
  · have hb := child_result (room := room) he hs hco status m'' hres
    generalize decWalk (DecodeValue.D m a) m (DecodeValue.endAddr m a) (childFuel (DecodeValue.D m a)) j t sc st' = W
      at hb ⊢
    cases W with
    | error c => exact hb
    | ok st'' => exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
  · rcases hp' with hp' | ⟨hw1, _⟩
    · exact Or.inl hp'
    · rw [hwr, hw0] at hw1; cases hw1

/-- **The wrapped call, stated for the caller's walk.** In measure mode, a child of fixed-size type
in place at the walk numbers `t.p` and `st'.next` (any size) is called with `wrapSlot t` and
`wrapState st'`. Its entry holds; its result is the caller's walk verdict for the unwrapped call
(`decWalk … t sc st'`), with `cursor.next` holding `st'.next mod 2^64`; and an accepted call leaves the
walk's `next` as it was. -/
theorem wrap_call (he : DecodeValue.entry m a) (hw0 : DecodeValue.writes m a = false)
    (hs : ChildSetup m m' a sl (wrapSlot t) sc (wrapState st'))
    (hco : CallOk (DecodeValue.D m a) (DecodeValue.endAddr m a) (DecodeValue.pos m a) (childFuel (DecodeValue.D m a))
      j t sc st')
    (hlev : levelsOf (DecodeValue.D m a) j ≤ levelsOf (DecodeValue.D m a) (DecodeValue.nodeIndex m a))
    (hfix : (nodeRec (DecodeValue.D m a) j).sszSize ≠ 0) :
    DecodeValue.entry m' (childArgs m a j sl room) ∧
    (∀ status m'', DecodeValue.result m' (childArgs m a j sl room) status m'' →
      match decWalk (DecodeValue.D m a) m (DecodeValue.endAddr m a) (childFuel (DecodeValue.D m a)) j t sc st' with
      | .error c => status = c
      | .ok st'' => status = Status.OK ∧ HoldsU64 m'' a.cursor st''.pos ∧
          HoldsU64 m'' (a.cursor + 8) (st'.next % 2 ^ 64) ∧ st''.next = st'.next) ∧
    (∀ p, DecodeValue.readable m' (childArgs m a j sl room) p → DecodeValue.readable m a p ∨ Within sl 32 p) ∧
    (∀ p, DecodeValue.writable m' (childArgs m a j sl room) p → DecodeValue.writable m a p) := by
  have hpl : t.form = formPlace := form_place hco.1.1.2.1 hfix
  have hcow := callOk_wrap hco hfix (t.p % 2 ^ 64) (st'.next % 2 ^ 64)
  obtain ⟨_, hN, hE⟩ := callOk_of_entry m a he []
  obtain ⟨hent, hres, hrd, hwr⟩ := wrap_entry (room := room) he hw0 hs hcow hlev hfix
  have hind := walk_slot_indep (m := m) hN hE hco hcow rfl rfl
  refine ⟨hent, fun status m'' hr => ?_, hrd, hwr⟩
  have hres' := hres status m'' hr
  generalize decWalk (DecodeValue.D m a) m (DecodeValue.endAddr m a) (childFuel (DecodeValue.D m a)) j t sc st' = W1
    at hind ⊢
  generalize decWalk (DecodeValue.D m a) m (DecodeValue.endAddr m a) (childFuel (DecodeValue.D m a)) j
    (wrapSlot t) sc (wrapState st') = W2 at hind hres'
  cases W1 with
  | error c =>
    cases W2 with
    | error c' => have hc : c = c' := hind; rw [hc]; exact hres'
    | ok r => exact absurd hind id
  | ok st'' =>
    cases W2 with
    | error c' => exact absurd hind id
    | ok r =>
      obtain ⟨hpr, hnx⟩ := hind
      obtain ⟨h1, h2, h3⟩ := hres'
      have hn1 : st''.next = st'.next := (hnx hfix hpl).1
      have hn2 : r.next = st'.next % 2 ^ 64 := (hnx hfix hpl).2
      exact ⟨h1, by rw [hpr]; exact h2, by rw [← hn2]; exact h3, hn1⟩

end

/-! ## Label 50 and the dispatch sum: the routine's word is the walk's number modulo 2^64 -/

theorem roundUp8_mod (x : Nat) : roundUp8 x % 2 ^ 64 = roundUp8 (x % 2 ^ 64) % 2 ^ 64 := by
  unfold roundUp8; omega

/-- `ROUND8` on a 64-bit word (`+ 7`, then clear the low three bits) of `P mod 2^64`, added to
`next`, is the walk's `next + roundUp8 P` modulo 2^64. -/
theorem next_add_mod (next P : Nat) :
    (next + ((P % 2 ^ 64 + 7) % 2 ^ 64) / 8 * 8) % 2 ^ 64 = (next + roundUp8 P) % 2 ^ 64 := by
  unfold roundUp8; omega

/-- The 64-bit product of label 50 (`mem_size × count`, wrapped) gives the same `next`. -/
theorem next_add_mul_mod (next mem cnt : Nat) :
    (next + (((mem * cnt) % 2 ^ 64 + 7) % 2 ^ 64) / 8 * 8) % 2 ^ 64 = (next + roundUp8 (mem * cnt)) % 2 ^ 64 :=
  next_add_mod next (mem * cnt)

/-! ## Where no wrap occurs -/

/-- A child of variable-size type: its slot address and the walk's `next` are below 2^64
(`top_fit`, the variable-size part). -/
theorem top_fit_var (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (h : CallSite.DecodeChild.TopCall m a j t sc st')
    (hs : (nodeRec (Contract.DecodeValue.D m a) j).sszSize = 0) : t.p < 2 ^ 64 ∧ st'.next < 2 ^ 64 :=
  (DecodeRequests2.top_fit m a he h).2.2 (Or.inr hs)

/-- An accepted call's final `pos` and `next` are below 2^64, so the word the routine leaves is
the walk's number, with no reduction. -/
theorem accepted_next_lt (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (r : Decoded) (hr : Contract.DecodeValue.reference m a = .ok r) :
    r.pos < 2 ^ 64 ∧ r.next < 2 ^ 64 :=
  DecodeEntry3.reference_next_lt m a he r hr

end Ssz.Proofs.Reference.DecodeMeasureWrap
