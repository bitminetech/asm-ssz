import SszProofs.Reference.CallSiteEncodeChildSlot
import SszProofs.Reference.CallSiteEncode

/-!
Call-site lemmas, part 7i: `ssz_encode_value` → `ssz_encode_value` with the walk position
derived, not assumed.

`EncodeCall.encode_call` takes three facts about the call as hypotheses: `hcb` (the child's
encoding exists), `hroom` (the walk state size plus the child's length is at most the
parent's length) and `hjl` (the child node has at most the parent's levels), and two more
about the child slot: `hcv` (it is valid) and `hsub` (its bytes are the parent's). Here the
call is named by the relation `EncCall` of the walk of the parent (node `Ei`, slot `Es`, from
the empty walk state at the parent's `cursor.out`), and all five facts follow from the
parent's entry (`child_walk`, `child_slot`). The child's `cursor.out` is the parent's plus `pre.size` (`ChildSetup.cur` with
`o = pre.size`).

`encode_call_child` gives, for the child's walk bytes `cb` and verdict `ok`:
- `ChildOk`: the reference gives `cb` when `ok`, else `RANGE`; the walk appends `cb`;
- the walk state right after the call is `pre ++ cb`, and `pre.size + cb.size` is at most
  the parent's walk length (so in write mode the child's output lies inside the parent's);
- a child of a fixed-size type is not refused; in write mode no child is refused;
- the child node has fewer levels than the parent's;
- the three conclusions of `EncodeCall.encode_call`: (a) the child's entry at the call
  memory, (b) its result in the caller's terms, (c) its readable and writable bytes inside
  the caller's.

`encode_call_elem_fixed`, `encode_call_elem_var`, `encode_call_field_fixed`,
`encode_call_field_var` are the same lemma at each of the four `SER_CHILD` call sites.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.EncodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.EncodeCall

local notation "Ei" => Ssz.Contract.EncodeValue.nodeIndex
local notation "Es" => Ssz.Contract.EncodeValue.slotRef
local notation "Eout" => Ssz.Contract.EncodeValue.out
local notation "Elen" => Ssz.Contract.EncodeValue.encodedLength

/-- The walk of the parent's call, at the parent's fuel, from the empty walk state. -/
abbrev ParentCall (m : Memory) (a : EArgs) (j : Nat) (t : SlotRef) (pre : ByteArray) : Prop :=
  EncCall (descriptorAt m a.desc) m (encWalk (descriptorAt m a.desc) m (fuelC (descriptorAt m a.desc)))
    (Ei m a) (Es m a) .empty j t pre

/-- The four conclusions of `EncodeCall.encode_call` for a child call whose walk state is `pre`,
whose walk bytes are `cb` and whose verdict is `ok`. -/
def CallFacts (m m' : Memory) (a : EArgs) (j sl : Nat) (pre cb : ByteArray) (ok : Bool) : Prop :=
  Ssz.Contract.EncodeValue.entry m' (childArgs m a j sl) ∧
    (∀ st m'', Ssz.Contract.EncodeValue.result m' (childArgs m a j sl) st m'' →
      (ok = true → st = Status.OK ∧ HoldsU64 m'' a.cursor (Eout m a + pre.size + cb.size) ∧
        (Ssz.Contract.EncodeValue.writes m a = true → HoldsBytes m'' (Eout m a + pre.size) cb)) ∧
      (ok = false → st = Status.RANGE)) ∧
    (∀ p, Ssz.Contract.EncodeValue.readable m' (childArgs m a j sl) p →
      Ssz.Contract.EncodeValue.readable m a p ∨ Within sl 32 p) ∧
    (∀ p, Ssz.Contract.EncodeValue.writable m' (childArgs m a j sl) p → Ssz.Contract.EncodeValue.writable m a p)

section
variable {m m' : Memory} {a : EArgs} {j sl : Nat} {t : SlotRef} {pre : ByteArray}

/-- The walk facts of a child call, from the parent's entry alone: the child's bytes `cb`
and verdict `ok` (`ChildOk`), the walk state after the call, the room, the levels; a child
of a fixed-size type is not refused; in write mode no child is refused. -/
theorem child_walk (he : Ssz.Contract.EncodeValue.entry m a) (hc : ParentCall m a j t pre) :
    ∃ cb ok, ChildOk (descriptorAt m a.desc) m j t cb ok ∧
      encWalk (descriptorAt m a.desc) m (fuelC (descriptorAt m a.desc)) j t pre = pre ++ cb ∧
      pre.size + cb.size ≤ Elen m a ∧
      Measure.levelsOf (descriptorAt m a.desc) j + 1 ≤ Measure.levelsOf (descriptorAt m a.desc) (Ei m a) ∧
      ((nodeRec (descriptorAt m a.desc) j).sszSize ≠ 0 → ok = true) ∧
      (Ssz.Contract.EncodeValue.writes m a = true → ok = true) := by
  obtain ⟨hx, _, _, _, hsv, _, _, _, _, _, hwo, _⟩ := id he
  have hdv : DescriptorValid m a.desc := hx.1
  have hN : MerkleSeq.AllValid (descriptorAt m a.desc) := hdv.2.2.2.2.2.2.2.2.1
  have hne : (descriptorAt m a.desc).NoEmptyVector := hdv.2.2.2.2.2.2.2.2.2.2.2.1
  have hsv' : SlotValid (descriptorAt m a.desc) m (Ei m a) (Es m a) := hsv
  obtain ⟨cb, ok, hok, hwalk, hroom, hlv, hfx, hacc⟩ := call_ok hN hne hsv' hc
  exact ⟨cb, ok, hok, hwalk, hroom, hlv, hfx, fun hw => hacc (hwo hw)⟩

/-- The child slot of a call: valid, and inside the parent's bytes. -/
theorem child_slot (he : Ssz.Contract.EncodeValue.entry m a) (hc : ParentCall m a j t pre) :
    SlotValid (descriptorAt m a.desc) m j t ∧
      ∀ p, slotSpan (descriptorAt m a.desc) m j t p → slotSpan (descriptorAt m a.desc) m (Ei m a) (Es m a) p := by
  obtain ⟨hx, _, _, _, hsv, _⟩ := id he
  have hsv' : SlotValid (descriptorAt m a.desc) m (Ei m a) (Es m a) := hsv
  exact call_slot hx.1 hsv' hc

/-- The child call with its walk position derived from the parent's entry. -/
theorem encode_call_child (he : Ssz.Contract.EncodeValue.entry m a) (hs : ChildSetup m m' a j t sl pre.size)
    (hc : ParentCall m a j t pre) :
    ∃ cb ok, ChildOk (descriptorAt m a.desc) m j t cb ok ∧
      encWalk (descriptorAt m a.desc) m (fuelC (descriptorAt m a.desc)) j t pre = pre ++ cb ∧
      pre.size + cb.size ≤ Elen m a ∧
      Measure.levelsOf (descriptorAt m a.desc) j + 1 ≤ Measure.levelsOf (descriptorAt m a.desc) (Ei m a) ∧
      ((nodeRec (descriptorAt m a.desc) j).sszSize ≠ 0 → ok = true) ∧
      (Ssz.Contract.EncodeValue.writes m a = true → ok = true) ∧
      CallFacts m m' a j sl pre cb ok := by
  obtain ⟨cb, ok, hok, hwalk, hroom, hlv, hfx, hwok⟩ := child_walk he hc
  obtain ⟨hcv, hsub⟩ := child_slot he hc
  exact ⟨cb, ok, hok, hwalk, hroom, hlv, hfx, hwok,
    encode_call he hs hcv hsub hok.1 hok.2.2.2 hroom (by omega) hwok⟩

/-! ## The four call sites -/

/-- Label 60, composite branch: element `k` in place. -/
theorem encode_call_elem_fixed (he : Ssz.Contract.EncodeValue.entry m a) {e c v k : Nat}
    (hb : encBody (descriptorAt m a.desc) m (Ei m a) (Es m a) = .elems e c v)
    (hes : (nodeRec (descriptorAt m a.desc) e).sszSize ≠ 0)
    (hbk : ¬(nodeRec (descriptorAt m a.desc) e).kind ≤ kindBoolean) (hk : k < c)
    (hs : ChildSetup m m' a e (elemSlot (descriptorAt m a.desc) e v k) sl
      (elemPre (descriptorAt m a.desc) (encWalk (descriptorAt m a.desc) m (fuelC (descriptorAt m a.desc))) e v k
        .empty).size) :
    ∃ cb, ChildOk (descriptorAt m a.desc) m e (elemSlot (descriptorAt m a.desc) e v k) cb true ∧
      CallFacts m m' a e sl
        (elemPre (descriptorAt m a.desc) (encWalk (descriptorAt m a.desc) m (fuelC (descriptorAt m a.desc))) e v k
          .empty) cb true := by
  obtain ⟨cb, ok, h1, _, _, _, hfx, _, h6⟩ := encode_call_child he hs (.elemFixed hb hes hbk hk)
  have hok := hfx hes
  subst hok
  exact ⟨cb, h1, h6⟩

/-- Label 60, variable branch: nested element `k` after its offset. -/
theorem encode_call_elem_var (he : Ssz.Contract.EncodeValue.entry m a) {e c v k : Nat}
    (hb : encBody (descriptorAt m a.desc) m (Ei m a) (Es m a) = .elems e c v)
    (hes : (nodeRec (descriptorAt m a.desc) e).sszSize = 0) (hk : k < c)
    (hs : ChildSetup m m' a e (nestSlot m v k) sl
      (nestPre m (encWalk (descriptorAt m a.desc) m (fuelC (descriptorAt m a.desc))) e c v k .empty).size) :
    ∃ cb ok, ChildOk (descriptorAt m a.desc) m e (nestSlot m v k) cb ok ∧
      (Ssz.Contract.EncodeValue.writes m a = true → ok = true) ∧
      CallFacts m m' a e sl
        (nestPre m (encWalk (descriptorAt m a.desc) m (fuelC (descriptorAt m a.desc))) e c v k .empty) cb ok := by
  obtain ⟨cb, ok, h1, _, _, _, _, hw, h6⟩ := encode_call_child he hs (.elemVar hb hes hk)
  exact ⟨cb, ok, h1, hw, h6⟩

/-- Label 40, pass 1: fixed field `k` in place. -/
theorem encode_call_field_fixed (he : Ssz.Contract.EncodeValue.entry m a) {v k : Nat}
    (hb : encBody (descriptorAt m a.desc) m (Ei m a) (Es m a) = .fields v)
    (hk : k < (fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a))).length)
    (hv : fieldVariable ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]) = false)
    (hs : ChildSetup m m' a ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]).node
      (fieldSlot v ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k])) sl
      (fixedPre (encWalk (descriptorAt m a.desc) m (fuelC (descriptorAt m a.desc))) v
        (fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a))) k .empty).size) :
    ∃ cb ok, ChildOk (descriptorAt m a.desc) m
        ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]).node
        (fieldSlot v ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k])) cb ok ∧
      ((nodeRec (descriptorAt m a.desc)
        ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]).node).sszSize ≠ 0 →
          ok = true) ∧
      (Ssz.Contract.EncodeValue.writes m a = true → ok = true) ∧
      CallFacts m m' a ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]).node sl
        (fixedPre (encWalk (descriptorAt m a.desc) m (fuelC (descriptorAt m a.desc))) v
          (fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a))) k .empty) cb ok := by
  obtain ⟨cb, ok, h1, _, _, _, hfx, hw, h6⟩ := encode_call_child he hs (.fieldFixed hb hk hv)
  exact ⟨cb, ok, h1, hfx, hw, h6⟩

/-- Label 40, pass 2: variable field `k` after its offset. -/
theorem encode_call_field_var (he : Ssz.Contract.EncodeValue.entry m a) {v k : Nat}
    (hb : encBody (descriptorAt m a.desc) m (Ei m a) (Es m a) = .fields v)
    (hk : k < (fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a))).length)
    (hv : fieldVariable ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]) = true)
    (hs : ChildSetup m m' a ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]).node
      (fieldSlot v ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k])) sl
      (varPre (encWalk (descriptorAt m a.desc) m (fuelC (descriptorAt m a.desc))) v
        (fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a))) k .empty).size) :
    ∃ cb ok, ChildOk (descriptorAt m a.desc) m
        ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]).node
        (fieldSlot v ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k])) cb ok ∧
      (Ssz.Contract.EncodeValue.writes m a = true → ok = true) ∧
      CallFacts m m' a ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]).node sl
        (varPre (encWalk (descriptorAt m a.desc) m (fuelC (descriptorAt m a.desc))) v
          (fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a))) k .empty) cb ok := by
  obtain ⟨cb, ok, h1, _, _, _, _, hw, h6⟩ := encode_call_child he hs (.fieldVar hb hk hv)
  exact ⟨cb, ok, h1, hw, h6⟩

end

end Ssz.Proofs.Reference.CallSite.EncodeChild
