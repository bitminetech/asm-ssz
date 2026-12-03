import SszProofs.Reference.CallSiteEncodeChildReads

/-!
Call-site lemmas, part 7m: the value bytes the encode walk reads, from
`EncodeValue.entry m a` alone, in the form of the contract's `readable` (the value part,
`slotSpan`).

`InReads m a x n`: `[x, x + n)` fits below 2^64 and each of its bytes is
`EncodeValue.readable m a`. With `D := descriptorAt m a.desc`, `i := nodeIndex m a`,
`s := slotRef m a`:
- `ref_top_reads`, `ref_place_reads`: the 16-byte `PartRef`;
- `part_byteList_reads`, `part_bitList_reads`: the part's bytes;
- `elems_basic_reads`: basic elements in place, ending below 2^64;
- `elems_var_reads`: nested element `k`: 8-byte size header, step, no wrap;
- `elems_comp_reads`: composite element `k` in place, ending below 2^64;
- `fields_reads`: field `k`: in-place bytes or 16-byte `PartRef`.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.EncodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0

local notation "Ei" => Ssz.Contract.EncodeValue.nodeIndex
local notation "Es" => Ssz.Contract.EncodeValue.slotRef

/-- `[x, x + n)` fits below 2^64 and is readable by the call. -/
def InReads (m : Memory) (a : EncodeCall.EArgs) (x n : Nat) : Prop :=
  x + n ≤ 2 ^ 64 ∧ ∀ q, Within x n q → Ssz.Contract.EncodeValue.readable m a q

section
variable {m : Memory} {a : EncodeCall.EArgs}

set_option maxHeartbeats 1000000 in
theorem reads_of_span {x n : Nat} (h : InSpan (descriptorAt m a.desc) m (Ei m a) (Es m a) x n) : InReads m a x n := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun q hq => ?_⟩
  have h' := h2 q hq
  have hD : Ssz.Contract.EncodeValue.D m a = descriptorAt m a.desc := rfl
  have hp2 : slotSpan (Ssz.Contract.EncodeValue.D m a) m (Ei m a) (Es m a) q := by rw [hD]; exact h'
  exact Or.inr (Or.inr (Or.inr hp2))

theorem inSpan_sub {D : Descriptor} {i : Nat} {s : SlotRef} {x n n' : Nat} (h : InSpan D m i s x n) (hn : n' ≤ n) :
    InSpan D m i s x n' :=
  ⟨by have := h.1; omega, fun q hq => h.2 q (by unfold Within at hq ⊢; omega)⟩

theorem entry_parts (he : Ssz.Contract.EncodeValue.entry m a) :
    DescriptorValid m a.desc ∧ SlotValid (descriptorAt m a.desc) m (Ei m a) (Es m a) ∧
      ∃ pb, encodeValue (descriptorAt m a.desc) m (Ei m a) (Es m a) = .ok pb := by
  obtain ⟨hx, _, _, _, hsv, _, _, _, _, _, ⟨pb, hpb, _⟩, _⟩ := id he
  exact ⟨hx.1, hsv, pb, hpb⟩

theorem ref_top_reads (he : Ssz.Contract.EncodeValue.entry m a) (hf : (Es m a).form ≠ formPlace)
    (hk : (nodeRec (descriptorAt m a.desc) (Ei m a)).kind ≠ kindContainer) : InReads m a ((Es m a).p + 8) 16 := by
  obtain ⟨hv, hsv, _⟩ := entry_parts he
  exact reads_of_span (ref_top hv.2.2.2.2.2.2.2.2.1 hsv hf hk)

theorem ref_place_reads (he : Ssz.Contract.EncodeValue.entry m a) (hf : (Es m a).form = formPlace)
    (hs : (nodeRec (descriptorAt m a.desc) (Ei m a)).sszSize = 0) : InReads m a (Es m a).p 16 := by
  obtain ⟨_, hsv, _⟩ := entry_parts he
  exact reads_of_span (ref_place hsv hf hs)

theorem part_byteList_reads (he : Ssz.Contract.EncodeValue.entry m a) {r b : Nat}
    (hrb : PartAt (Es m a) (nodeRec (descriptorAt m a.desc) (Ei m a)) r b)
    (hk : (nodeRec (descriptorAt m a.desc) (Ei m a)).kind = kindByteList) :
    InReads m a (b + partOffset m r) (partCount m r) := by
  obtain ⟨hv, hsv, _⟩ := entry_parts he
  exact reads_of_span (part_byteList hv.2.2.2.2.2.2.2.2.1 hsv hrb hk)

theorem part_bitList_reads (he : Ssz.Contract.EncodeValue.entry m a) {r b : Nat}
    (hrb : PartAt (Es m a) (nodeRec (descriptorAt m a.desc) (Ei m a)) r b)
    (hk : (nodeRec (descriptorAt m a.desc) (Ei m a)).kind = kindBitList) :
    InReads m a (b + partOffset m r) ((partCount m r + 7) / 8) := by
  obtain ⟨hv, hsv, _⟩ := entry_parts he
  exact reads_of_span (part_bitList hv.2.2.2.2.2.2.2.2.1 hsv hrb hk)

theorem elems_basic_reads (he : Ssz.Contract.EncodeValue.entry m a) {e c v : Nat}
    (hb : encBody (descriptorAt m a.desc) m (Ei m a) (Es m a) = .elems e c v)
    (hs : (nodeRec (descriptorAt m a.desc) e).sszSize ≠ 0)
    (hk : (nodeRec (descriptorAt m a.desc) e).kind ≤ kindBoolean) :
    v + c * (nodeRec (descriptorAt m a.desc) e).sszSize < 2 ^ 64 ∧
      InReads m a v (c * (nodeRec (descriptorAt m a.desc) e).sszSize) := by
  obtain ⟨hv, hsv, _⟩ := entry_parts he
  obtain ⟨h1, h2⟩ := elems_basic_in hv hsv hb hs hk
  exact ⟨h1, reads_of_span h2⟩

theorem elems_comp_reads (he : Ssz.Contract.EncodeValue.entry m a) {e c v k : Nat}
    (hb : encBody (descriptorAt m a.desc) m (Ei m a) (Es m a) = .elems e c v)
    (hs : (nodeRec (descriptorAt m a.desc) e).sszSize ≠ 0)
    (hbk : ¬(nodeRec (descriptorAt m a.desc) e).kind ≤ kindBoolean) (hk : k < c) :
    v + k * (nodeRec (descriptorAt m a.desc) e).memSize + (nodeRec (descriptorAt m a.desc) e).memSize < 2 ^ 64 ∧
      InReads m a (v + k * (nodeRec (descriptorAt m a.desc) e).memSize) (nodeRec (descriptorAt m a.desc) e).memSize := by
  obtain ⟨hv, hsv, pb, hpb⟩ := entry_parts he
  obtain ⟨h1, h2⟩ := elems_comp_in hv hsv hpb hb hs hbk hk
  exact ⟨h1, reads_of_span h2⟩

theorem elems_var_reads (he : Ssz.Contract.EncodeValue.entry m a) {e c v k : Nat}
    (hb : encBody (descriptorAt m a.desc) m (Ei m a) (Es m a) = .elems e c v)
    (hs : (nodeRec (descriptorAt m a.desc) e).sszSize = 0) (hk : k < c) :
    8 ≤ u64At m (walkFrom m k v) ∧ InReads m a (walkFrom m k v) 8 ∧
      InReads m a (walkFrom m k v) (u64At m (walkFrom m k v)) ∧
      walkFrom m (k + 1) v = walkFrom m k v + u64At m (walkFrom m k v) ∧
      walkFrom m k v + u64At m (walkFrom m k v) < 2 ^ 64 := by
  obtain ⟨hv, hsv, pb, hpb⟩ := entry_parts he
  obtain ⟨h8, h2, h3, h4⟩ := elems_var_in hv hsv hpb hb hs hk
  exact ⟨h8, reads_of_span (inSpan_sub h2 h8), reads_of_span h2, h3, h4⟩

theorem fields_reads (he : Ssz.Contract.EncodeValue.entry m a) {v k : Nat}
    (hb : encBody (descriptorAt m a.desc) m (Ei m a) (Es m a) = .fields v)
    (hk : k < (fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a))).length) :
    (fieldVariable ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]) = false →
      v + ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]).memOffset +
        (nodeRec (descriptorAt m a.desc)
          ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]).node).memSize < 2 ^ 64 ∧
      InReads m a (v + ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]).memOffset)
        (nodeRec (descriptorAt m a.desc)
          ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]).node).memSize) ∧
    (fieldVariable ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]) = true →
      InReads m a (v + ((fieldRecs (descriptorAt m a.desc) (nodeRec (descriptorAt m a.desc) (Ei m a)))[k]).memOffset) 16) := by
  obtain ⟨hv, hsv, pb, hpb⟩ := entry_parts he
  obtain ⟨h1, h2⟩ := fields_in hv hsv hpb hb hk
  exact ⟨fun h => ⟨(h1 h).1, reads_of_span (h1 h).2⟩, fun h => reads_of_span (h2 h)⟩

end

end Ssz.Proofs.Reference.CallSite.EncodeChild
