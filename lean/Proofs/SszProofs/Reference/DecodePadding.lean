import SszProofs.Reference.DecodeRequests2

/-!
Padding of `ssz_decode_value` in write mode (decision note
`agent-reference/HANDOFF-decode-padding.md`).

The contract promises `HoldsWritten` for the bytes the reference writes, and (`unchanged`)
nothing outside `writable`. It did not say that a byte of the value region that the
reference does not write keeps its value. `ssz_deserialize` zeroes the value and then
decodes, so it needs exactly that.

- `WrittenAt ws p`: some image of `ws` has a written byte at address `p`.
- `written_iff_stored_gen`, `written_iff_stored`: the bytes the reference writes are exactly the
  bytes the stores of the accepted walk leave (any call; the entry form). With it, "a byte no
  store of the walk covers keeps its value" and "a byte the reference does not write keeps its
  value" are the same statement.
- `keep_of_walk`: the contract clause from the walk form every ISA proof already has;
  `stores_keep`: the walk form from the contract clause.
- `child_keep`: a child call of the top step keeps the walk form (self calls).
- `decodeValue_link_entry_keep`: `decodeValue_link_entry` with the walk form of the clause;
  `byte_of_resultKeep`: the `DeserializeHolds` byte statement for `ssz_deserialize`.
-/
set_option linter.unusedSectionVars false

namespace Ssz.Proofs.Reference.DecodePadding

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry3
  Ssz.Proofs.Reference.DecodeRequests Ssz.Proofs.Reference.DecodeRequests2

/-- Address `p` is a written byte of an image of `ws` (the bytes `HoldsWritten` fixes). -/
def WrittenAt (ws : List (Nat × Image)) (p : Address) : Prop :=
  ∃ w ∈ ws, ∃ k, k < w.2.size ∧ w.2.written[k]?.getD false = true ∧ addr (w.1 + k) = p

/-- The byte the stores leave at each address (0 where none), as a memory. -/
def storeMem (ws : List (Nat × ByteArray)) : Memory := fun q => (lastStore ws q.toNat).getD 0 |>.toBitVec

theorem toNat_addr_lt {x : Nat} (h : x < 2 ^ 64) : (addr x).toNat = x := by
  simp only [addr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem addr_toNat (p : Address) : addr p.toNat = p := by
  simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem holds_storeMem {ws : List (Nat × ByteArray)} (hfit : ∀ x y, lastStore ws x = some y → x < 2 ^ 64) :
    HoldsStores (storeMem ws) ws := by
  intro x y hx
  have h64 := hfit x y hx
  unfold byteAt storeMem
  simp only [toNat_addr_lt h64, hx, Option.getD_some]

/-- Both directions between the stores of an accepted walk and the images the reference lists,
for any call `(i, s, scope, pos, next, e)` the walk and `decodeValue` agree on
(`DecodeComposes` and its converse `decodeComposes_conv`). -/
theorem facts_gen (m : Memory) (d i : Nat) (s : SlotRef) (scope pos next e : Nat)
    (hdv : DescriptorValid m d) (hi : i < (descriptorAt m d).nodesCount) (hpe : pos ≤ e)
    (hform : s.form = formPlace ∨
      ((nodeRec (descriptorAt m d) i).sszSize = 0 ∧ (s.form = formNested ∨ s.form = formTop)))
    (hwf : ∃ dd, (descriptorAt m d).descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hpart : s.form = formPlace → (nodeRec (descriptorAt m d) i).sszSize = 0 → s.p + 16 ≤ next)
    (r : Decoded) (hr : decodeValue (descriptorAt m d) m i s scope pos next e = .ok r) (st : DState)
    (hst : decWalk (descriptorAt m d) m e (valueFuel (descriptorAt m d)) i s scope ⟨pos, next, []⟩ = .ok st) :
    (∀ m', HoldsStores m' st.writes → ∀ w ∈ r.writes, HoldsWritten m' w.1 w.2) ∧
    (∀ m', (∀ w ∈ r.writes, HoldsWritten m' w.1 w.2) → HoldsStores m' st.writes) := by
  obtain ⟨_, hok⟩ := decodeComposes m d _ _ _ _ _ _ hdv hi hpe hform hwf hpart
  obtain ⟨st0, hst0, _, _, hhold⟩ := hok r hr
  have e : (Except.ok st0 : Except Nat DState) = Except.ok st := hst0.symm.trans hst
  cases e
  exact ⟨hhold, fun m' hm => decodeComposes_conv m d _ _ _ _ _ _ hdv hi hpe hform hwf hpart r hr st hst0 m' hm⟩

theorem uint8_succ_ne (y : UInt8) : y + 1 ≠ y := by
  intro h
  have h1 := congrArg UInt8.toNat h
  have h2 := UInt8.toNat_lt y
  rw [UInt8.toNat_add] at h1
  simp only [UInt8.toNat_one] at h1
  omega

theorem byteAt_update_same (m : Memory) (p : Address) (v : UInt8) :
    byteAt (Function.update m p v.toBitVec) p.toNat = v := by
  unfold byteAt
  rw [addr_toNat, Function.update_self]

theorem byteAt_update_ne (m : Memory) (p : Address) (v : BitVec 8) (x : Nat) (h : addr x ≠ p) :
    byteAt (Function.update m p v) x = byteAt m x := by
  unfold byteAt
  rw [Function.update_of_ne h]

/-- **The bytes the reference writes are the bytes the walk stores** (any call). When every
store of the walk lies below 2^64, address `p` is a written byte of an image of `r.writes`
exactly when the stores of `st` cover `p`. -/
theorem written_iff_stored_gen (m : Memory) (d i : Nat) (s : SlotRef) (scope pos next e : Nat)
    (hdv : DescriptorValid m d) (hi : i < (descriptorAt m d).nodesCount) (hpe : pos ≤ e)
    (hform : s.form = formPlace ∨
      ((nodeRec (descriptorAt m d) i).sszSize = 0 ∧ (s.form = formNested ∨ s.form = formTop)))
    (hwf : ∃ dd, (descriptorAt m d).descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hpart : s.form = formPlace → (nodeRec (descriptorAt m d) i).sszSize = 0 → s.p + 16 ≤ next)
    (r : Decoded) (hr : decodeValue (descriptorAt m d) m i s scope pos next e = .ok r) (st : DState)
    (hst : decWalk (descriptorAt m d) m e (valueFuel (descriptorAt m d)) i s scope ⟨pos, next, []⟩ = .ok st)
    (hfit : ∀ x y, lastStore st.writes x = some y → x < 2 ^ 64) (p : Address) :
    WrittenAt r.writes p ↔ lastStore st.writes p.toNat ≠ none := by
  obtain ⟨hA, hB⟩ := facts_gen m d i s scope pos next e hdv hi hpe hform hwf hpart r hr st hst
  constructor
  · intro hw hnone
    obtain ⟨w, hwm, k, hk, hwr, hadr⟩ := hw
    have hS : HoldsStores (Function.update (storeMem st.writes) p (w.2.bytes[k]! + 1).toBitVec) st.writes := by
      intro x y hx
      have h64 := hfit x y hx
      have hne : addr x ≠ p := by
        intro h
        have : x = p.toNat := by rw [← h, toNat_addr_lt h64]
        rw [← this] at hnone
        rw [hnone] at hx; cases hx
      rw [byteAt_update_ne _ _ _ _ hne]
      exact holds_storeMem hfit x y hx
    have h := hA _ hS w hwm k hk hwr
    unfold byteAt at h
    rw [hadr, Function.update_self] at h
    exact uint8_succ_ne _ (show w.2.bytes[k]! + 1 = w.2.bytes[k]! from h)
  · intro hne
    by_contra hnw
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
    have hW : ∀ w ∈ r.writes, HoldsWritten (Function.update (storeMem st.writes) p (y + 1).toBitVec) w.1 w.2 := by
      intro w hw k hk hwr
      have hne' : addr (w.1 + k) ≠ p := fun h => hnw ⟨w, hw, k, hk, hwr, h⟩
      rw [byteAt_update_ne _ _ _ _ hne']
      exact hA _ (holds_storeMem hfit) w hw k hk hwr
    have h := hB _ hW p.toNat y hy
    rw [byteAt_update_same] at h
    exact uint8_succ_ne y h

/-- Entry form of `facts_gen`. -/
theorem walk_facts (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (r : Decoded) (hr : Contract.DecodeValue.reference m a = .ok r) (st : DState)
    (hst : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st) :
    (∀ m', HoldsStores m' st.writes → ∀ w ∈ r.writes, HoldsWritten m' w.1 w.2) ∧
    (∀ m', (∀ w ∈ r.writes, HoldsWritten m' w.1 w.2) → HoldsStores m' st.writes) := by
  have he1 := he
  obtain ⟨⟨hdv, _⟩, hnode, _, _, _, _, hpe, _, hform, _, _, _, hpart, _, hwf, _⟩ := he1
  have hi := nodeIndex_lt _ _ hnode
  have hnr := node_getD_eq m a hi
  have hform' : (Contract.DecodeValue.slotRef m a).form = formPlace ∨
      ((nodeRec (descriptorAt m a.desc) (Contract.DecodeValue.nodeIndex m a)).sszSize = 0 ∧
        ((Contract.DecodeValue.slotRef m a).form = formNested ∨ (Contract.DecodeValue.slotRef m a).form = formTop)) := by
    simp only [Contract.DecodeValue.D] at hform hnr; rw [hnr] at hform; exact hform
  have hpart' : (Contract.DecodeValue.slotRef m a).form = formPlace →
      (nodeRec (descriptorAt m a.desc) (Contract.DecodeValue.nodeIndex m a)).sszSize = 0 →
      (Contract.DecodeValue.slotRef m a).p + 16 ≤ Contract.DecodeValue.next m a := by
    intro h1 h2; apply hpart h1; simp only [Contract.DecodeValue.D] at h2 hnr ⊢; rw [hnr]; exact h2
  have hr' : decodeValue (descriptorAt m a.desc) m (Contract.DecodeValue.nodeIndex m a)
      (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a) (Contract.DecodeValue.pos m a)
      (Contract.DecodeValue.next m a) (Contract.DecodeValue.endAddr m a) = .ok r := by
    unfold Contract.DecodeValue.reference at hr; exact hr
  simp only [Contract.DecodeValue.D] at hst
  exact facts_gen m a.desc _ _ _ _ _ _ hdv hi hpe hform' hwf hpart' r hr' st hst

/-- **Entry form of `written_iff_stored_gen`.** In write mode, for the accepted reference `r`
and the accepted walk `st` of the entry, address `p` is a written byte of an image of
`r.writes` exactly when the stores of `st` cover `p`. -/
theorem written_iff_stored (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) (r : Decoded)
    (hr : Contract.DecodeValue.reference m a = .ok r) (st : DState)
    (hst : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st) (p : Address) :
    WrittenAt r.writes p ↔ lastStore st.writes p.toNat ≠ none := by
  have he1 := he
  obtain ⟨⟨hdv, _⟩, hnode, _, _, _, _, hpe, _, hform, _, _, _, hpart, _, hwf, _⟩ := he1
  have hi := nodeIndex_lt _ _ hnode
  have hnr := node_getD_eq m a hi
  have hform' : (Contract.DecodeValue.slotRef m a).form = formPlace ∨
      ((nodeRec (descriptorAt m a.desc) (Contract.DecodeValue.nodeIndex m a)).sszSize = 0 ∧
        ((Contract.DecodeValue.slotRef m a).form = formNested ∨ (Contract.DecodeValue.slotRef m a).form = formTop)) := by
    simp only [Contract.DecodeValue.D] at hform hnr; rw [hnr] at hform; exact hform
  have hpart' : (Contract.DecodeValue.slotRef m a).form = formPlace →
      (nodeRec (descriptorAt m a.desc) (Contract.DecodeValue.nodeIndex m a)).sszSize = 0 →
      (Contract.DecodeValue.slotRef m a).p + 16 ≤ Contract.DecodeValue.next m a := by
    intro h1 h2; apply hpart h1; simp only [Contract.DecodeValue.D] at h2 hnr ⊢; rw [hnr]; exact h2
  have hr' : decodeValue (descriptorAt m a.desc) m (Contract.DecodeValue.nodeIndex m a)
      (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a) (Contract.DecodeValue.pos m a)
      (Contract.DecodeValue.next m a) (Contract.DecodeValue.endAddr m a) = .ok r := by
    unfold Contract.DecodeValue.reference at hr; exact hr
  have hfit := lastStore_lt m a he hw1 st hst
  simp only [Contract.DecodeValue.D] at hst
  exact written_iff_stored_gen m a.desc _ _ _ _ _ _ hdv hi hpe hform' hwf hpart' r hr' st hst hfit p

/-- **A child call keeps the clause.** A child call `(j, t, sc)` of the top step from `st'` that
the walk accepts with `st''` (`st''.writes = st'.writes ++ ws`): bytes of `V` that the child's
reference does not write are as they were between `m1` and `m2` (the contract clause of the
child), then bytes of `V` that `ws` does not cover are as they were. -/
theorem child_keep (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' st'' : DState} (h : CallSite.DecodeChild.TopCall m a j t sc st')
    (hok : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
      (CallSite.DecodeChild.childFuel (Contract.DecodeValue.D m a)) j t sc st' = .ok st'')
    (hfit : ∀ x y, lastStore st''.writes x = some y → x < 2 ^ 64)
    (r : Decoded)
    (hr : decodeValue (Contract.DecodeValue.D m a) m j t sc st'.pos st'.next (Contract.DecodeValue.endAddr m a) = .ok r)
    (V : Address → Prop) (m1 m2 : Memory) (hm : ∀ p, V p → ¬WrittenAt r.writes p → m2 p = m1 p) :
    ∃ ws, st''.writes = st'.writes ++ ws ∧ ∀ p, V p → lastStore ws p.toNat = none → m2 p = m1 p := by
  obtain ⟨hx, _⟩ := id he
  obtain ⟨hco, _⟩ := CallSite.DecodeChild.top_callOk he h
  obtain ⟨⟨hjl, hform, hwf, hpe, hpart⟩, hp0, _⟩ := hco.1
  rw [child_walk_prefix he h] at hok
  cases hw : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
      (valueFuel (Contract.DecodeValue.D m a)) j t sc ⟨st'.pos, st'.next, []⟩ with
  | error c => rw [hw] at hok; cases hok
  | ok r0 =>
    rw [hw] at hok
    simp only [shiftR_ok, Except.ok.injEq] at hok
    subst hok
    refine ⟨r0.writes, rfl, ?_⟩
    have hfit0 : ∀ x y, lastStore r0.writes x = some y → x < 2 ^ 64 := by
      intro x y hx0
      refine hfit x y ?_
      show lastStore (st'.writes ++ r0.writes) x = some y
      rw [lastStore_append, hx0]; rfl
    intro p hp hn
    apply hm p hp
    intro hw'
    exact (written_iff_stored_gen m a.desc j t sc st'.pos st'.next _ hx.1 hjl hpe hform hwf hpart r hr r0 hw
      hfit0 p).mp hw' hn

/-- **The contract clause from the walk.** If every byte of `V` that no store of the accepted
walk covers is as it was in `m'`, then every byte of `V` that the reference does not write
is as it was. -/
theorem keep_of_walk (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) (r : Decoded)
    (hr : Contract.DecodeValue.reference m a = .ok r) (st : DState)
    (hst : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st)
    (V : Address → Prop) (m' : Memory)
    (hk : ∀ p, V p → lastStore st.writes p.toNat = none → m' p = m p) :
    ∀ p, V p → ¬WrittenAt r.writes p → m' p = m p := by
  intro p hp hn
  apply hk p hp
  by_contra h
  exact hn ((written_iff_stored m a he hw1 r hr st hst p).mpr h)

/-- **The walk form from the contract clause** (for `ssz_deserialize`, `DeserializeHolds`):
every byte of `V` that no store of the accepted walk covers is as it was. -/
theorem stores_keep (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) (r : Decoded)
    (hr : Contract.DecodeValue.reference m a = .ok r) (st : DState)
    (hst : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st)
    (V : Address → Prop) (m' : Memory)
    (hk : ∀ p, V p → ¬WrittenAt r.writes p → m' p = m p) :
    ∀ p, V p → lastStore st.writes p.toNat = none → m' p = m p := by
  intro p hp hn
  apply hk p hp
  intro hw
  exact (written_iff_stored m a he hw1 r hr st hst p).mp hw hn

/-! ## Bridge to the proposed contract

`resultKeep` is `Contract.DecodeValue.result` with the proposed fifth conjunct (note, section
"Exact contract diff"). Once the contract carries the conjunct, `result` is `resultKeep`
and this section is replaced by `decodeValue_link_entry` taking the extra walk conjunct. -/

/-- The proposed `Contract.DecodeValue.result`. -/
def resultKeep (m : Memory) (a : Contract.DecodeValue.Args) (status : Nat) (m' : Memory) : Prop :=
  Contract.DecodeValue.result m a status m' ∧
    ∀ r, Contract.DecodeValue.reference m a = .ok r → Contract.DecodeValue.writes m a = true →
      ∀ p, Contract.DecodeValue.valueRegion m a p → ¬WrittenAt r.writes p → m' p = m p

/-- `decodeValue_link_entry` with the walk form of the clause: the contract result with the
proposed conjunct, from the walk's verdict, its cursor, its stores, and the bytes of the value
region that no store covers. -/
theorem decodeValue_link_entry_keep (m : Memory) (a : Contract.DecodeValue.Args)
    (he : Contract.DecodeValue.entry m a) (status : Nat) (m' : Memory)
    (hw : match decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ with
      | .ok st => status = Status.OK ∧ u64At m' a.cursor = st.pos ∧ u64At m' (a.cursor + 8) = st.next ∧
          (Contract.DecodeValue.writes m a = true → HoldsStores m' st.writes) ∧
          (Contract.DecodeValue.writes m a = true → ∀ p, Contract.DecodeValue.valueRegion m a p →
            lastStore st.writes p.toNat = none → m' p = m p)
      | .error c => status = c) :
    resultKeep m a status m' := by
  refine ⟨decodeValue_link_entry m a he status m' ?_, ?_⟩
  · cases hwk : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ with
    | error c => rw [hwk] at hw; exact hw
    | ok st =>
      rw [hwk] at hw
      obtain ⟨h1, h2, h3, h4, _⟩ := hw
      exact ⟨h1, h2, h3, h4⟩
  · intro r hr hw1
    obtain ⟨st, hst, _, _⟩ := walk_of_reference m a he r hr
    rw [hst] at hw
    exact keep_of_walk m a he hw1 r hr st hst _ m' (hw.2.2.2.2 hw1)

/-- **For `ssz_deserialize`.** After the decode in write mode, a byte of the value region is the
byte the walk's last store leaves there, or 0 when no store covers it and it was 0 before
(the zero fill): the `DeserializeHolds` byte statement, from the contract result with the
proposed conjunct. -/
theorem byte_of_resultKeep (m : Memory) (a : Contract.DecodeValue.Args) (he : Contract.DecodeValue.entry m a)
    (hw1 : Contract.DecodeValue.writes m a = true) (r : Decoded)
    (hr : Contract.DecodeValue.reference m a = .ok r) (st : DState)
    (hst : decWalk (Contract.DecodeValue.D m a) m (Contract.DecodeValue.endAddr m a)
        (valueFuel (Contract.DecodeValue.D m a)) (Contract.DecodeValue.nodeIndex m a)
        (Contract.DecodeValue.slotRef m a) (Contract.DecodeValue.scope m a)
        ⟨Contract.DecodeValue.pos m a, Contract.DecodeValue.next m a, []⟩ = .ok st)
    (m'' : Memory) (hres : resultKeep m a 0 m'') (x : Nat) (hx : x < 2 ^ 64) (hV : Contract.DecodeValue.valueRegion m a (addr x))
    (hz : byteAt m x = 0) : byteAt m'' x = (lastStore st.writes x).getD 0 := by
  cases hl : lastStore st.writes x with
  | some y =>
    exact holds_of_result m a he hw1 m'' hres.1 st hst x y hl
  | none =>
    have h := stores_keep m a he hw1 r hr st hst _ m'' (hres.2 r hr hw1) (addr x) hV
      (by rw [toNat_addr_lt hx, hl])
    have e : byteAt m'' x = byteAt m x := by unfold byteAt; rw [h]
    rw [e, hz]; rfl

end Ssz.Proofs.Reference.DecodePadding

#print axioms Ssz.Proofs.Reference.DecodePadding.walk_facts
#print axioms Ssz.Proofs.Reference.DecodePadding.written_iff_stored
#print axioms Ssz.Proofs.Reference.DecodePadding.keep_of_walk
#print axioms Ssz.Proofs.Reference.DecodePadding.stores_keep
#print axioms Ssz.Proofs.Reference.DecodePadding.decodeValue_link_entry_keep
#print axioms Ssz.Proofs.Reference.DecodePadding.byte_of_resultKeep
#print axioms Ssz.Proofs.Reference.DecodePadding.child_keep
#print axioms Ssz.Proofs.Reference.DecodePadding.written_iff_stored_gen
