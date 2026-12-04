import SszProofs.Reference.DecodeBounds2

/-!
Every call the decode walk makes meets the entry bounds.

`WEntry2` is `WEntry` with the bounds of the decode contracts at the level of the walk:
`pos0 ≤ cursor.pos` for the start `pos0` of the encoding the first call sees,
`ctx.end ≤ 2^56` (so `ctx.end − pos0 < 2^57`), and a scope that is a u64 (below 2^64, or
the node's `ssz_size`, a u64 field). `CallOk` adds the walk fuel the call needs.

- `step_congr`: a call meeting `CallOk` gives the same result with any child function
  that agrees with the walk on the calls meeting `CallOk` one level down. So the step
  makes no child call outside `CallOk`: every child call is at a form with an entry
  lemma of `DecodeEntry` (labels 20, 30, 41, 49, 50, 67) and keeps the bounds.
- `oWalk_eq`: the walk in which every call outside `CallOk` is answered by an arbitrary
  oracle `o` is the walk itself, at every depth (no call the walk makes, at any depth,
  fails `CallOk`).
-/
namespace Ssz.Proofs.Reference.DecodeEntry2

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeBounds2

variable {D : Descriptor} {m : Memory} {e pos0 : Nat}

/-- The walk-level entry of `ssz_decode_value` with its bounds. -/
def WEntry2 (D : Descriptor) (e pos0 i : Nat) (s : SlotRef) (scope : Nat) (st : DState) : Prop :=
  WEntry D e i s st ∧ pos0 ≤ st.pos ∧ e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56 ∧
    (scope < 2 ^ 64 ∨ scope = (nodeRec D i).sszSize)

/-- A call meeting `WEntry2` with enough walk fuel. -/
def CallOk (D : Descriptor) (e pos0 F i : Nat) (s : SlotRef) (scope : Nat) (st : DState) : Prop :=
  WEntry2 D e pos0 i s scope st ∧ needW D i s ≤ F

/-- A child function that agrees with the walk at fuel `F` on the calls meeting `CallOk`. -/
def Agree (D : Descriptor) (m : Memory) (e pos0 F : Nat) (c : DecChild) : Prop :=
  ∀ j s sc st, CallOk D e pos0 F j s sc st → c j s sc st = decWalk D m e F j s sc st

theorem node_of_lt {i : Nat} (hi : i < D.nodesCount) : D.node? i = some (nodeRec D i) := by
  unfold Descriptor.node?; rw [if_pos hi]; rfl

theorem u32_lt (m : Memory) (a : Nat) : u32At m a < 2 ^ 32 := MerklePacked.readLE_lt m 4 a

theorem elem_order (hN : MerkleSeq.AllValid D) {i : Nat} {n : TypeNode} (hn : D.node? i = some n)
    (hk : n.kind = kindVector ∨ n.kind = kindList) : i < n.element ∧ n.element < D.nodesCount := by
  obtain ⟨n', x, hn', _, _, _, _, _, _, _, hseq, _⟩ := hN i (MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  exact hseq hk

/-- A call the walk accepts leaves `cursor.pos` in `[pos0, ctx.end]`. -/
theorem acc_pos (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (F i : Nat) (s : SlotRef) (scope : Nat)
    (st st' : DState) (h : CallOk D e pos0 F i s scope st) (hw : decWalk D m e F i s scope st = .ok st') :
    pos0 ≤ st'.pos ∧ st'.pos ≤ e := by
  obtain ⟨⟨⟨hi, hform, ⟨dd, hdd, hwd⟩, hpe, _⟩, hp0, _, _, _⟩, hF⟩ := h
  have hres := walkOk_all (m := m) (show pos0 ≤ e by omega) hN hE F i s scope (st.pos - pos0) D.fuel st dd hi hF
    hform hdd hwd (by omega) (by omega)
  rw [hw] at hres
  cases hv : V010.deser dd (dat m pos0 e) (st.pos - pos0) scope with
  | error c => rw [hv] at hres; cases hres
  | ok vp =>
    obtain ⟨val, rel'⟩ := vp
    rw [hv] at hres
    obtain ⟨_, h1, hp1, hl1, _⟩ := hres
    cases h1
    omega

/-! ## Loops -/

theorem foldlM_congr {α : Type} (I : DState → Prop) (f g : DState → α → Except Nat DState) :
    ∀ (l : List α) (st : DState), I st →
      (∀ st x, x ∈ l → I st → f st x = g st x ∧ ∀ st', g st x = .ok st' → I st') →
      l.foldlM f st = l.foldlM g st ∧ ∀ st', l.foldlM g st = .ok st' → I st'
  | [], st, hI, _ => ⟨rfl, fun st' h => by
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; exact h ▸ hI⟩
  | x :: rest, st, hI, hs => by
    obtain ⟨h1, h2⟩ := hs st x (by simp) hI
    simp only [List.foldlM_cons]
    rw [h1]
    cases hg : g st x with
    | error c => exact ⟨rfl, fun st' h => by simp [bind, Except.bind] at h⟩
    | ok st1 =>
      exact foldlM_congr I f g rest st1 (h2 st1 hg) (fun st y hy hI' => hs st y (by simp [hy]) hI')

/-- Labels 20 and 52: entries in place. -/
theorem fixedEntries_congr (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindVector ∨ n.kind = kindList)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize ≠ 0)
    (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (c : DecChild) (hc : Agree D m e pos0 F c)
    (count a stride b : Nat) (st : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e) :
    decFixedEntries c n.element count a stride b (nodeRec D n.element).sszSize st =
      decFixedEntries (decWalk D m e F) n.element count a stride b (nodeRec D n.element).sszSize st := by
  obtain ⟨hlt, hel⟩ := elem_order hN hn hk
  unfold decFixedEntries
  refine (foldlM_congr (fun st => pos0 ≤ st.pos ∧ st.pos ≤ e) _ _ _ st hI ?_).1
  intro st k _ hI'
  have hcall : CallOk D e pos0 F n.element ⟨a + k * stride, b, formPlace⟩ (nodeRec D n.element).sszSize st :=
    ⟨⟨entry_elem_fixed D hN e i n hn hk hwf hes _ _ st hI'.2, hI'.1, hb.1, hb.2, Or.inr rfl⟩, by
      show 2 * (D.nodesCount - n.element) + (if formPlace = formPlace then 1 else 0) ≤ F
      rw [if_pos rfl]; omega⟩
  exact ⟨hc _ _ _ _ hcall, fun st' hw => acc_pos hN hE _ _ _ _ _ _ hcall hw⟩

/-- Label 67: nested entries, each scope a difference of u32 offsets (or of the scope). -/
theorem nestedEntries_congr (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindVector ∨ n.kind = kindList)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize = 0)
    (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (c : DecChild) (hc : Agree D m e pos0 F c)
    (t scope count : Nat) (hsc : scope < 2 ^ 64) (st : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e) :
    decNestedEntries m c n.element t scope count st = decNestedEntries m (decWalk D m e F) n.element t scope count st := by
  obtain ⟨hlt, hel⟩ := elem_order hN hn hk
  unfold decNestedEntries
  refine (foldlM_congr (fun st => pos0 ≤ st.pos ∧ st.pos ≤ e) _ _ _ st hI ?_).1
  intro st k _ hI'
  have hsc' : (if k + 1 < count then u32At m (t + 4 * (k + 1)) else scope) - u32At m (t + 4 * k) < 2 ^ 64 := by
    have := u32_lt m (t + 4 * (k + 1)); split <;> omega
  have hcall : CallOk D e pos0 F n.element ⟨st.next, st.next, formNested⟩
      ((if k + 1 < count then u32At m (t + 4 * (k + 1)) else scope) - u32At m (t + 4 * k)) st :=
    ⟨⟨entry_elem_nested D hN e i n hn hk hwf hes st hI'.2, hI'.1, hb.1, hb.2, Or.inl hsc'⟩, by
      show 2 * (D.nodesCount - n.element) + (if formNested = formPlace then 1 else 0) ≤ F
      rw [if_neg (by decide)]; omega⟩
  exact ⟨hc _ _ _ _ hcall, fun st' hw => acc_pos hN hE _ _ _ _ _ _ hcall hw⟩

/-- Labels 60 to 67: the table checks give `cursor.pos + 4 × count ≤ ctx.end`. -/
theorem varEntries_congr (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindVector ∨ n.kind = kindList)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize = 0)
    (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (c : DecChild) (hc : Agree D m e pos0 F c)
    (r b scope : Nat) (hsc : scope < 2 ^ 64) (st : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e) :
    decVarEntries m c n r b scope e st = decVarEntries m (decWalk D m e F) n r b scope e st := by
  unfold decVarEntries
  dsimp only
  split
  · rfl
  · rename_i count heq
    split
    · rfl
    · have hb4 : st.pos + 4 * count ≤ e := by
        revert heq
        repeat' split
        all_goals intro h
        all_goals (try simp only [reduceCtorEq] at h)
        all_goals (simp only [Except.ok.injEq] at h; subst h; omega)
      exact nestedEntries_congr hN hE hb i n hn hk hwf hes F hF c hc _ scope count hsc _
        ⟨by simp only [DState.store]; omega, by simp only [DState.store]; omega⟩

/-- Label 30: a part. A container in place decodes again as a nested value. -/
theorem part_congr (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (hi : i < D.nodesCount) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hs : (nodeRec D i).sszSize = 0) (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1)
    (hFc : (nodeRec D i).kind = kindContainer → 2 * (D.nodesCount - i) ≤ F)
    (c : DecChild) (hc : Agree D m e pos0 F c) (r b scope : Nat) (hsc : scope < 2 ^ 64) (st : DState)
    (hI : pos0 ≤ st.pos ∧ st.pos ≤ e) :
    decPart D m c i (nodeRec D i) r b scope e st = decPart D m (decWalk D m e F) i (nodeRec D i) r b scope e st := by
  have hn := node_of_lt hi
  unfold decPart
  by_cases k1 : (nodeRec D i).kind = kindContainer
  · simp only [if_pos k1]
    have hcall : CallOk D e pos0 F i ⟨st.next, st.next, formNested⟩ scope st :=
      ⟨⟨⟨hi, Or.inr ⟨hs, Or.inl rfl⟩, hwf, hI.2, fun h => absurd h (show ¬formNested = formPlace by decide)⟩,
        hI.1, hb.1, hb.2, Or.inl hsc⟩, by
        show 2 * (D.nodesCount - i) + (if formNested = formPlace then 1 else 0) ≤ F
        rw [if_neg (by decide)]; have := hFc k1; omega⟩
    rw [hc _ _ _ _ hcall]
  simp only [if_neg k1]
  by_cases k2 : (nodeRec D i).kind = kindByteList
  · simp only [if_pos k2]
  simp only [if_neg k2]
  by_cases k3 : (nodeRec D i).kind = kindBitList
  · simp only [if_pos k3]
  simp only [if_neg k3]
  obtain ⟨dd, hdd, hw⟩ := hwf
  have hkind := DecodeComposes.var_kinds hN D.fuel i dd hdd hw _ hn hs
  have hk : (nodeRec D i).kind = kindVector ∨ (nodeRec D i).kind = kindList := by
    rcases hkind with h | h | h | h | h
    · exact absurd h k2
    · exact absurd h k3
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h k1
  unfold decElems
  dsimp only
  by_cases hes : (nodeRec D (nodeRec D i).element).sszSize ≠ 0
  · simp only [if_pos hes]
    by_cases h0 : scope = 0
    · simp only [if_pos h0]
    simp only [if_neg h0]
    by_cases h1 : scope % (nodeRec D (nodeRec D i).element).sszSize ≠ 0
    · simp only [if_pos h1]
    simp only [if_neg h1]
    by_cases h2 : (nodeRec D i).length < scope / (nodeRec D (nodeRec D i).element).sszSize
    · simp only [if_pos h2]
    simp only [if_neg h2]
    exact fixedEntries_congr hN hE hb i _ hn hk ⟨dd, hdd, hw⟩ hes F hF c hc _ _ _ _ _
      ⟨by simp only [DState.store]; omega, by simp only [DState.store]; omega⟩
  · simp only [if_neg hes]
    have hes' : (nodeRec D (nodeRec D i).element).sszSize = 0 := by omega
    by_cases h0 : (nodeRec D i).kind ≠ kindVector ∧ scope = 0
    · simp only [if_pos h0]
    simp only [if_neg h0]
    exact varEntries_congr hN hE hb i _ hn hk ⟨dd, hdd, hw⟩ hes' F hF c hc r b scope hsc st hI

/-! ## Containers -/

/-- The variable spans name fields of the list; each end is the scope or a u32 offset. -/
theorem varSpans_mem (m : Memory) (enc scope : Nat) : ∀ (l : List TypeField) (x : TypeField × Nat × Nat),
    x ∈ varSpans m enc scope l → x.1 ∈ l ∧ (x.2.2 = scope ∨ x.2.2 < 2 ^ 32)
  | [], x, h => by simp [varSpans] at h
  | f :: rest, x, h => by
    simp only [varSpans, List.mem_cons] at h
    rcases h with h | h
    · subst h
      refine ⟨by simp, ?_⟩
      cases rest with
      | nil => exact Or.inl rfl
      | cons g _ => exact Or.inr (u32_lt m _)
    · obtain ⟨h1, h2⟩ := varSpans_mem m enc scope rest x h
      exact ⟨by simp [h1], h2⟩

theorem fixedPass_congr (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindContainer)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (fs : List TypeField) (hfs : D.fieldsOf n = some fs)
    (hff : ∀ f ∈ fs, i < f.node ∧ f.node < D.nodesCount ∧ (fieldVariable f = true ↔ (nodeRec D f.node).sszSize = 0))
    (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (c : DecChild) (hc : Agree D m e pos0 F c) (v : Nat)
    (st : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e) :
    decFixedPass D c v e fs st = decFixedPass D (decWalk D m e F) v e fs st ∧
      ∀ st1, decFixedPass D (decWalk D m e F) v e fs st = .ok st1 →
        pos0 ≤ st1.pos ∧ st1.pos ≤ e ∧ st.next ≤ st1.next := by
  unfold decFixedPass
  refine foldlM_congr (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e ∧ st.next ≤ s'.next) _ _ fs st
    ⟨hI.1, hI.2, Nat.le_refl _⟩ ?_
  intro s' f hf hI'
  obtain ⟨hlt, hlt2, hfv⟩ := hff f hf
  by_cases hv : fieldVariable f = true
  · refine ⟨by simp only [hv, if_true], fun st'' h => ?_⟩
    simp only [hv, if_true] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h; subst h; dsimp only; omega
  · have hv' : fieldVariable f = false := by simpa using hv
    simp only [hv', Bool.false_eq_true, if_false]
    have hfx : (nodeRec D f.node).sszSize ≠ 0 := fun h0 => hv (hfv.mpr h0)
    have hcall : CallOk D e pos0 F f.node ⟨v + f.memOffset, v, formPlace⟩ (nodeRec D f.node).sszSize s' :=
      ⟨⟨entry_field_fixed D e i n hn hk hwf hN fs hfs f hf hfx v s' hI'.2.1, hI'.1, hb.1, hb.2, Or.inr rfl⟩, by
        show 2 * (D.nodesCount - f.node) + (if formPlace = formPlace then 1 else 0) ≤ F
        rw [if_pos rfl]; omega⟩
    refine ⟨hc _ _ _ _ hcall, fun st'' hw => ?_⟩
    have h1 := acc_pos hN hE _ _ _ _ _ _ hcall hw
    have h2 := next_ge_of_walk D m hN hE e F f.node _ _ s' st'' hcall.1.1 rfl hcall.2 hw
    omega

theorem bodies_congr (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindContainer)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (fs : List TypeField) (hfs : D.fieldsOf n = some fs)
    (hff : ∀ f ∈ fs, i < f.node ∧ f.node < D.nodesCount ∧ (fieldVariable f = true ↔ (nodeRec D f.node).sszSize = 0))
    (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (c : DecChild) (hc : Agree D m e pos0 F c) (v : Nat)
    (spans : List (TypeField × Nat × Nat))
    (hsp : ∀ x ∈ spans, x.1 ∈ fs ∧ fieldVariable x.1 = true ∧ x.2.2 - x.2.1 < 2 ^ 64)
    (st : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e ∧ v + n.valueFixed ≤ st.next) :
    decBodies c v spans st = decBodies (decWalk D m e F) v spans st := by
  unfold decBodies
  refine (foldlM_congr (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e ∧ v + n.valueFixed ≤ s'.next) _ _ spans st hI ?_).1
  intro s' x hx hI'
  obtain ⟨f, start, stop⟩ := x
  obtain ⟨hf, hfv, hspan⟩ := hsp _ hx
  obtain ⟨hlt, hlt2, hfv'⟩ := hff f hf
  have hvar : (nodeRec D f.node).sszSize = 0 := hfv'.mp hfv
  have hcall : CallOk D e pos0 F f.node ⟨v + f.memOffset, v, formPlace⟩ (stop - start) s' :=
    ⟨⟨entry_field_var D hN hE e i n hn hk hwf fs hfs f hf hvar v s' hI'.2.1 hI'.2.2, hI'.1, hb.1, hb.2,
      Or.inl hspan⟩, by
      show 2 * (D.nodesCount - f.node) + (if formPlace = formPlace then 1 else 0) ≤ F
      rw [if_pos rfl]; omega⟩
  refine ⟨hc _ _ _ _ hcall, fun st'' hw => ?_⟩
  have h1 := acc_pos hN hE _ _ _ _ _ _ hcall hw
  have h2 := next_ge_of_walk D m hN hE e F f.node _ _ s' st'' hcall.1.1 rfl hcall.2 hw
  exact ⟨h1.1, h1.2, by omega⟩

/-- Label 40: a container at `v`. -/
theorem fields_congr (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (hi : i < D.nodesCount) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hk : (nodeRec D i).kind = kindContainer) (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1)
    (c : DecChild) (hc : Agree D m e pos0 F c) (v scope : Nat)
    (hsc : scope < 2 ^ 64 ∨ scope = (nodeRec D i).sszSize) (st : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e)
    (hvf : (nodeRec D i).sszSize = 0 → v + (nodeRec D i).valueFixed ≤ st.next) :
    decFields D m c (nodeRec D i) v scope e st = decFields D m (decWalk D m e F) (nodeRec D i) v scope e st := by
  have hn := node_of_lt hi
  obtain ⟨fs, hfs, _, hrec, _, hvar⟩ := EncodeComposes.container_facts D hN i _ hn hk
  have hfr := EncodeComposes.fieldRecs_eq D _ fs hfs
  have hff : ∀ f ∈ fs, i < f.node ∧ f.node < D.nodesCount ∧
      (fieldVariable f = true ↔ (nodeRec D f.node).sszSize = 0) := by
    intro f hf
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨cn, hcn, hlt, hfv, _⟩ := hrec k hk'
    rw [EncodeComposes.nodeRec_of hcn, hfv]
    exact ⟨hlt, MerkleReaders.node_lt hcn, by simp⟩
  obtain ⟨hpass, hpost⟩ := fixedPass_congr hN hE hb i _ hn hk hwf fs hfs hff F hF c hc v st hI
  unfold decFields
  dsimp only
  rw [hfr, hpass]
  cases hst1 : decFixedPass D (decWalk D m e F) v e fs st with
  | error c' => rfl
  | ok st1 =>
    have hI1 := hpost st1 hst1
    dsimp only
    cases hfl : fs.filter fieldVariable with
    | nil => rfl
    | cons f0 rest =>
      dsimp only
      have hf0 : f0 ∈ fs.filter fieldVariable := by rw [hfl]; simp
      have hf0' := List.mem_filter.mp hf0
      have hn0 : (nodeRec D i).sszSize = 0 := by
        obtain ⟨k, hk', hkk⟩ := List.mem_iff_getElem.mp hf0'.1
        apply hvar
        refine ⟨k, hk', ?_⟩
        rw [hkk]
        exact (hff f0 hf0'.1).2.2.mp hf0'.2
      have hsc' : scope < 2 ^ 64 := by rcases hsc with h | h <;> omega
      split
      · rfl
      · cases hcs : checkSpans (varSpans m st.pos scope (f0 :: rest)) with
        | error c' => rfl
        | ok u =>
          dsimp only
          refine bodies_congr hN hE hb i _ hn hk hwf fs hfs hff F hF c hc v _ ?_ st1
            ⟨hI1.1, hI1.2.1, by have := hvf hn0; omega⟩
          intro x hx
          obtain ⟨h1, h2⟩ := varSpans_mem m st.pos scope _ x hx
          have h1' : x.1 ∈ fs.filter fieldVariable := by rw [hfl]; exact h1
          have h1'' := List.mem_filter.mp h1'
          refine ⟨h1''.1, h1''.2, ?_⟩
          rcases h2 with h2 | h2 <;> omega

/-! ## One step and the whole walk -/

theorem step_congr (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (F i : Nat) (s : SlotRef) (scope : Nat)
    (st : DState) (h : CallOk D e pos0 (F + 1) i s scope st) (c : DecChild) (hc : Agree D m e pos0 F c) :
    decStep D m c e i s scope st = decStep D m (decWalk D m e F) e i s scope st := by
  obtain ⟨⟨hW, hp0, hb1, hb2, hsc⟩, hF⟩ := h
  obtain ⟨hi, hform, hwf, hpe, hpart⟩ := hW
  have hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56 := ⟨hb1, hb2⟩
  have hn := node_of_lt hi
  unfold needW at hF
  unfold decStep
  dsimp only
  by_cases hpl : s.form = formPlace
  · rw [if_pos hpl] at hF
    simp only [hpl, ne_eq, not_true_eq_false, if_false]
    by_cases hs : (nodeRec D i).sszSize = 0
    · simp only [if_pos hs]
      rw [part_congr hN hE hb i hi hwf hs F (by omega) (fun _ => by omega) c hc s.p s.b scope
        (by rcases hsc with h | h <;> omega) st ⟨hp0, hpe⟩]
    simp only [if_neg hs]
    by_cases hk : (nodeRec D i).kind = kindContainer
    · simp only [if_pos hk]
      rw [fields_congr hN hE hb i hi hwf hk F (by omega) c hc s.p scope hsc st ⟨hp0, hpe⟩ (fun h => absurd h hs)]
    simp only [if_neg hk]
    by_cases hv : (nodeRec D i).kind = kindVector
    · simp only [if_pos hv]
      by_cases h1 : scope ≠ (nodeRec D i).sszSize
      · simp only [if_pos h1]
      simp only [if_neg h1]
      obtain ⟨en, hen, _, hsz⟩ := EncodeComposes.vector_facts D hN i _ hn hv
      have hes : (nodeRec D (nodeRec D i).element).sszSize ≠ 0 := by
        rw [EncodeComposes.nodeRec_of hen]; intro h0; rw [hsz, if_neg (by simpa using h0)] at hs; exact hs rfl
      rw [fixedEntries_congr hN hE hb i _ hn (Or.inl hv) hwf hes F (by omega) c hc _ _ _ _ st ⟨hp0, hpe⟩]
    simp only [if_neg hv]
  · simp only [hpl, ne_eq, not_false_eq_true, if_true]
    have hs : (nodeRec D i).sszSize = 0 := by
      rcases hform with h | ⟨h, _⟩
      · exact absurd h hpl
      · exact h
    rw [if_neg hpl] at hF
    have hsc' : scope < 2 ^ 64 := by rcases hsc with h | h <;> omega
    by_cases hk : (nodeRec D i).kind = kindContainer
    · simp only [if_pos hk]
      rw [fields_congr hN hE hb i hi hwf hk F (by omega) c hc s.p scope hsc
        ({ st with next := s.p + (nodeRec D i).valueFixed }) ⟨hp0, hpe⟩ (fun _ => Nat.le_refl _)]
    · simp only [if_neg hk]
      rw [part_congr hN hE hb i hi hwf hs F (by omega) (fun h => absurd h hk) c hc (s.p + 8) s.p scope hsc'
        ({ st with next := s.p + (nodeRec D i).valueFixed }) ⟨hp0, hpe⟩]

/-- The walk in which every call outside `CallOk` is answered by the oracle `o`. -/
noncomputable def oWalk (D : Descriptor) (m : Memory) (e pos0 : Nat) (o : DecChild) : Nat → DecChild
  | 0, _, _, _, _ => .error noCode
  | F + 1, i, s, scope, st =>
    open Classical in
    decStep D m (fun j s' sc st' => if CallOk D e pos0 F j s' sc st' then oWalk D m e pos0 o F j s' sc st'
      else o j s' sc st') e i s scope st

/-- No call outside `CallOk`, at any depth: for every oracle `o`, the walk that sends the
calls outside `CallOk` to `o` is the walk. -/
theorem oWalk_eq (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (o : DecChild) :
    ∀ F i s scope st, CallOk D e pos0 F i s scope st → oWalk D m e pos0 o F i s scope st = decWalk D m e F i s scope st
  | 0, _, _, _, _, _ => rfl
  | F + 1, i, s, scope, st, h => by
    show decStep D m _ e i s scope st = decStep D m (decWalk D m e F) e i s scope st
    apply step_congr hN hE F i s scope st h
    intro j s' sc st' hj
    simp only [if_pos hj]
    exact oWalk_eq hN hE o F j s' sc st' hj

end Ssz.Proofs.Reference.DecodeEntry2
