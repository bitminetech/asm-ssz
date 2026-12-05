import SszProofs.Reference.CallSiteDecodeRel

/-!
Call-site lemmas, decode: the 8-byte alignment of the value addresses (finding A1,
`DecodeValue.WriteAligned`), at the walk level.

- `Aligned D i s st`: `slot.p` is a multiple of 8 for a value not in place; for a
  variable-size value in place `slot.p` and `cursor.next` are.
- `end_aligned`: an accepted variable-size call from an `Aligned` state ends with
  `cursor.next` a multiple of 8 (the part or the nested image has a size that is a
  multiple of 8).
- `call_aligned`: every child call of an `Aligned` call is `Aligned`. A fixed-size child
  has nothing to meet; a variable-size field's `PartRef` sits at a multiple of 8 of an
  aligned container (`mem_align` 8); a nested child starts at the current `cursor.next`,
  which stays a multiple of 8 along the walk.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.DecodeAlign

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.CallSite.DecodeRel

variable {D : Descriptor} {m : Memory} {e pos0 : Nat}

/-- The alignment a call needs (both modes; `WriteAligned` asks it in write mode). -/
def Aligned (D : Descriptor) (i : Nat) (s : SlotRef) (st : DState) : Prop :=
  (s.form ≠ formPlace → s.p % 8 = 0) ∧
    (s.form = formPlace → (nodeRec D i).sszSize = 0 → s.p % 8 = 0 ∧ st.next % 8 = 0)

/-- An accepted variable-size call from an `Aligned` state ends at a multiple of 8. -/
theorem end_aligned (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) {F i : Nat} {s : SlotRef} {scope : Nat}
    {st st' : DState} (h : CallOk D e pos0 F i s scope st) (hA : Aligned D i s st)
    (hs : (nodeRec D i).sszSize = 0) (hw : decWalk D m e F i s scope st = .ok st') : st'.next % 8 = 0 := by
  obtain ⟨⟨⟨hi, hform, ⟨dd, hdd, hwd⟩, hpe, _⟩, hp0, _, _, _⟩, hF⟩ := h
  have hres := walkOk_all (m := m) (show pos0 ≤ e by omega) hN hE F i s scope (st.pos - pos0) D.fuel st dd hi hF
    hform hdd hwd (by omega) (by omega)
  rw [hw] at hres
  cases hv : V010.deser dd (dat m pos0 e) (st.pos - pos0) scope with
  | error c => rw [hv] at hres; cases hres
  | ok vp =>
    obtain ⟨val, rel'⟩ := vp
    rw [hv] at hres
    obtain ⟨_, h1, _, _, haft⟩ := hres
    cases h1
    unfold After at haft
    by_cases hpl : s.form = formPlace
    · rw [if_pos hpl, if_neg (by rw [hs]; decide)] at haft
      obtain ⟨pc, _, hnx, _⟩ := haft
      have := (hA.2 hpl hs).2
      rw [hnx]; unfold roundUp8; omega
    · rw [if_neg hpl] at haft
      obtain ⟨img, _, hnx, h8⟩ := haft
      have := hA.1 hpl
      rw [hnx]; omega

/-- A prefix of a fold keeps a property its steps keep. -/
theorem fold_take {α : Type} (g : DState → α → Except Nat DState) (l : List α) (st0 : DState) (P : DState → Prop)
    (h0 : P st0)
    (hstep : ∀ k (hk : k < l.length) s s', (l.take k).foldlM g st0 = .ok s → P s → g s l[k] = .ok s' → P s') :
    ∀ k, k ≤ l.length → ∀ s, (l.take k).foldlM g st0 = .ok s → P s
  | 0, _, s, h => by
    simp only [List.take_zero, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact h0
  | k + 1, hk, s, h => by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.foldlM_append] at h
    cases hp : (l.take k).foldlM g st0 with
    | error c => rw [hp] at h; cases h
    | ok s1 =>
      rw [hp] at h
      have h1 : g s1 l[k] = .ok s := by
        simp only [List.foldlM_cons, List.foldlM_nil] at h
        change (g s1 l[k] >>= fun s => pure s) = .ok s at h
        cases hg : g s1 l[k] with
        | error c => rw [hg] at h; cases h
        | ok s2 => rw [hg] at h; exact h
      exact hstep k (by omega) s1 s hp (fold_take g l st0 P h0 hstep k (by omega) s1 hp) h1

/-- The same over `List.range`. -/
theorem fold_range (g : DState → Nat → Except Nat DState) (st0 : DState) (P : DState → Prop) (h0 : P st0)
    (n : Nat) (hstep : ∀ k, k < n → ∀ s s', (List.range k).foldlM g st0 = .ok s → P s → g s k = .ok s' → P s') :
    ∀ k, k ≤ n → ∀ s, (List.range k).foldlM g st0 = .ok s → P s
  | 0, _, s, h => by
    simp only [List.range_zero, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact h0
  | k + 1, hk, s, h => by
    rw [List.range_succ, List.foldlM_append] at h
    cases hp : (List.range k).foldlM g st0 with
    | error c => rw [hp] at h; cases h
    | ok s1 =>
      rw [hp] at h
      have h1 : g s1 k = .ok s := by
        simp only [List.foldlM_cons, List.foldlM_nil] at h
        change (g s1 k >>= fun s => pure s) = .ok s at h
        cases hg : g s1 k with
        | error c => rw [hg] at h; cases h
        | ok s2 => rw [hg] at h; exact h
      exact hstep k (by omega) s1 s hp (fold_range g st0 P h0 n hstep k (by omega) s1 hp) h1

/-- The fields of a container: a field is variable exactly when its type has `ssz_size` 0;
then its `PartRef` sits at a multiple of 8 and the container is variable-size. -/
theorem field_facts (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (i : Nat) (hi : i < D.nodesCount)
    (hk : (nodeRec D i).kind = kindContainer) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (f : TypeField) (hf : f ∈ fieldRecs D (nodeRec D i)) :
    (fieldVariable f = true ↔ (nodeRec D f.node).sszSize = 0) ∧
      ((nodeRec D f.node).sszSize = 0 → f.memOffset % 8 = 0 ∧ (nodeRec D i).sszSize = 0) := by
  have hn := node_of_lt hi
  obtain ⟨fs, hfs, _, hrec, _, hvar⟩ := EncodeComposes.container_facts D hN i _ hn hk
  rw [EncodeComposes.fieldRecs_eq D _ fs hfs] at hf
  obtain ⟨k, hk', hkk⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨cn, hcn, _, hfv, _⟩ := hrec k hk'
  have hcr := EncodeComposes.nodeRec_of hcn
  rw [hkk] at hcn hfv hcr
  rw [hcr]
  refine ⟨by rw [hfv]; simp, fun h0 => ⟨?_, hvar ⟨k, hk', by rw [hkk, hcr]; exact h0⟩⟩⟩
  have hcf := ChildBuild.container_field D hN i _ hn hk fs hfs k hk' cn (by rw [hkk]; exact hcn)
  rw [hkk] at hcf
  obtain ⟨dd, hdd, hw⟩ := hwf
  obtain ⟨fd, hfd1, hfd2⟩ := field_wf D i _ hn hk dd hdd hw fs hfs f hf
  have hal := (ChildBuild.var_node D hN hE _ _ hcn h0 (var_kinds hN _ _ _ hfd1 hfd2 _ hcn h0)).2
  have := hcf.2.2
  rw [hal] at this
  exact this

/-- Pass 1 over the fields keeps `cursor.next` (a fixed field is fixed-size). -/
theorem pass_next (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) {F i : Nat} {s : SlotRef} {scope : Nat}
    {st : DState} (hp : CallOk D e pos0 (F + 1) i s scope st) {v : Nat} {st0 : DState} (hF : FieldsAt D i s st v st0) :
    ∀ k, k ≤ (fieldRecs D (nodeRec D i)).length → ∀ st',
      decFixedPass D (decWalk D m e F) v e ((fieldRecs D (nodeRec D i)).take k) st0 = .ok st' → st'.next = st0.next := by
  have hi := hp.1.1.1
  have hwf := hp.1.1.2.2.1
  have hk := hF.1
  refine fold_take _ _ st0 (fun s' => s'.next = st0.next) rfl ?_
  intro k hk' s s' hpre hP hg
  by_cases hv : fieldVariable (fieldRecs D (nodeRec D i))[k] = true
  · simp only [hv, if_true] at hg
    split at hg
    · cases hg
    · simp only [Except.ok.injEq] at hg; subst hg; exact hP
  · have hv' : fieldVariable (fieldRecs D (nodeRec D i))[k] = false := by simpa using hv
    simp only [hv', Bool.false_eq_true, if_false] at hg
    have hcall := DecCall.fixedField (m := m) (scope := scope) v st0 hF k hk' hv' s hpre
    have hco := call_ok hN hE hp hcall
    have hfx : (nodeRec D (fieldRecs D (nodeRec D i))[k].node).sszSize ≠ 0 := by
      intro h0
      exact hv ((field_facts hN hE i hi hk hwf _ (List.getElem_mem hk')).1.mpr h0)
    rw [(fixed_acc hN hE _ _ _ _ _ _ hco hfx hg).1, hP]

/-- **Every child call of an `Aligned` call is `Aligned`.** -/
theorem call_aligned (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) {F i : Nat} {s : SlotRef} {scope : Nat}
    {st : DState} (hp : CallOk D e pos0 (F + 1) i s scope st) (hA : Aligned D i s st)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (h : DecCall D m e F i s scope st j t sc st') :
    Aligned D j t st' := by
  have hi := hp.1.1.1
  have hwf := hp.1.1.2.2.1
  have hn := node_of_lt (D := D) hi
  have hplace : ∀ (j : Nat) (t : SlotRef) (st' : DState), t.form = formPlace → (nodeRec D j).sszSize ≠ 0 →
      Aligned D j t st' := fun j t st' h1 h2 => ⟨fun h => absurd h1 h, fun _ h => absurd h h2⟩
  cases h with
  | vec hpl hs hk hv hsc k hkl _ hpre =>
    obtain ⟨en, hen, _, hsz⟩ := EncodeComposes.vector_facts D hN i _ hn hv
    apply hplace _ _ _ rfl
    rw [EncodeComposes.nodeRec_of hen]; intro h0; rw [hsz, if_neg (by simpa using h0)] at hs; exact hs rfl
  | contPart hpl hs hk =>
    have := (hA.2 hpl hs).2
    exact ⟨fun _ => this, fun h => absurd h (show ¬formNested = formPlace by decide)⟩
  | fixedField v st0 hF k hkl hfv _ hpre =>
    apply hplace _ _ _ rfl
    intro h0
    have := (field_facts hN hE i hi hF.1 hwf _ (List.getElem_mem hkl)).1.mpr h0
    rw [hfv] at this; cases this
  | varField v st0 st1 hF hpass f0 rest hfl hfirst hchk k hkl st2 hpre =>
    have hk := hF.1
    -- the field of span `k` is a variable field of the container
    have hmemk : (varSpans m st0.pos scope (f0 :: rest))[k] ∈ varSpans m st0.pos scope (f0 :: rest) :=
      List.getElem_mem hkl
    have hx0 := (varSpans_mem m st0.pos scope _ _ hmemk).1
    have hx : (varSpans m st0.pos scope (f0 :: rest))[k].1 ∈ (fieldRecs D (nodeRec D i)).filter fieldVariable := by
      rw [hfl]; exact hx0
    have hx' := List.mem_filter.mp hx
    obtain ⟨hff1, hff2⟩ := field_facts hN hE i hi hk hwf _ hx'.1
    have hs0 := hff1.mp hx'.2
    obtain ⟨hmo, hcs⟩ := hff2 hs0
    -- the container is not in place, so `v = slot.p` is a multiple of 8 and pass 1 starts at
    -- `slot.p + value_fixed`
    obtain ⟨_, hv, hcase⟩ := hF
    have hpl : s.form ≠ formPlace := by
      rcases hcase with ⟨h1, _⟩ | ⟨_, h2, _⟩
      · exact h1
      · exact absurd hcs h2
    have hst0 : st0 = { st with next := s.p + (nodeRec D i).valueFixed } := by
      rcases hcase with ⟨_, h2⟩ | ⟨h1, _, _⟩
      · exact h2
      · exact absurd h1 hpl
    have hp8 := hA.1 hpl
    have hvf := (DecodeComposes.varContainer_vf hN i _ hn hk hcs).1
    have hn0 : st0.next % 8 = 0 := by rw [hst0]; dsimp only; omega
    have hn1 : st1.next % 8 = 0 := by
      have := pass_next (m := m) hN hE hp ⟨hk, hv, hcase⟩ _ (Nat.le_refl _) st1
        (by rw [List.take_length]; exact hpass)
      rw [this]; exact hn0
    -- the bodies before span `k` keep `cursor.next` a multiple of 8
    have hbod : ∀ k', k' ≤ (varSpans m st0.pos scope (f0 :: rest)).length → ∀ s',
        decBodies (decWalk D m e F) v ((varSpans m st0.pos scope (f0 :: rest)).take k') st1 = .ok s' →
        s'.next % 8 = 0 := by
      refine fold_take _ _ st1 (fun s' => s'.next % 8 = 0) hn1 ?_
      intro k' hk' s s' hpre' hP hg
      have hcall := DecCall.varField (m := m) v st0 st1 ⟨hk, hv, hcase⟩ hpass f0 rest hfl hfirst hchk k' hk' s hpre'
      have hco := call_ok hN hE hp hcall
      have hmem' := List.getElem_mem hk'
      have hy0 := (varSpans_mem m st0.pos scope _ _ hmem').1
      have hy : (varSpans m st0.pos scope (f0 :: rest))[k'].1 ∈ (fieldRecs D (nodeRec D i)).filter fieldVariable := by
        rw [hfl]; exact hy0
      have hy' := List.mem_filter.mp hy
      obtain ⟨hg1, hg2⟩ := field_facts hN hE i hi hk hwf _ hy'.1
      have hs1 := hg1.mp hy'.2
      have hmo1 := (hg2 hs1).1
      exact end_aligned hN hE hco ⟨fun h => absurd rfl h, fun _ _ => ⟨by dsimp only; omega, hP⟩⟩ hs1 hg
    have := hbod k (by omega) _ hpre
    exact ⟨fun h => absurd rfl h, fun _ _ => ⟨by dsimp only; rw [hv]; omega, this⟩⟩
  | elemFixed r b st0 hP hk1 hk2 hk3 hes hsc0 hdiv hlen k hkl _ hpre =>
    exact hplace _ _ _ rfl hes
  | elemNested r b st0 hP hk1 hk2 hk3 hes hne count htab hchk k hkl st2 hpre =>
    -- the part starts at a multiple of 8
    have hn0 : st0.next % 8 = 0 := by
      rcases hP with ⟨hpl, hk, _, _, hst0⟩ | ⟨hpl, hs, _, _, hst0⟩
      · have hs : (nodeRec D i).sszSize = 0 := by
          rcases hp.1.1.2.1 with h | ⟨h, _⟩
          · exact absurd h hpl
          · exact h
        obtain ⟨dd, hdd, hwd⟩ := hwf
        have hvf : (nodeRec D i).valueFixed = 24 := by
          apply var_vf24 hN i _ hn hs
          rcases var_kinds hN D.fuel i dd hdd hwd _ hn hs with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact absurd h hk
        have := hA.1 hpl
        rw [hst0]; dsimp only; omega
      · rw [hst0]; exact (hA.2 hpl hs).2
    have hstart : (nestedStart r b st0 count).next % 8 = 0 := by
      unfold nestedStart; simp only [DState.store]; exact hn0
    have hall : ∀ k', k' ≤ count → ∀ s',
        (List.range k').foldlM (nestedStep m (decWalk D m e F) (nodeRec D i).element st0.pos scope count)
          (nestedStart r b st0 count) = .ok s' → s'.next % 8 = 0 := by
      refine fold_range _ _ (fun s' => s'.next % 8 = 0) hstart count ?_
      intro k' hk' s s' hpre' hP' hg
      have hcall := DecCall.elemNested (m := m) (scope := scope) r b st0 hP hk1 hk2 hk3 hes hne count htab hchk
        k' hk' s hpre'
      have hco := call_ok hN hE hp hcall
      exact end_aligned hN hE hco ⟨fun _ => hP', fun h => absurd h (show ¬formNested = formPlace by decide)⟩ hes hg
    have := hall k (by omega) _ hpre
    exact ⟨fun _ => this, fun h => absurd h (show ¬formNested = formPlace by decide)⟩

/-- **Every child call has its offset base at or below its `PartRef`** (entry conjunct 24,
finding `PartBase`): the only variable-size child in place is a variable field, whose slot
is `(v + mem_offset, v)`; every other child in place is fixed-size, and a nested child is
not in place. No condition on the caller. -/
theorem call_placeBase (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) {F i : Nat} {s : SlotRef}
    {scope : Nat} {st : DState} (hp : CallOk D e pos0 (F + 1) i s scope st)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (h : DecCall D m e F i s scope st j t sc st') :
    t.form = formPlace → (nodeRec D j).sszSize = 0 → t.b ≤ t.p := by
  have hi := hp.1.1.1
  have hn := node_of_lt (D := D) hi
  cases h with
  | vec hpl hs hk hv hsc k hkl _ hpre =>
    intro _ h0
    obtain ⟨en, hen, _, hsz⟩ := EncodeComposes.vector_facts D hN i _ hn hv
    rw [EncodeComposes.nodeRec_of hen] at h0
    rw [hsz, if_neg (by simpa using h0)] at hs
    exact absurd rfl hs
  | contPart hpl hs hk => intro h; exact absurd h (show ¬formNested = formPlace by decide)
  | fixedField v st0 hF k hkl hfv _ hpre => intro _ _; dsimp only; omega
  | varField v st0 st1 hF hpass f0 rest hfl hfirst hchk k hkl st2 hpre => intro _ _; dsimp only; omega
  | elemFixed r b st0 hP hk1 hk2 hk3 hes hsc0 hdiv hlen k hkl _ hpre => intro _ h0; exact absurd h0 hes
  | elemNested r b st0 hP hk1 hk2 hk3 hes hne count htab hchk k hkl st2 hpre =>
    intro h; exact absurd h (show ¬formNested = formPlace by decide)

end Ssz.Proofs.Reference.CallSite.DecodeAlign
