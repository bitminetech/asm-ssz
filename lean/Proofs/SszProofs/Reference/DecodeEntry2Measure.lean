import SszProofs.Reference.DecodeEntry2Write

/-!
Measure mode (`ctx.write` 0) on every path, refusing ones included.

`MB` is the measure-mode entry condition of `ssz_decode_value`: for a variable-size type
its value start (`cursor.next` in place, `slot.p` nested or top) plus
`24 + 32 × (ctx.end − cursor.pos)` below 2^62. A fixed-size type has no condition: in
measure mode the assembly forms no address from `slot.p` or `cursor.next`.

- `mstep`, `mWalk_eq`: a call meeting `CallOk` and `MB` makes no call, at any depth,
  outside them (child calls keep the condition).
- `measure_top`: the `DE_TOP` measure call (value start 0) meets it.
- `measure_sums`: for a variable-size type every `next + ROUND8(n)` the call computes for
  a length `n` within the encoding stays below 2^64; `measure_vf24` and `pass1_vf`: so
  does `slot.p + value_fixed` of a nested or top value, for a container once its pass 1
  has accepted. An accepted call ends with `cursor.next` below 2^62 (`measure_next_lt`).
- `nested_vf_le`: in an accepted nested or top container, `slot.p + value_fixed` is at
  most `cursor.next` after it (for write mode, where every call is accepted).
-/
namespace Ssz.Proofs.Reference.DecodeEntry2

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeBounds2

variable {D : Descriptor} {m : Memory} {e pos0 : Nat}

/-- The measure-mode entry condition of a call. -/
@[irreducible] def MB (D : Descriptor) (e i : Nat) (s : SlotRef) (st : DState) : Prop :=
  if (nodeRec D i).sszSize ≠ 0 then True
  else (if s.form = formPlace then st.next else s.p) + 24 + 32 * (e - st.pos) < 2 ^ 62

def MOk (D : Descriptor) (e pos0 F i : Nat) (s : SlotRef) (sc : Nat) (st : DState) : Prop :=
  CallOk D e pos0 F i s sc st ∧ MB D e i s st

def MAgree (D : Descriptor) (m : Memory) (e pos0 F : Nat) (c : DecChild) : Prop :=
  ∀ j s sc st, MOk D e pos0 F j s sc st → c j s sc st = decWalk D m e F j s sc st

/-! ## Builder: a fixed-size type's `value_fixed` is its `mem_size` -/

theorem info_vf_fixed (D : Descriptor) (g i : Nat) (x : Builder.Info) (h : Builder.info D (g + 1) i = some x)
    (hs : x.ssz ≠ 0) : x.valueFixed = x.mem := by
  have hfin : ∀ ssz mem align chunks cw cl fs,
      (Builder.finish ssz mem align chunks none cw cl fs).ssz ≠ 0 →
        (Builder.finish ssz mem align chunks none cw cl fs).valueFixed =
          (Builder.finish ssz mem align chunks none cw cl fs).mem := by
    intro ssz mem align chunks cw cl fs h0
    simp only [Builder.finish] at h0 ⊢
    simp [h0]
  cases hn : D.node? i with
  | none => rw [Builder.info, hn] at h; cases h
  | some n =>
  rw [MerkleNodes.info_succ D _ i n hn] at h
  by_cases k1 : n.kind = kindBoolean
  · rw [if_pos k1] at h; cases h; exact hfin _ _ _ _ _ _ _ hs
  rw [if_neg k1] at h
  by_cases k2 : n.kind = kindUint
  · rw [if_pos k2] at h
    split at h
    · cases h; exact hfin _ _ _ _ _ _ _ hs
    · cases h
  rw [if_neg k2] at h
  by_cases k3 : n.kind = kindByteVector
  · rw [if_pos k3] at h; cases h; exact hfin _ _ _ _ _ _ _ hs
  rw [if_neg k3] at h
  by_cases k4 : n.kind = kindByteList
  · rw [if_pos k4] at h; cases h; exact hfin _ _ _ _ _ _ _ hs
  rw [if_neg k4] at h
  by_cases k5 : n.kind = kindBitVector
  · rw [if_pos k5] at h; cases h; exact hfin _ _ _ _ _ _ _ hs
  rw [if_neg k5] at h
  by_cases k6 : n.kind = kindBitList
  · rw [if_pos k6] at h; cases h; exact hfin _ _ _ _ _ _ _ hs
  rw [if_neg k6] at h
  by_cases k7 : n.kind = kindVector ∨ n.kind = kindList
  · rw [if_pos k7] at h
    cases hen : D.node? n.element with
    | none => simp [hen, bind] at h
    | some en =>
    cases he : Builder.info D g n.element with
    | none => simp [hen, he, bind] at h
    | some e =>
    simp only [hen, he, bind, Option.bind_some, pure] at h
    split at h <;> (cases h; exact hfin _ _ _ _ _ _ _ hs)
  rw [if_neg k7] at h
  by_cases k9 : n.kind = kindContainer
  · rw [if_pos k9] at h
    cases hfs : D.fieldsOf n with
    | none => simp [hfs, bind] at h
    | some fs =>
    simp only [hfs, bind, Option.bind_some] at h
    split at h; · cases h
    cases hinf : fs.mapM (fun f => Builder.info D g f.node) with
    | none => simp [hinf] at h
    | some infos =>
    simp only [hinf, Option.bind_some, pure] at h
    generalize Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at h
    obtain ⟨recs', at_, sz, lg⟩ := cf
    simp only at h
    split at h
    · cases h; simp [Builder.finish] at hs
    · cases h; exact hfin _ _ _ _ _ _ _ hs
  · rw [if_neg k9] at h; cases h

theorem node_vf_fixed (hN : MerkleSeq.AllValid D) (j : Nat) (c : TypeNode) (hc : D.node? j = some c)
    (hs : c.sszSize ≠ 0) : c.valueFixed = c.memSize := by
  obtain ⟨x, hx, h1, h2, h3⟩ := MerkleWalkBounds.node_info D hN j c hc
  rw [h2, h3]; exact info_vf_fixed D _ _ x hx (by rw [← h1]; exact hs)

/-! ## Loops -/

theorem foldlM_range'_congr (I : Nat → DState → Prop) (f g : DState → Nat → Except Nat DState) :
    ∀ (n s0 : Nat) (st : DState), I s0 st →
      (∀ k s, s0 ≤ k → k < s0 + n → I k s → f s k = g s k ∧ ∀ s1, g s k = .ok s1 → I (k + 1) s1) →
      (List.range' s0 n).foldlM f st = (List.range' s0 n).foldlM g st
  | 0, _, _, _, _ => rfl
  | n + 1, s0, st, hI, hs => by
    rw [List.range'_succ]
    simp only [List.foldlM_cons]
    obtain ⟨h1, h2⟩ := hs s0 st (Nat.le_refl _) (by omega) hI
    rw [h1]
    cases hg : g st s0 with
    | error c => rfl
    | ok s1 =>
      exact foldlM_range'_congr I f g n (s0 + 1) s1 (h2 s1 hg)
        (fun k s hk1 hk2 hk => hs k s (by omega) (by omega) hk)

theorem fixedEntries_m (hN : MerkleSeq.AllValid D) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (hE : D.NoEmptyVector) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindVector ∨ n.kind = kindList)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize ≠ 0)
    (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (c : DecChild) (hc : MAgree D m e pos0 F c)
    (count a b : Nat) (st : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e) :
    decFixedEntries c n.element count a (nodeRec D n.element).memSize b (nodeRec D n.element).sszSize st =
      decFixedEntries (decWalk D m e F) n.element count a (nodeRec D n.element).memSize b
        (nodeRec D n.element).sszSize st := by
  obtain ⟨hlt, hel⟩ := elem_order hN hn hk
  unfold decFixedEntries
  refine (foldlM_congr (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e) _ _ _ st hI ?_).1
  intro s' k hk' hI'
  have hkc : k < count := List.mem_range.mp hk'
  have hcall : CallOk D e pos0 F n.element ⟨a + k * (nodeRec D n.element).memSize, b, formPlace⟩
      (nodeRec D n.element).sszSize s' :=
    ⟨⟨entry_elem_fixed D hN e i n hn hk hwf hes _ _ s' hI'.2, hI'.1, hb.1, hb.2, Or.inr rfl⟩, by
      show 2 * (D.nodesCount - n.element) + (if formPlace = formPlace then 1 else 0) ≤ F
      rw [if_pos rfl]; omega⟩
  refine ⟨hc _ _ _ _ ⟨hcall, ?_⟩, fun s1 hw => acc_pos hN hE _ _ _ _ _ _ hcall hw⟩
  unfold MB; rw [if_pos hes]; trivial

theorem nestedEntries_m (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindVector ∨ n.kind = kindList)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize = 0)
    (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (c : DecChild) (hc : MAgree D m e pos0 F c)
    (t scope count : Nat) (hsc : scope < 2 ^ 64) (st : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e)
    (hΦ : st.next + 32 * (e - st.pos) + 128 * count < 2 ^ 62) :
    decNestedEntries m c n.element t scope count st = decNestedEntries m (decWalk D m e F) n.element t scope count st := by
  obtain ⟨hlt, hel⟩ := elem_order hN hn hk
  unfold decNestedEntries
  rw [List.range_eq_range']
  refine foldlM_range'_congr (fun k s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e ∧
    s'.next + 32 * (e - s'.pos) ≤ st.next + 32 * (e - st.pos) + 24 * k) _ _ count 0 st
    ⟨hI.1, hI.2, by omega⟩ ?_
  intro k s' _ hk2 hI'
  have hsc' : (if k + 1 < count then u32At m (t + 4 * (k + 1)) else scope) - u32At m (t + 4 * k) < 2 ^ 64 := by
    have := u32_lt m (t + 4 * (k + 1)); split <;> omega
  have hcall : CallOk D e pos0 F n.element ⟨s'.next, s'.next, formNested⟩
      ((if k + 1 < count then u32At m (t + 4 * (k + 1)) else scope) - u32At m (t + 4 * k)) s' :=
    ⟨⟨entry_elem_nested D hN e i n hn hk hwf hes s' hI'.2.1, hI'.1, hb.1, hb.2, Or.inl hsc'⟩, by
      show 2 * (D.nodesCount - n.element) + (if formNested = formPlace then 1 else 0) ≤ F
      rw [if_neg (by decide)]; omega⟩
  refine ⟨hc _ _ _ _ ⟨hcall, ?_⟩, fun s1 hw => ?_⟩
  · unfold MB
    rw [if_neg (by rw [hes]; decide), if_neg (show ¬formNested = formPlace by decide)]
    dsimp only
    have : 24 * (k + 1) ≤ 128 * count := by omega
    omega
  · have h1 := acc_pos hN hE _ _ _ _ _ _ hcall hw
    obtain ⟨g1, g2⟩ := grow_all hN hE F _ _ _ _ _ hcall hw
    rw [if_neg (show ¬formNested = formPlace by decide)] at g2
    dsimp only at g2
    refine ⟨h1.1, h1.2, ?_⟩
    split at g2 <;> omega

theorem varEntries_m (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindVector ∨ n.kind = kindList)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize = 0)
    (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (c : DecChild) (hc : MAgree D m e pos0 F c)
    (r b scope : Nat) (hsc : scope < 2 ^ 64) (st : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e)
    (hΦ : st.next + 32 * (e - st.pos) < 2 ^ 62) :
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
      exact nestedEntries_m hN hE hb i n hn hk hwf hes F hF c hc _ scope count hsc _
        ⟨by simp only [DState.store]; omega, by simp only [DState.store]; omega⟩
        (by simp only [DState.store]; omega)

theorem part_m (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (hi : i < D.nodesCount) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hs : (nodeRec D i).sszSize = 0) (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1)
    (hFc : (nodeRec D i).kind = kindContainer → 2 * (D.nodesCount - i) ≤ F)
    (c : DecChild) (hc : MAgree D m e pos0 F c) (r b scope : Nat) (hsc : scope < 2 ^ 64) (st : DState)
    (hI : pos0 ≤ st.pos ∧ st.pos ≤ e) (hΦ : st.next + 32 * (e - st.pos) < 2 ^ 62)
    (hcont : (nodeRec D i).kind = kindContainer → st.next + 24 + 32 * (e - st.pos) < 2 ^ 62) :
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
    rw [hc _ _ _ _ ⟨hcall, by
      unfold MB; rw [if_neg (by rw [hs]; decide), if_neg (show ¬formNested = formPlace by decide)]
      exact hcont k1⟩]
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
  obtain ⟨hlt, hel⟩ := elem_order hN hn hk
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
    exact fixedEntries_m hN hb hE i _ hn hk ⟨dd, hdd, hw⟩ hes F hF c hc _ _ _ _
      ⟨by simp only [DState.store]; omega, by simp only [DState.store]; omega⟩
  · simp only [if_neg hes]
    have hes' : (nodeRec D (nodeRec D i).element).sszSize = 0 := by omega
    by_cases h0 : (nodeRec D i).kind ≠ kindVector ∧ scope = 0
    · simp only [if_pos h0]
    simp only [if_neg h0]
    exact varEntries_m hN hE hb i _ hn hk ⟨dd, hdd, hw⟩ hes' F hF c hc r b scope hsc st hI hΦ

theorem fields_m (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector)
    (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (hi : i < D.nodesCount) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hk : (nodeRec D i).kind = kindContainer) (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1)
    (c : DecChild) (hc : MAgree D m e pos0 F c) (vv scope : Nat)
    (hsc : scope < 2 ^ 64 ∨ scope = (nodeRec D i).sszSize) (st : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e)
    (hroom : (nodeRec D i).sszSize = 0 →
      vv + 24 + 32 * (e - st.pos) < 2 ^ 62 ∧ st.next = vv + (nodeRec D i).valueFixed) :
    decFields D m c (nodeRec D i) vv scope e st = decFields D m (decWalk D m e F) (nodeRec D i) vv scope e st := by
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
  -- pass 1
  have hpass : decFixedPass D c vv e fs st = decFixedPass D (decWalk D m e F) vv e fs st := by
    unfold decFixedPass
    refine (foldlM_congr (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e) _ _ fs st hI ?_).1
    intro s' f hf hP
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
      have hcall : CallOk D e pos0 F f.node ⟨vv + f.memOffset, vv, formPlace⟩ (nodeRec D f.node).sszSize s' :=
        ⟨⟨entry_field_fixed D e i _ hn hk hwf hN fs hfs f hf hfx vv s' hP.2, hP.1, hb.1, hb.2, Or.inr rfl⟩, by
          show 2 * (D.nodesCount - f.node) + (if formPlace = formPlace then 1 else 0) ≤ F
          rw [if_pos rfl]; omega⟩
      refine ⟨hc _ _ _ _ ⟨hcall, ?_⟩, fun st'' hw => acc_pos hN hE _ _ _ _ _ _ hcall hw⟩
      unfold MB; rw [if_pos hfx]; trivial
  unfold decFields
  dsimp only
  rw [hfr, hpass]
  cases hst1 : decFixedPass D (decWalk D m e F) vv e fs st with
  | error c' => rfl
  | ok st1 =>
  dsimp only
  have hst1' := hst1
  unfold decFixedPass at hst1'
  obtain ⟨hP1, hn1, hp1⟩ := foldlM_exact (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e) _ (EncodeComposes.fw D) fs st st1
    ⟨hI.1, hI.2⟩ (by
      intro s' f hf hP s2 hw2
      by_cases hv : fieldVariable f = true
      · simp only [hv, if_true] at hw2
        split at hw2
        · cases hw2
        · simp only [Except.ok.injEq] at hw2
          subst hw2
          have h0 := (hff f hf).2.2.mp hv
          refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, rfl, ?_⟩
          simp [EncodeComposes.fw, EncodeComposes.headOf, h0]
      · have hv' : fieldVariable f = false := by simpa using hv
        simp only [hv', Bool.false_eq_true, if_false] at hw2
        have hfx : (nodeRec D f.node).sszSize ≠ 0 := fun h0 => hv ((hff f hf).2.2.mpr h0)
        have hcall : CallOk D e pos0 F f.node ⟨vv + f.memOffset, vv, formPlace⟩ (nodeRec D f.node).sszSize s' :=
          ⟨⟨entry_field_fixed D e i _ hn hk hwf hN fs hfs f hf hfx vv s' hP.2, hP.1, hb.1, hb.2, Or.inr rfl⟩, by
            show 2 * (D.nodesCount - f.node) + (if formPlace = formPlace then 1 else 0) ≤ F
            rw [if_pos rfl]; have := (hff f hf).1; omega⟩
        obtain ⟨a1, a2⟩ := acc_pos hN hE _ _ _ _ _ _ hcall hw2
        obtain ⟨f1, f2⟩ := fixed_acc hN hE _ _ _ _ _ _ hcall hfx hw2
        refine ⟨⟨a1, a2⟩, f1, ?_⟩
        rw [f2]; simp [EncodeComposes.fw, EncodeComposes.headOf, hfx]) hst1'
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
    obtain ⟨hR, hnext⟩ := hroom hn0
    have h19 := var_vf19 hN i _ hn hk hn0 fs hfs
    split
    · rfl
    · cases hcs : checkSpans (varSpans m st.pos scope (f0 :: rest)) with
      | error c' => rfl
      | ok u =>
        dsimp only
        unfold decBodies
        refine (foldlM_congr (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e ∧ vv + (nodeRec D i).valueFixed ≤ s'.next ∧
          s'.next + 32 * (e - s'.pos) ≤ vv + 32 * (e - st.pos)) _ _ _ st1
          ⟨hP1.1, hP1.2, by omega, by omega⟩ ?_).1
        intro s' x hx hP
        obtain ⟨f, start, stop⟩ := x
        obtain ⟨h1, h2⟩ := varSpans_mem m st.pos scope _ _ hx
        have h1' : f ∈ fs.filter fieldVariable := by rw [hfl]; exact h1
        have h1'' := List.mem_filter.mp h1'
        obtain ⟨hlt, hlt2, hfv'⟩ := hff f h1''.1
        have hvar' : (nodeRec D f.node).sszSize = 0 := hfv'.mp h1''.2
        have hspan : stop - start < 2 ^ 64 := by rcases h2 with h2 | h2 <;> (dsimp only at h2; omega)
        have hcall : CallOk D e pos0 F f.node ⟨vv + f.memOffset, vv, formPlace⟩ (stop - start) s' :=
          ⟨⟨entry_field_var D hN hE e i _ hn hk hwf fs hfs f h1''.1 hvar' vv s' hP.2.1 hP.2.2.1, hP.1, hb.1, hb.2,
            Or.inl hspan⟩, by
            show 2 * (D.nodesCount - f.node) + (if formPlace = formPlace then 1 else 0) ≤ F
            rw [if_pos rfl]; omega⟩
        refine ⟨hc _ _ _ _ ⟨hcall, ?_⟩, fun s2 hw2 => ?_⟩
        · unfold MB; rw [if_neg (show ¬(nodeRec D f.node).sszSize ≠ 0 by rw [hvar']; decide), if_pos rfl]; omega
        · have a := acc_pos hN hE _ _ _ _ _ _ hcall hw2
          obtain ⟨g1, g2⟩ := grow_all hN hE F _ _ _ _ _ hcall hw2
          rw [if_pos rfl] at g2
          have g3 := next_ge_of_walk D m hN hE e F f.node _ _ s' s2 hcall.1.1 rfl hcall.2 hw2
          exact ⟨a.1, a.2, by omega, by omega⟩

/-- Pass 1 of a variable-size container at `vv` (label 41), when it accepts: `cursor.next` is
as it was, and `value_fixed` is at most 32 times the bytes pass 1 read. So for a nested or
top container, whose call sets `cursor.next` to `slot.p + value_fixed` before pass 1, that
sum is below 2^62 once pass 1 has accepted. -/
theorem pass1_vf (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (hi : i < D.nodesCount) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hk : (nodeRec D i).kind = kindContainer) (hn0 : (nodeRec D i).sszSize = 0)
    (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (vv : Nat) (st st1 : DState)
    (hI : pos0 ≤ st.pos ∧ st.pos ≤ e)
    (hst1 : decFixedPass D (decWalk D m e F) vv e (fieldRecs D (nodeRec D i)) st = .ok st1) :
    st1.next = st.next ∧ st.pos ≤ st1.pos ∧ st1.pos ≤ e ∧
      (nodeRec D i).valueFixed + 32 * (e - st1.pos) ≤ 32 * (e - st.pos) := by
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
  rw [hfr] at hst1
  have hst1' := hst1
  unfold decFixedPass at hst1'
  obtain ⟨hP1, hn1, hp1⟩ := foldlM_exact (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e) _ (EncodeComposes.fw D) fs st st1
    ⟨hI.1, hI.2⟩ (by
      intro s' f hf hP s2 hw2
      by_cases hv : fieldVariable f = true
      · simp only [hv, if_true] at hw2
        split at hw2
        · cases hw2
        · simp only [Except.ok.injEq] at hw2
          subst hw2
          have h0 := (hff f hf).2.2.mp hv
          refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, rfl, ?_⟩
          simp [EncodeComposes.fw, EncodeComposes.headOf, h0]
      · have hv' : fieldVariable f = false := by simpa using hv
        simp only [hv', Bool.false_eq_true, if_false] at hw2
        have hfx : (nodeRec D f.node).sszSize ≠ 0 := fun h0 => hv ((hff f hf).2.2.mpr h0)
        have hcall : CallOk D e pos0 F f.node ⟨vv + f.memOffset, vv, formPlace⟩ (nodeRec D f.node).sszSize s' :=
          ⟨⟨entry_field_fixed D e i _ hn hk hwf hN fs hfs f hf hfx vv s' hP.2, hP.1, hb.1, hb.2, Or.inr rfl⟩, by
            show 2 * (D.nodesCount - f.node) + (if formPlace = formPlace then 1 else 0) ≤ F
            rw [if_pos rfl]; have := (hff f hf).1; omega⟩
        obtain ⟨a1, a2⟩ := acc_pos hN hE _ _ _ _ _ _ hcall hw2
        obtain ⟨f1, f2⟩ := fixed_acc hN hE _ _ _ _ _ _ hcall hfx hw2
        refine ⟨⟨a1, a2⟩, f1, ?_⟩
        rw [f2]; simp [EncodeComposes.fw, EncodeComposes.headOf, hfx]) hst1'
  have h19 := var_vf19 hN i _ hn hk hn0 fs hfs
  exact ⟨hn1, by omega, hP1.2, by omega⟩

/-! ## One step and every depth -/

theorem mstep (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (F i : Nat) (s : SlotRef)
    (scope : Nat) (st : DState) (h : MOk D e pos0 (F + 1) i s scope st) (c : DecChild) (hc : MAgree D m e pos0 F c) :
    decStep D m c e i s scope st = decStep D m (decWalk D m e F) e i s scope st := by
  obtain ⟨⟨⟨hW, hp0, hb1, hb2, hsc⟩, hF⟩, hmb⟩ := h
  obtain ⟨hi, hform, hwf, hpe, hpart⟩ := hW
  have hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56 := ⟨hb1, hb2⟩
  have hn := node_of_lt hi
  unfold needW at hF
  unfold MB at hmb
  unfold decStep
  dsimp only
  by_cases hpl : s.form = formPlace
  · rw [if_pos hpl] at hF
    simp only [hpl, ne_eq, not_true_eq_false, if_false]
    by_cases hs : (nodeRec D i).sszSize = 0
    · simp only [if_pos hs]
      rw [if_neg (by rw [hs]; decide), if_pos hpl] at hmb
      rw [part_m hN hE hb i hi hwf hs F (by omega) (fun _ => by omega) c hc s.p s.b scope
        (by rcases hsc with h | h <;> omega) st ⟨hp0, hpe⟩ (by omega) (fun _ => hmb)]
    simp only [if_neg hs]
    rw [if_pos hs] at hmb
    by_cases hk : (nodeRec D i).kind = kindContainer
    · simp only [if_pos hk]
      rw [fields_m hN hE hb i hi hwf hk F (by omega) c hc s.p scope hsc st ⟨hp0, hpe⟩
        (fun h => absurd h hs)]
    simp only [if_neg hk]
    by_cases hv : (nodeRec D i).kind = kindVector
    · simp only [if_pos hv]
      by_cases h1 : scope ≠ (nodeRec D i).sszSize
      · simp only [if_pos h1]
      simp only [if_neg h1]
      obtain ⟨en, hen, _, hsz⟩ := EncodeComposes.vector_facts D hN i _ hn hv
      have hes : (nodeRec D (nodeRec D i).element).sszSize ≠ 0 := by
        rw [EncodeComposes.nodeRec_of hen]; intro h0; rw [hsz, if_neg (by simpa using h0)] at hs; exact hs rfl
      rw [fixedEntries_m hN hb hE i _ hn (Or.inl hv) hwf hes F (by omega) c hc _ s.p s.b st ⟨hp0, hpe⟩]
    simp only [if_neg hv]
  · simp only [hpl, ne_eq, not_false_eq_true, if_true]
    have hs : (nodeRec D i).sszSize = 0 := by
      rcases hform with h | ⟨h, _⟩
      · exact absurd h hpl
      · exact h
    rw [if_neg hpl] at hF
    rw [if_neg (by rw [hs]; decide), if_neg hpl] at hmb
    have hsc' : scope < 2 ^ 64 := by rcases hsc with h | h <;> omega
    by_cases hk : (nodeRec D i).kind = kindContainer
    · simp only [if_pos hk]
      rw [fields_m hN hE hb i hi hwf hk F (by omega) c hc s.p scope hsc
        ({ st with next := s.p + (nodeRec D i).valueFixed }) ⟨hp0, hpe⟩
        (fun _ => ⟨hmb, rfl⟩)]
    · simp only [if_neg hk]
      obtain ⟨dd, hdd, hwd⟩ := hwf
      have hkind := DecodeComposes.var_kinds hN D.fuel i dd hdd hwd _ hn hs
      have h24 : (nodeRec D i).valueFixed = 24 := by
        apply var_vf24 hN i _ hn hs
        rcases hkind with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact absurd h hk
      rw [part_m hN hE hb i hi ⟨dd, hdd, hwd⟩ hs F (by omega) (fun h => absurd h hk) c hc (s.p + 8) s.p scope hsc'
        ({ st with next := s.p + (nodeRec D i).valueFixed }) ⟨hp0, hpe⟩
        (show s.p + (nodeRec D i).valueFixed + 32 * (e - st.pos) < 2 ^ 62 by omega)
        (fun h => absurd h hk)]

/-- The walk in which every call outside `MOk` is answered by the oracle `o`. -/
noncomputable def mWalk (D : Descriptor) (m : Memory) (e pos0 : Nat) (o : DecChild) : Nat → DecChild
  | 0, _, _, _, _ => .error noCode
  | F + 1, i, s, scope, st =>
    open Classical in
    decStep D m (fun j s' sc st' => if MOk D e pos0 F j s' sc st' then mWalk D m e pos0 o F j s' sc st'
      else o j s' sc st') e i s scope st

/-- Measure mode: no call at any depth fails `MOk` (child calls keep the condition, on
every path). -/
theorem mWalk_eq (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (o : DecChild) :
    ∀ F i s scope st, MOk D e pos0 F i s scope st → mWalk D m e pos0 o F i s scope st = decWalk D m e F i s scope st
  | 0, _, _, _, _, _ => rfl
  | F + 1, i, s, scope, st, h => by
    show decStep D m _ e i s scope st = decStep D m (decWalk D m e F) e i s scope st
    apply mstep hN hE F i s scope st h
    intro j s' sc st' hj
    simp only [if_pos hj]
    exact mWalk_eq hN hE o F j s' sc st' hj

/-! ## What `MOk` gives -/

/-- For a variable-size type, every sum a call meeting `MOk` computes on `cursor.next` for
a length `k` within the encoding stays below 2^64: `cursor.next + ROUND8(k)` for a part
of `k` bytes (labels 31, 33, after the length was compared with `ctx.end − cursor.pos`),
and `cursor.next + 8 × k + 7`. -/
theorem measure_sums {F i : Nat} {s : SlotRef} {scope : Nat}
    {st : DState} (h : MOk D e pos0 F i s scope st) (hs : (nodeRec D i).sszSize = 0) :
    ∀ nx k, nx ≤ (if s.form = formPlace then st.next else s.p + 24) → k ≤ e - st.pos →
      nx + roundUp8 k < 2 ^ 64 ∧ nx + 8 * k + 7 < 2 ^ 64 := by
  obtain ⟨hco, hmb⟩ := h
  unfold MB at hmb
  rw [if_neg (by rw [hs]; decide)] at hmb
  intro nx k hnx hk
  unfold roundUp8
  split at hnx <;> (split at hmb <;> omega)

/-- A nested or top value of a variable-size type that is not a container: `slot.p + value_fixed`
(`value_fixed` is 24) is below 2^62. -/
theorem measure_vf24 (hN : MerkleSeq.AllValid D) {F i : Nat} {s : SlotRef} {scope : Nat} {st : DState}
    (h : MOk D e pos0 F i s scope st) (hs : (nodeRec D i).sszSize = 0) (hpl : s.form ≠ formPlace)
    (hk : (nodeRec D i).kind ≠ kindContainer) :
    (nodeRec D i).valueFixed = 24 ∧ s.p + (nodeRec D i).valueFixed < 2 ^ 62 := by
  obtain ⟨hco, hmb⟩ := h
  obtain ⟨⟨⟨hi, _, hwf, _, _⟩, _⟩, _⟩ := hco
  have hn := node_of_lt hi
  obtain ⟨dd, hdd, hwd⟩ := hwf
  have hkind := DecodeComposes.var_kinds hN D.fuel i dd hdd hwd _ hn hs
  have h24 : (nodeRec D i).valueFixed = 24 := by
    apply var_vf24 hN i _ hn hs
    rcases hkind with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h hk
  unfold MB at hmb
  rw [if_neg (by rw [hs]; decide), if_neg hpl] at hmb
  exact ⟨h24, by omega⟩

/-- An accepted call meeting `MOk` ends with `cursor.next` below 2^62 (variable size) or
unchanged (fixed size), so `HoldsU64` of it holds. -/
theorem measure_next_lt (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) {F i : Nat} {s : SlotRef}
    {scope : Nat} {st st' : DState} (h : MOk D e pos0 F i s scope st)
    (hw : decWalk D m e F i s scope st = .ok st') :
    ((nodeRec D i).sszSize ≠ 0 → st'.next = st.next) ∧ ((nodeRec D i).sszSize = 0 → st'.next < 2 ^ 62) := by
  obtain ⟨hco, hmb⟩ := h
  refine ⟨fun hs => (fixed_acc hN hE _ _ _ _ _ _ hco hs hw).1, fun hs => ?_⟩
  have hp := acc_pos hN hE _ _ _ _ _ _ hco hw
  obtain ⟨g1, g2⟩ := grow_all hN hE F _ _ _ _ _ hco hw
  unfold MB at hmb
  rw [if_neg (by rw [hs]; decide)] at hmb
  by_cases hpl : s.form = formPlace
  · rw [if_pos hpl] at hmb g2; omega
  · rw [if_neg hpl] at hmb g2; split at g2 <;> omega

/-- The measure-mode entry conjunct gives `MB`. -/
theorem mb_of (D : Descriptor) (e i : Nat) (s : SlotRef) (st : DState)
    (h2 : (nodeRec D i).sszSize = 0 → (if s.form = formPlace then st.next else s.p) + 24 + 32 * (e - st.pos) < 2 ^ 62) :
    MB D e i s st := by
  rcases Nat.eq_zero_or_pos (nodeRec D i).sszSize with hs | hs
  · have hn : ¬((nodeRec D i).sszSize ≠ 0) := fun h => h hs
    unfold MB
    rw [if_neg hn]
    exact h2 hs
  · have hn : (nodeRec D i).sszSize ≠ 0 := by omega
    unfold MB
    rw [if_pos hn]
    trivial

/-- The measure `DE_TOP` call (value start 0) meets `MOk`. -/
theorem measure_top (m : Memory) (d start count : Nat) (hv : DescriptorValid m d) (hc : count < 2 ^ 64)
    (hend : start + count ≤ 2 ^ 56) :
    MOk (descriptorAt m d) (start + count) start (valueFuel (descriptorAt m d)) (descriptorAt m d).root
      (if (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0 then ⟨0, 0, formPlace⟩
        else ⟨0, 0, formTop⟩) count
      ⟨start, if (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0 then
        0 + (nodeRec (descriptorAt m d) (descriptorAt m d).root).memSize else 0, []⟩ := by
  have hco := top_callOk m d 0 start count hv hc hend
  generalize hD : descriptorAt m d = D at hco ⊢
  refine ⟨hco, mb_of _ _ _ _ _ (fun hs0 => ?_)⟩
  have hs' : ¬((nodeRec D D.root).sszSize ≠ 0) := by simpa using hs0
  have e1 : (if (nodeRec D D.root).sszSize ≠ 0 then (⟨0, 0, formPlace⟩ : SlotRef) else ⟨0, 0, formTop⟩) =
      ⟨0, 0, formTop⟩ := if_neg hs'
  rw [e1]
  show (if formTop = formPlace then _ else 0) + 24 + 32 * (start + count - start) < 2 ^ 62
  rw [if_neg (show ¬formTop = formPlace by decide)]
  omega

/-- Write mode: in an accepted nested or top container, `slot.p + value_fixed` is at most
`cursor.next` after it, so by `AccOk` it is at most `N < 2^64`. -/
theorem nested_vf_le (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (F i : Nat) (s : SlotRef) (scope : Nat)
    (st st' : DState) (h : CallOk D e pos0 (F + 1) i s scope st) (hpl : s.form ≠ formPlace)
    (hk : (nodeRec D i).kind = kindContainer) (hw : decWalk D m e (F + 1) i s scope st = .ok st') :
    s.p + (nodeRec D i).valueFixed ≤ st'.next := by
  obtain ⟨⟨⟨hi, hform, hwf, hpe, hpart⟩, hp0, hb1, hb2, hsc⟩, hF⟩ := h
  have hs : (nodeRec D i).sszSize = 0 := by
    rcases hform with h | ⟨h, _⟩
    · exact absurd h hpl
    · exact h
  unfold needW at hF
  rw [if_neg hpl] at hF
  rw [decWalk_succ] at hw
  unfold decStep at hw
  obtain ⟨st'', hr, _, hnx⟩ := finish_inv _ _ _ hw
  dsimp only at hr
  simp only [hpl, ne_eq, not_false_eq_true, if_true, if_pos hk] at hr
  obtain ⟨_, _, g3⟩ := fields_grow hN hE ⟨hb1, hb2⟩ i hi hwf hk hs F (by omega) (grow_all hN hE F) s.p scope
    (by rcases hsc with h | h <;> omega) ({ st with next := s.p + (nodeRec D i).valueFixed }) st'' ⟨hp0, hpe⟩
    (Nat.le_refl _) hr
  omega

end Ssz.Proofs.Reference.DecodeEntry2
