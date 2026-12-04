import SszProofs.Reference.DecodeBounds2Grow

/-!
Every call inside an accepted call, relative to the value it builds.

For an accepted call whose `cursor.next` ends at or below `N`, and whose value starts at
or after `v`, `AccOk` holds for each call at every depth (`aWalk_eq`): the call meets
`CallOk`, is accepted with its `cursor.next` ending at or below `N`, its slot lies at or
after `v`, its in-place storage (`inPlaceOf`) ends at or below `N`, and in place its
`cursor.next` is at or after `v`. With `N = v + size` in the write pass of
`ssz_deserialize` (accepted, since the measure pass accepted) every `cursor.next`, every
slot and every part of every call lies in `[v, v + size)`, below 2^64.

`acc_step` is the one-step form: an accepted call makes no child call outside `AccOk`.
-/
namespace Ssz.Proofs.Reference.DecodeEntry2

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeBounds2

variable {D : Descriptor} {m : Memory} {e pos0 v N : Nat}

/-- The in-place storage of a call: `mem_size` for a fixed-size type in place, the
16-byte `PartRef` for a variable-size type in place, none for a nested or top value. -/
def inPlaceOf (D : Descriptor) (j : Nat) (s : SlotRef) : Nat :=
  if s.form = formPlace then (if (nodeRec D j).sszSize ≠ 0 then (nodeRec D j).memSize else 16) else 0

/-- A call inside an accepted call whose value lies in `[v, N)`. -/
def AccOk (D : Descriptor) (m : Memory) (e pos0 v N F j : Nat) (s : SlotRef) (sc : Nat) (st : DState) : Prop :=
  CallOk D e pos0 F j s sc st ∧
    (∃ r, decWalk D m e F j s sc st = .ok r ∧ ((nodeRec D j).sszSize ≠ 0 ∨ r.next ≤ N)) ∧
    v ≤ s.p ∧ s.p + inPlaceOf D j s ≤ N ∧ (s.form = formPlace → (nodeRec D j).sszSize = 0 → v ≤ st.next)

def AgreeA (D : Descriptor) (m : Memory) (e pos0 v N F : Nat) (c : DecChild) : Prop :=
  ∀ j s sc st, AccOk D m e pos0 v N F j s sc st → c j s sc st = decWalk D m e F j s sc st

/-! ## Facts -/

/-- A nested or top call that the walk accepts ends at or after its value start. -/
theorem nonplace_next (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (F i : Nat) (s : SlotRef) (scope : Nat)
    (st st' : DState) (h : CallOk D e pos0 F i s scope st) (hpl : s.form ≠ formPlace)
    (hw : decWalk D m e F i s scope st = .ok st') : s.p ≤ st'.next := by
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
    rw [if_neg hpl] at haft
    obtain ⟨_, _, hnx, _⟩ := haft
    omega

/-- A fixed-size vector's in-place storage is `length × mem_size` of its element. -/
theorem vector_mem (hN : MerkleSeq.AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindVector) (hs : n.sszSize ≠ 0) : n.memSize = n.length * (nodeRec D n.element).memSize := by
  obtain ⟨n', x, hn', hx, hs', hm', _, _, _, _, hseq, _⟩ := hN i (MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn] at hx'
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ChildBuild.kind_ne_basic (Or.inl hk)
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_pos (Or.inl hk)] at hx'
  cases hen : D.node? n.element with
  | none => simp [hen, bind] at hx'
  | some en =>
  cases he : Builder.info D D.nodesCount n.element with
  | none => simp [hen, he, bind] at hx'
  | some e =>
  simp only [hen, he, bind, Option.bind_some, pure] at hx'
  obtain ⟨_, cm, _⟩ := ChildBuild.child_info D hN _ en e hen he
  rw [EncodeComposes.nodeRec_of hen]
  split at hx'
  · cases hx'; simp only [Builder.finish] at hm'; rw [hm', cm]
  · cases hx'; simp only [Builder.finish] at hs'; exact absurd hs' hs

theorem foldlM_acc {α : Type} (I : DState → Prop) (f g : DState → α → Except Nat DState) :
    ∀ (l : List α) (st st' : DState), I st → l.foldlM g st = .ok st' →
      (∀ s x s1, x ∈ l → I s → g s x = .ok s1 → I s1 ∧ s.next ≤ s1.next) →
      (∀ s x s1, x ∈ l → I s → g s x = .ok s1 → s1.next ≤ st'.next → f s x = g s x) →
      l.foldlM f st = l.foldlM g st ∧ st.next ≤ st'.next
  | [], st, st', _, h, _, _ => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨rfl, Nat.le_refl _⟩
  | x :: rest, st, st', hI, h, hm, hs => by
    simp only [List.foldlM_cons] at h ⊢
    cases hg : g st x with
    | error c => rw [hg] at h; simp [bind, Except.bind] at h
    | ok s1 =>
      rw [hg] at h
      obtain ⟨hI1, hmono⟩ := hm st x s1 (by simp) hI hg
      obtain ⟨e1, e2⟩ := foldlM_acc I f g rest s1 st' hI1 h (fun s y s2 hy => hm s y s2 (by simp [hy]))
        (fun s y s2 hy => hs s y s2 (by simp [hy]))
      rw [hs st x s1 (by simp) hI hg e2, hg]
      exact ⟨e1, by omega⟩

theorem mul_succ_le (k c w : Nat) (h : k < c) : k * w + w ≤ c * w := by
  have := Nat.mul_le_mul_right w (show k + 1 ≤ c by omega)
  rw [Nat.succ_mul] at this; exact this

/-! ## Loops -/

theorem fixedEntries_acc (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 32 ∧ e ≤ 2 ^ 63)
    (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindVector ∨ n.kind = kindList)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize ≠ 0)
    (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (c : DecChild) (hc : AgreeA D m e pos0 v N F c)
    (count a b : Nat) (st st' : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e)
    (hacc : decFixedEntries (decWalk D m e F) n.element count a (nodeRec D n.element).memSize b
      (nodeRec D n.element).sszSize st = .ok st')
    (hva : v ≤ a) (hin : a + count * (nodeRec D n.element).memSize ≤ N) :
    decFixedEntries c n.element count a (nodeRec D n.element).memSize b (nodeRec D n.element).sszSize st =
      decFixedEntries (decWalk D m e F) n.element count a (nodeRec D n.element).memSize b
        (nodeRec D n.element).sszSize st := by
  obtain ⟨hlt, hel⟩ := elem_order hN hn hk
  unfold decFixedEntries at hacc ⊢
  have hcall : ∀ (s' : DState) (k : Nat), pos0 ≤ s'.pos ∧ s'.pos ≤ e →
      CallOk D e pos0 F n.element ⟨a + k * (nodeRec D n.element).memSize, b, formPlace⟩
        (nodeRec D n.element).sszSize s' := fun s' k hI' =>
    ⟨⟨entry_elem_fixed D hN e i n hn hk hwf hes _ _ s' hI'.2, hI'.1, hb.1, hb.2, Or.inr rfl⟩, by
      show 2 * (D.nodesCount - n.element) + (if formPlace = formPlace then 1 else 0) ≤ F
      rw [if_pos rfl]; omega⟩
  refine (foldlM_acc (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e) _ _ _ st st' hI hacc ?_ ?_).1
  · intro s' k s1 _ hI' hw
    have h1 := acc_pos hN hE _ _ _ _ _ _ (hcall s' k hI') hw
    have h2 := fixed_acc hN hE _ _ _ _ _ _ (hcall s' k hI') hes hw
    exact ⟨⟨h1.1, h1.2⟩, by omega⟩
  · intro s' k s1 hk' hI' hw hle
    have hkc : k < count := List.mem_range.mp hk'
    have := mul_succ_le k count (nodeRec D n.element).memSize hkc
    apply hc
    refine ⟨hcall s' k hI', ⟨s1, hw, Or.inl hes⟩, by dsimp only; omega, ?_, fun _ h => absurd h hes⟩
    unfold inPlaceOf
    rw [if_pos rfl, if_pos hes]
    dsimp only; omega

theorem nestedEntries_acc (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 32 ∧ e ≤ 2 ^ 63)
    (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindVector ∨ n.kind = kindList)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize = 0)
    (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (c : DecChild) (hc : AgreeA D m e pos0 v N F c)
    (t scope count : Nat) (hsc : scope < 2 ^ 32) (st st' : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e ∧ v ≤ st.next)
    (hacc : decNestedEntries m (decWalk D m e F) n.element t scope count st = .ok st') (hst' : st'.next ≤ N) :
    decNestedEntries m c n.element t scope count st = decNestedEntries m (decWalk D m e F) n.element t scope count st ∧
      st.next ≤ st'.next := by
  obtain ⟨hlt, hel⟩ := elem_order hN hn hk
  unfold decNestedEntries at hacc ⊢
  have hcall : ∀ (s' : DState) (k : Nat), pos0 ≤ s'.pos ∧ s'.pos ≤ e ∧ v ≤ s'.next →
      CallOk D e pos0 F n.element ⟨s'.next, s'.next, formNested⟩
        ((if k + 1 < count then u32At m (t + 4 * (k + 1)) else scope) - u32At m (t + 4 * k)) s' :=
    fun s' k hI' =>
    ⟨⟨entry_elem_nested D hN e i n hn hk hwf hes s' hI'.2.1, hI'.1, hb.1, hb.2, Or.inl (by
      have := u32_lt m (t + 4 * (k + 1)); split <;> omega)⟩, by
      show 2 * (D.nodesCount - n.element) + (if formNested = formPlace then 1 else 0) ≤ F
      rw [if_neg (by decide)]; omega⟩
  refine foldlM_acc (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e ∧ v ≤ s'.next) _ _ _ st st' hI hacc ?_ ?_
  · intro s' k s1 _ hI' hw
    have h1 := acc_pos hN hE _ _ _ _ _ _ (hcall s' k hI') hw
    have h2 := nonplace_next hN hE _ _ _ _ _ _ (hcall s' k hI') (show ¬formNested = formPlace by decide) hw
    exact ⟨⟨h1.1, h1.2, by dsimp only at h2; omega⟩, by dsimp only at h2; omega⟩
  · intro s' k s1 _ hI' hw hle
    have h2 := nonplace_next hN hE _ _ _ _ _ _ (hcall s' k hI') (show ¬formNested = formPlace by decide) hw
    apply hc
    refine ⟨hcall s' k hI', ⟨s1, hw, Or.inr (by omega)⟩, by dsimp only; omega, ?_,
      fun h _ => absurd h (show ¬formNested = formPlace by decide)⟩
    unfold inPlaceOf
    rw [if_neg (show ¬formNested = formPlace by decide)]
    dsimp only at h2 ⊢; omega

theorem varEntries_acc (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 32 ∧ e ≤ 2 ^ 63)
    (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindVector ∨ n.kind = kindList)
    (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ()) (hes : (nodeRec D n.element).sszSize = 0)
    (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (c : DecChild) (hc : AgreeA D m e pos0 v N F c)
    (r b scope : Nat) (hsc : scope < 2 ^ 32) (st st' : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e ∧ v ≤ st.next)
    (hacc : decVarEntries m (decWalk D m e F) n r b scope e st = .ok st') (hst' : st'.next ≤ N) :
    decVarEntries m c n r b scope e st = decVarEntries m (decWalk D m e F) n r b scope e st := by
  unfold decVarEntries at hacc ⊢
  dsimp only at hacc ⊢
  split
  · rfl
  · rename_i count heq
    rw [heq] at hacc
    dsimp only at hacc
    split
    · rfl
    · rename_i hco
      rw [hco] at hacc
      dsimp only at hacc
      have hb4 : st.pos + 4 * count ≤ e := by
        revert heq
        repeat' split
        all_goals intro h
        all_goals (try simp only [reduceCtorEq] at h)
        all_goals (simp only [Except.ok.injEq] at h; subst h; omega)
      exact (nestedEntries_acc hN hE hb i n hn hk hwf hes F hF c hc _ scope count hsc _ st'
        ⟨by simp only [DState.store]; omega, by simp only [DState.store]; omega, by simp only [DState.store]; omega⟩
        hacc hst').1

theorem part_acc (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 32 ∧ e ≤ 2 ^ 63)
    (i : Nat) (hi : i < D.nodesCount) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hs : (nodeRec D i).sszSize = 0) (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1)
    (hFc : (nodeRec D i).kind = kindContainer → 2 * (D.nodesCount - i) ≤ F)
    (c : DecChild) (hc : AgreeA D m e pos0 v N F c) (r b scope : Nat) (hsc : scope < 2 ^ 32) (st st' : DState)
    (hI : pos0 ≤ st.pos ∧ st.pos ≤ e ∧ v ≤ st.next)
    (hacc : decPart D m (decWalk D m e F) i (nodeRec D i) r b scope e st = .ok st') (hst' : st'.next ≤ N) :
    decPart D m c i (nodeRec D i) r b scope e st = decPart D m (decWalk D m e F) i (nodeRec D i) r b scope e st := by
  have hn := node_of_lt hi
  unfold decPart at hacc ⊢
  by_cases k1 : (nodeRec D i).kind = kindContainer
  · simp only [if_pos k1] at hacc ⊢
    have hcall : CallOk D e pos0 F i ⟨st.next, st.next, formNested⟩ scope st :=
      ⟨⟨⟨hi, Or.inr ⟨hs, Or.inl rfl⟩, hwf, hI.2.1, fun h => absurd h (show ¬formNested = formPlace by decide)⟩,
        hI.1, hb.1, hb.2, Or.inl hsc⟩, by
        show 2 * (D.nodesCount - i) + (if formNested = formPlace then 1 else 0) ≤ F
        rw [if_neg (by decide)]; have := hFc k1; omega⟩
    cases hw : decWalk D m e F i ⟨st.next, st.next, formNested⟩ scope st with
    | error c' => rw [hw] at hacc; cases hacc
    | ok st1 =>
      rw [hw] at hacc
      simp only [Except.ok.injEq] at hacc
      subst hacc
      have h2 := nonplace_next hN hE _ _ _ _ _ _ hcall (show ¬formNested = formPlace by decide) hw
      simp only [DState.store] at hst'
      rw [hc _ _ _ _ ⟨hcall, ⟨st1, hw, Or.inr hst'⟩, by dsimp only; omega, by
        unfold inPlaceOf; rw [if_neg (show ¬formNested = formPlace by decide)]; dsimp only at h2 ⊢; omega,
        fun h _ => absurd h (show ¬formNested = formPlace by decide)⟩, hw]
  simp only [if_neg k1] at hacc ⊢
  by_cases k2 : (nodeRec D i).kind = kindByteList
  · simp only [if_pos k2]
  simp only [if_neg k2] at hacc ⊢
  by_cases k3 : (nodeRec D i).kind = kindBitList
  · simp only [if_pos k3]
  simp only [if_neg k3] at hacc ⊢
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
  unfold decElems at hacc ⊢
  dsimp only at hacc ⊢
  by_cases hes : (nodeRec D (nodeRec D i).element).sszSize ≠ 0
  · simp only [if_pos hes] at hacc ⊢
    by_cases h0 : scope = 0
    · simp only [if_pos h0]
    simp only [if_neg h0] at hacc ⊢
    by_cases h1 : scope % (nodeRec D (nodeRec D i).element).sszSize ≠ 0
    · simp only [if_pos h1]
    simp only [if_neg h1] at hacc ⊢
    by_cases h2 : (nodeRec D i).length < scope / (nodeRec D (nodeRec D i).element).sszSize
    · simp only [if_pos h2]
    simp only [if_neg h2] at hacc ⊢
    have hm := mul_nowrap D hN _ _ (node_of_lt hel) hes scope hsc
    have hex := hacc
    unfold decFixedEntries at hex
    obtain ⟨_, hx1, _⟩ := foldlM_exact (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e) _
      (fun _ => (nodeRec D (nodeRec D i).element).sszSize) _ _ st'
      ⟨by simp only [DState.store]; omega, by simp only [DState.store]; omega⟩ (by
        intro s' k _ hP s2 hw2
        have hcall : CallOk D e pos0 F (nodeRec D i).element
            ⟨st.next + k * (nodeRec D (nodeRec D i).element).memSize, b, formPlace⟩
            (nodeRec D (nodeRec D i).element).sszSize s' :=
          ⟨⟨entry_elem_fixed D hN e i _ hn hk ⟨dd, hdd, hw⟩ hes _ _ s' hP.2, hP.1, hb.1, hb.2, Or.inr rfl⟩, by
            show 2 * (D.nodesCount - (nodeRec D i).element) + (if formPlace = formPlace then 1 else 0) ≤ F
            rw [if_pos rfl]; omega⟩
        obtain ⟨a1, a2⟩ := acc_pos hN hE _ _ _ _ _ _ hcall hw2
        obtain ⟨f1, f2⟩ := fixed_acc hN hE _ _ _ _ _ _ hcall hes hw2
        exact ⟨⟨a1, a2⟩, f1, f2⟩) hex
    simp only [DState.store] at hx1
    have hr8 : (scope / (nodeRec D (nodeRec D i).element).sszSize) * (nodeRec D (nodeRec D i).element).memSize ≤
        roundUp8 ((nodeRec D (nodeRec D i).element).memSize * (scope / (nodeRec D (nodeRec D i).element).sszSize)) := by
      rw [Nat.mul_comm]; unfold roundUp8; omega
    exact fixedEntries_acc hN hE hb i _ hn hk ⟨dd, hdd, hw⟩ hes F hF c hc _ _ _ _ st'
      ⟨by simp only [DState.store]; omega, by simp only [DState.store]; omega⟩
      hacc hI.2.2 (by omega)
  · simp only [if_neg hes] at hacc ⊢
    have hes' : (nodeRec D (nodeRec D i).element).sszSize = 0 := by omega
    by_cases h0 : (nodeRec D i).kind ≠ kindVector ∧ scope = 0
    · simp only [if_pos h0]
    simp only [if_neg h0] at hacc ⊢
    exact varEntries_acc hN hE hb i _ hn hk ⟨dd, hdd, hw⟩ hes' F hF c hc r b scope hsc st st' hI hacc hst'

end Ssz.Proofs.Reference.DecodeEntry2
