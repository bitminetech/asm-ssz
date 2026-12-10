import SszProofs.Reference.FrameBuild

/-!
Frame lemmas, part 2a: the value readers of `Layout.Value`.

A read that succeeds in `m` gives the same value in `m'`, read through a descriptor view
`D'` with `DescSame D D'`, when `m'` agrees with `m` on the bytes the read covers: the
in-place bytes `mem_size` of a fixed-size value, the used bytes `partUsed` of a part,
and the size of a value with a size header. `ReadFrame` states the five readers
together; `readFrame_all` proves it for every fuel.
-/
namespace Ssz.Proofs.Reference.Frame

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerklePart Ssz.Proofs.Reference.ChildBuild

/-- The in-place bytes of node `i`. -/
def msz (D : Descriptor) (i : Nat) : Nat := ((D.node? i).getD default).memSize

theorem msz_of {D : Descriptor} {i : Nat} {n : TypeNode} (hn : D.node? i = some n) : msz D i = n.memSize := by
  simp [msz, hn]

theorem readVar_ss (D : Descriptor) (m : Memory) (r i v s : Nat) (x : Value) (n : TypeNode)
    (hn : D.node? i = some n) (h : readVar D m r i v s = some x) : n.sszSize = 0 := by
  cases r with
  | zero => simp [readVar] at h
  | succ r =>
    rw [readVar, hn] at h
    simp only [Option.bind_some, bind, pure] at h
    split at h
    · cases h
    · omega

/-- The five readers, one fuel `r`. -/
def ReadFrame (D D' : Descriptor) (m m' : Memory) (r : Nat) : Prop :=
  (∀ i p x, readFixed D m r i p = some x → SameBytes m m' p (msz D i) → readFixed D' m' r i p = some x) ∧
  (∀ i a cap cnt x, readPart D m r i a cap cnt = some x → SameBytes m m' a (Contract.L0.partUsed D m i a cnt) →
    readPart D' m' r i a cap cnt = some x ∧ Contract.L0.partUsed D' m' i a cnt = Contract.L0.partUsed D m i a cnt) ∧
  (∀ i v cap x s, readNested D m r i v cap = some (x, s) → SameBytes m m' v s →
    readNested D' m' r i v cap = some (x, s)) ∧
  (∀ e a cap cnt vs, readNestedSeq D m r e a cap cnt = some vs → SameBytes m m' a (walkFrom m cnt a - a) →
    readNestedSeq D' m' r e a cap cnt = some vs ∧ walkFrom m' cnt a = walkFrom m cnt a) ∧
  (∀ i v s x, readVar D m r i v s = some x → ((D.node? i).getD default).valueFixed ≤ s → SameBytes m m' v s →
    readVar D' m' r i v s = some x)

theorem zip_range_mem {α : Type} (l : List α) (k : Nat) (f : α) (h : (k, f) ∈ (List.range l.length).zip l) :
    ∃ hk : k < l.length, l[k] = f := by
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp h
  simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at hjeq
  obtain ⟨rfl, rfl⟩ := hjeq
  exact ⟨by simp at hj; omega, rfl⟩

section Readers

variable {D D' : Descriptor} (hD : DescSame D D') (hN : AllValid D) {m m' : Memory}
include hD hN

theorem fixed_step (r : Nat) (ih : ReadFrame D D' m m' r) :
    ∀ i p x, readFixed D m (r + 1) i p = some x → SameBytes m m' p (msz D i) →
      readFixed D' m' (r + 1) i p = some x := by
  obtain ⟨hF, _, _, _, _⟩ := ih
  intro i p x h hs
  cases hn : D.node? i with
  | none => rw [readFixed, hn] at h; cases h
  | some n =>
  have hn' : D'.node? i = some n := by rw [hD.node]; exact hn
  rw [msz_of hn] at hs
  have hv := hN i (node_lt hn)
  rw [readFixed_succ D m r i p n hn] at h
  rw [readFixed_succ D' m' r i p n hn']
  simp only [hD.node, fieldsOf_same hD]
  split at h; · cases h
  rename_i hs0
  rw [if_neg hs0]
  split at h
  · rename_i hk; rw [if_pos hk]
    obtain ⟨_, hm, _⟩ := node_uint hv hn hk
    rw [hm] at hs; rw [readLE_same _ _ hs]; exact h
  rename_i hk1; rw [if_neg hk1]
  split at h
  · rename_i hk; rw [if_pos hk]
    obtain ⟨_, hm, _⟩ := node_bool hv hn hk
    rw [hm] at hs
    have := byteAt_same hs 0 (by omega)
    simp only [Nat.add_zero] at this
    rw [this]; exact h
  rename_i hk2; rw [if_neg hk2]
  split at h
  · rename_i hk; rw [if_pos hk]
    obtain ⟨_, hm, _⟩ := node_byteVector hv hn hk
    rw [hm] at hs; rw [bytesAt_same hs]; exact h
  rename_i hk3; rw [if_neg hk3]
  split at h
  · rename_i hk; rw [if_pos hk]
    rw [bitVector_mem D hN i n hn hk] at hs; rw [bytesAt_same hs]; exact h
  rename_i hk5; rw [if_neg hk5]
  split at h
  · rename_i hk; rw [if_pos hk]
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨e, he, vs, hvs, rfl⟩ := h
    refine ⟨e, he, vs, mapM_frame _ _ _ (fun k hkr y hy => hF _ _ _ hy ?_) _ hvs, rfl⟩
    rw [msz_of he]
    have hvf := vector_fixed D hN i n hn hk hs0 e he
    have := ChildSlot.mul_succ_le k e.memSize n.length (List.mem_range.mp hkr)
    exact sb_sub hs (by omega) (by omega)
  rename_i hk7; rw [if_neg hk7]
  split at h
  · rename_i hk; rw [if_pos hk]
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨fs, hfs, vs, hvs, rfl⟩ := h
    refine ⟨fs, hfs, vs, mapM_frame _ _ _ (fun f hf y hy => hF _ _ _ hy ?_) _ hvs, rfl⟩
    obtain ⟨k, hkl, rfl⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨c, hc, _⟩ := readFixed_node D m r _ _ y hy
    rw [msz_of hc]
    have := (container_field D hN i n hn hk fs hfs k hkl c hc).1 hs0
    exact sb_sub hs (by omega) (by omega)
  · cases h

theorem part_step (r : Nat) (ih : ReadFrame D D' m m' r) :
    ∀ i a cap cnt x, readPart D m (r + 1) i a cap cnt = some x →
      SameBytes m m' a (Contract.L0.partUsed D m i a cnt) →
      readPart D' m' (r + 1) i a cap cnt = some x ∧
        Contract.L0.partUsed D' m' i a cnt = Contract.L0.partUsed D m i a cnt := by
  obtain ⟨hF, _, hNe, hS, _⟩ := ih
  intro i a cap cnt x h hs
  cases hn : D.node? i with
  | none => rw [readPart, hn] at h; cases h
  | some n =>
  have hn' : D'.node? i = some n := by rw [hD.node]; exact hn
  have hpu : Contract.L0.partUsed D m i a cnt =
      if n.kind = kindByteList then cnt else if n.kind = kindBitList then (cnt + 7) / 8
      else if n.kind = kindContainer then u64At m a
      else if ((D.node? n.element).getD default).sszSize ≠ 0 then
        cnt * ((D.node? n.element).getD default).memSize
      else walkFrom m cnt a - a := by
    simp only [Contract.L0.partUsed, hn, Option.getD_some]
  have hpu' : Contract.L0.partUsed D' m' i a cnt =
      if n.kind = kindByteList then cnt else if n.kind = kindBitList then (cnt + 7) / 8
      else if n.kind = kindContainer then u64At m' a
      else if ((D.node? n.element).getD default).sszSize ≠ 0 then
        cnt * ((D.node? n.element).getD default).memSize
      else walkFrom m' cnt a - a := by
    simp only [Contract.L0.partUsed, hn', hD.node, Option.getD_some]
  rw [hpu', hpu]
  rw [hpu] at hs
  rw [readPart_succ D m r i a cap cnt n hn] at h
  rw [readPart_succ D' m' r i a cap cnt n hn']
  simp only [hD.node]
  split at h; · cases h
  rename_i hs0
  rw [if_neg hs0]
  split at h
  · rename_i hk; rw [if_pos hk]; simp only [if_pos hk] at hs ⊢
    rw [bytesAt_same hs]; exact ⟨h, trivial⟩
  rename_i hk4; rw [if_neg hk4]; simp only [if_neg hk4] at hs ⊢
  split at h
  · rename_i hk; rw [if_pos hk]; simp only [if_pos hk] at hs ⊢
    rw [bytesAt_same hs]; exact ⟨h, trivial⟩
  rename_i hk6; rw [if_neg hk6]; simp only [if_neg hk6] at hs ⊢
  split at h
  · rename_i hk7; rw [if_pos hk7]
    have hk9 : n.kind ≠ kindContainer := by rcases hk7 with k | k <;> rw [k] <;> decide
    simp only [if_neg hk9] at hs ⊢
    cases hen : D.node? n.element with
    | none => rw [hen] at h; cases h
    | some en =>
    rw [hen, Option.bind_some] at h
    simp only [hen, Option.bind_some, Option.getD_some] at hs ⊢
    split at h; · cases h
    rw [if_neg ‹_›]
    split at h; · cases h
    rw [if_neg ‹_›]
    split at h
    · rename_i hes; rw [if_pos hes]; simp only [if_pos hes] at hs ⊢
      split at h
      · rename_i hc; rw [if_pos hc]
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨vs, hvs, rfl⟩ := h
        refine ⟨⟨vs, mapM_frame _ _ _ (fun k hkr y hy => hF _ _ _ hy ?_) _ hvs, rfl⟩, trivial⟩
        rw [msz_of hen]
        have := ChildSlot.mul_succ_le k en.memSize cnt (List.mem_range.mp hkr)
        exact sb_sub hs (by omega) (by omega)
      · cases h
    · rename_i hes; rw [if_neg hes]; simp only [if_neg hes] at hs ⊢
      simp only [Option.map_eq_some_iff] at h ⊢
      obtain ⟨vs, hvs, rfl⟩ := h
      obtain ⟨h1, h2⟩ := hS _ _ _ _ _ hvs hs
      exact ⟨⟨vs, h1, rfl⟩, by rw [h2]⟩
  rename_i hk7; rw [if_neg hk7]
  split at h
  · rename_i hk9; rw [if_pos hk9]; simp only [if_pos hk9] at hs ⊢
    split at h
    · rename_i hc1; rw [if_pos hc1]
      simp only [Option.map_eq_some_iff] at h ⊢
      obtain ⟨⟨y, s⟩, hy, rfl⟩ := h
      obtain ⟨r', n0, _, hn0, hss, hs8, hvf, _, hvar⟩ := ChildRead.nested_facts D m r i a cap y s hy
      rw [hn] at hn0; cases hn0
      have h8 := (var_vf D hN i n hn (readVar_ss D m r' i a s y n hn hvar)).1
      rw [← hss] at hs
      refine ⟨⟨(y, s), hNe _ _ _ _ _ hy hs, rfl⟩, ?_⟩
      exact u64At_same (sb_sub hs (Nat.le_refl a) (by omega))
    · cases h
  · cases h

theorem nested_step (r : Nat) (ih : ReadFrame D D' m m' r) :
    ∀ i v cap x s, readNested D m (r + 1) i v cap = some (x, s) → SameBytes m m' v s →
      readNested D' m' (r + 1) i v cap = some (x, s) := by
  obtain ⟨_, _, _, _, hV⟩ := ih
  intro i v cap x s h hs
  obtain ⟨r', n, hr', hn, hsv, hs8, hvf, hcap, hvar⟩ := ChildRead.nested_facts D m (r + 1) i v cap x s h
  have : r' = r := by omega
  subst this
  have hn' : D'.node? i = some n := by rw [hD.node]; exact hn
  have h8 := (var_vf D hN i n hn (readVar_ss D m r' i v s x n hn hvar)).1
  have hhead : u64At m' v = s := by rw [hsv]; exact u64At_same (sb_sub hs (Nat.le_refl v) (by omega))
  have hvar' := hV _ _ _ _ hvar (by simp [hn]; omega) hs
  rw [readNested, hn']
  simp only [Option.bind_some, bind, pure, hhead]
  rw [if_pos ⟨hs8, hvf, hcap⟩, hvar']
  rfl

theorem seq_step (r : Nat) (ih : ReadFrame D D' m m' r) :
    ∀ e a cap cnt vs, readNestedSeq D m (r + 1) e a cap cnt = some vs → SameBytes m m' a (walkFrom m cnt a - a) →
      readNestedSeq D' m' (r + 1) e a cap cnt = some vs ∧ walkFrom m' cnt a = walkFrom m cnt a := by
  obtain ⟨_, _, hNe, _, _⟩ := ih
  intro e a cap cnt vs h hs
  induction cnt generalizing a cap vs with
  | zero => rw [readNestedSeq_zero] at h ⊢; exact ⟨h, rfl⟩
  | succ cnt ihC =>
  rw [readNestedSeq_succ] at h ⊢
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
  obtain ⟨⟨x, s⟩, hx, rest, hrest, rfl⟩ := h
  obtain ⟨r', n0, _, hn0, hsv, _, _, _, hvar⟩ := ChildRead.nested_facts D m r e a cap x s hx
  have h8 := (var_vf D hN e n0 hn0 (readVar_ss D m r' e a s x n0 hn0 hvar)).1
  have hw : walkFrom m (cnt + 1) a = walkFrom m cnt (a + s) := by rw [hsv]; rfl
  have hge := ChildFields.walk_ge m cnt (a + s)
  rw [hw] at hs
  have hs1 : SameBytes m m' a s := sb_sub hs (Nat.le_refl a) (by omega)
  have hs2 : SameBytes m m' (a + s) (walkFrom m cnt (a + s) - (a + s)) := sb_sub hs (by omega) (by omega)
  obtain ⟨h1, h2⟩ := ihC (a + s) (cap - s) rest hrest hs2
  have hhead : u64At m' a = s := by rw [hsv]; exact u64At_same (sb_sub hs1 (Nat.le_refl a) (by omega))
  refine ⟨⟨(x, s), hNe _ _ _ _ _ hx hs1, rest, h1, rfl⟩, ?_⟩
  show walkFrom m' cnt (a + u64At m' a) = walkFrom m (cnt + 1) a
  rw [hhead, h2, hw]

theorem var_step (hne : D.NoEmptyVector) (r : Nat) (ih : ReadFrame D D' m m' r) :
    ∀ i v s x, readVar D m (r + 1) i v s = some x → ((D.node? i).getD default).valueFixed ≤ s →
      SameBytes m m' v s → readVar D' m' (r + 1) i v s = some x := by
  obtain ⟨hF, hP, _, _, _⟩ := ih
  intro i v s x h hvf hs
  cases hn : D.node? i with
  | none => rw [readVar, hn] at h; cases h
  | some n =>
  have hn' : D'.node? i = some n := by rw [hD.node]; exact hn
  simp only [hn, Option.getD_some] at hvf
  have hss0 : n.sszSize = 0 := readVar_ss D m (r + 1) i v s x n hn h
  rw [readVar, hn] at h
  rw [readVar, hn']
  simp only [Option.bind_some, bind, pure] at h ⊢
  rw [if_neg (show ¬(n.sszSize ≠ 0) by omega)] at h ⊢
  split at h
  · rename_i hk9
    rw [if_pos hk9]
    simp only [fieldsOf_same hD, hD.node]
    simp only [Option.bind_eq_some_iff] at h ⊢
    obtain ⟨fs, hfs, parts, hparts, caps, hcaps, vs, hvs, hval⟩ := h
    have hcb := ChildSlot.partCapacities_bound _ _ _ _ hcaps
    refine ⟨fs, hfs, parts, ?_, caps, hcaps, vs, ?_, hval⟩
    · rw [← hparts]
      apply filterMapM_congr
      intro ⟨k, f⟩ hkf
      obtain ⟨hkl, rfl⟩ := zip_range_mem fs k f hkf
      obtain ⟨y, hy⟩ := mapM_some_mem _ _ _ hvs _ hkf
      dsimp only at hy ⊢
      cases hc : D.node? fs[k].node with
      | none => rfl
      | some c =>
      rw [hc, Option.bind_some] at hy
      simp only [Option.bind_some]
      by_cases hc0 : c.sszSize = 0
      · rw [if_neg (show ¬(c.sszSize ≠ 0) by omega)] at hy
        simp only [Option.bind_eq_some_iff] at hy
        obtain ⟨z, _, hy⟩ := hy
        rcases z with ⟨j, off, cnt, cap⟩
        dsimp only at hy
        obtain ⟨_, hkind⟩ := ChildFields.part_kind D m r _ _ _ _ y c hc hy
        obtain ⟨hm16, _⟩ := var_node D hN hne _ c hc hc0 hkind
        have := (container_field D hN i n hn hk9 fs hfs k hkl c hc).2.1 hss0
        have hb : SameBytes m m' (v + fs[k].memOffset) 16 := sb_sub hs (by omega) (by omega)
        rw [if_pos hc0, if_pos hc0]
        have e1 : partOffset m' (v + fs[k].memOffset) = partOffset m (v + fs[k].memOffset) :=
          u64At_same (sb_sub hb (Nat.le_refl _) (by omega))
        have e2 : partCount m' (v + fs[k].memOffset) = partCount m (v + fs[k].memOffset) :=
          u64_in hb 8 (by omega)
        rw [e1, e2]
      · rw [if_neg hc0, if_neg hc0]
    · refine mapM_frame _ _ _ (fun kf hkf y hy => ?_) _ hvs
      obtain ⟨k, f⟩ := kf
      obtain ⟨hkl, rfl⟩ := zip_range_mem fs k f hkf
      dsimp only at hy ⊢
      simp only [Option.bind_eq_some_iff] at hy ⊢
      obtain ⟨c, hc, hy⟩ := hy
      refine ⟨c, hc, ?_⟩
      have hcf := (container_field D hN i n hn hk9 fs hfs k hkl c hc).2.1 hss0
      split at hy
      · rename_i hc0
        rw [if_pos hc0]
        refine hF _ _ _ hy ?_
        rw [msz_of hc]
        exact sb_sub hs (by omega) (by omega)
      · rename_i hc0
        rw [if_neg hc0]
        simp only [Option.bind_eq_some_iff] at hy ⊢
        obtain ⟨z, hz, hy⟩ := hy
        refine ⟨z, hz, ?_⟩
        rcases z with ⟨j, off, cnt, cap⟩
        dsimp only at hy ⊢
        have hzc := hcb _ (List.mem_of_find?_eq_some hz)
        dsimp only at hzc
        have hu := ChildRead.part_used D m r _ _ _ _ _ hy
        exact (hP _ _ _ _ _ hy (sb_sub hs (by omega) (by omega))).1
  · rename_i hk9
    rw [if_neg hk9]
    have h24 := (var_vf D hN i n hn hss0).2 hk9
    split at h
    · rename_i hc
      have hp1 : partOffset m' (v + 8) = partOffset m (v + 8) := u64_in hs 8 (by omega)
      have hp2 : partCount m' (v + 8) = partCount m (v + 8) := by
        show u64At m' (v + 8 + 8) = u64At m (v + 8 + 8)
        rw [show v + 8 + 8 = v + 16 by omega]
        exact u64_in hs 16 (by omega)
      rw [hp1, hp2, if_pos hc]
      have hu := ChildRead.part_used D m r _ _ _ _ _ h
      exact (hP _ _ _ _ _ h (sb_sub hs (by omega) (by omega))).1
    · cases h

theorem readFrame_all (hne : D.NoEmptyVector) : ∀ r, ReadFrame D D' m m' r := by
  intro r
  induction r with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i p v h; simp [readFixed] at h
    · intro i a cap cnt v h; simp [readPart] at h
    · intro i v cap x s h; simp [readNested] at h
    · intro e a cap cnt vs h; simp [readNestedSeq] at h
    · intro i v s x h; simp [readVar] at h
  | succ r ih =>
    exact ⟨fixed_step hD hN r ih, part_step hD hN r ih, nested_step hD hN r ih, seq_step hD hN r ih,
      var_step hD hN hne r ih⟩

end Readers

end Ssz.Proofs.Reference.Frame
