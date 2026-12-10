import SszProofs.Reference.DecodeEntry2

/-!
How far `cursor.next` moves: an accepted call adds at most 32 bytes of value for each
encoding byte it reads, plus the 24-byte fixed part of a nested value that is not a
container (`Grow`, `grow_all`). So the size the measure pass of `DE_TOP` gives is at most
`24 + 32 × count` for an encoding of `count < 2^32` bytes (`top_size_lt`): below 2^38,
so `cursor.next − v` and the measured size do not wrap.

Builder facts used:
- `info_memv`: a variable-size type has `mem ≤ 16`;
- `var_vf19`: a variable-size container has `value_fixed ≤ 19 × w`, `w` the width of its
  fixed part in the encoding (`Σ fw`, at least 4).
-/
namespace Ssz.Proofs.Reference.DecodeEntry2

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeWalk
  Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeStores Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeBounds2 Ssz.Proofs.Reference.ChildBuild

variable {D : Descriptor} {m : Memory} {e pos0 : Nat}

/-! ## Builder -/

theorem info_memv (D : Descriptor) (g i : Nat) (x : Builder.Info) (h : Builder.info D g i = some x)
    (h0 : x.ssz = 0) : x.mem ≤ 16 := by
  cases g with
  | zero => simp [Builder.info] at h
  | succ g =>
  cases hn : D.node? i with
  | none => rw [Builder.info, hn] at h; cases h
  | some n =>
  rw [info_succ D _ i n hn] at h
  by_cases k1 : n.kind = kindBoolean
  · rw [if_pos k1] at h; cases h; simp [Builder.finish] at h0
  rw [if_neg k1] at h
  by_cases k2 : n.kind = kindUint
  · rw [if_pos k2] at h
    split at h
    · cases h; simp only [Builder.finish] at h0 ⊢; omega
    · cases h
  rw [if_neg k2] at h
  by_cases k3 : n.kind = kindByteVector
  · rw [if_pos k3] at h; cases h; simp only [Builder.finish] at h0 ⊢; omega
  rw [if_neg k3] at h
  by_cases k4 : n.kind = kindByteList
  · rw [if_pos k4] at h; cases h; simp [Builder.finish]
  rw [if_neg k4] at h
  by_cases k5 : n.kind = kindBitVector
  · rw [if_pos k5] at h; cases h; simp only [Builder.finish] at h0 ⊢; omega
  rw [if_neg k5] at h
  by_cases k6 : n.kind = kindBitList
  · rw [if_pos k6] at h; cases h; simp [Builder.finish]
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
    split at h
    · rename_i hv
      cases h
      simp only [Builder.finish] at h0 ⊢
      have hl : n.length = 0 := by
        rcases Nat.mul_eq_zero.mp h0 with h | h
        · exact h
        · exact absurd h hv.2
      rw [hl, Nat.zero_mul]; omega
    · cases h; simp [Builder.finish]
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
    by_cases hvar : infos.any (fun f => f.ssz = 0) = true
    · simp only [hvar, if_true] at h
      generalize Builder.containerFields true infos = cf at h
      obtain ⟨recs, at_, sz, lg⟩ := cf
      simp only at h
      cases h; simp [Builder.finish]
    · have hall : ∀ f ∈ infos, Al8 f.align ∧ f.ssz ≠ 0 ∧ f.mem ≤ 8 * f.ssz := by
        intro f hf
        obtain ⟨hl, hget⟩ := MerkleBase.option_mapM_spec _ _ infos hinf
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        have := info_mem8 D _ _ _ (hget k (by omega) hk)
        have hne : infos[k].ssz ≠ 0 := by
          intro h0; apply hvar; rw [List.any_eq_true]; exact ⟨infos[k], List.getElem_mem _, by simp [h0]⟩
        exact ⟨this.1, hne, this.2 hne⟩
      have hfold := cf_mem8 infos ([], 0, 0, 1) hall (by simp) (by simp [Al8])
      have hvar' : (infos.any fun f => decide (f.ssz = 0)) = false := by simpa using hvar
      rw [hvar'] at h
      simp only [Bool.false_eq_true, if_false] at h
      rw [show Builder.containerFields false infos = infos.foldl cfStep ([], 0, 0, 1) from rfl] at h
      generalize infos.foldl cfStep ([], 0, 0, 1) = cf at h hfold
      obtain ⟨recs, at_, sz, lg⟩ := cf
      simp only at h hfold
      cases h
      simp only [Builder.finish] at h0 ⊢
      have h1 := hfold.1
      rw [h0] at h1
      have ha : at_ = 0 := by omega
      subst ha
      unfold Builder.roundUp
      rcases hfold.2 with h | h | h | h <;> rw [h] <;> omega
  · rw [if_neg k9] at h; cases h

/-- The field loop of a variable-size container keeps `at ≤ 8 + 15 × sszAt`. -/
theorem cf_vf : ∀ (infos : List Builder.Info) (acc : List (Nat × Nat × Nat) × Nat × Nat × Nat),
    (∀ f ∈ infos, Al8 f.align ∧ (f.ssz ≠ 0 → f.mem ≤ 8 * f.ssz) ∧ (f.ssz = 0 → f.mem ≤ 16)) →
    acc.2.1 ≤ 8 + 15 * acc.2.2.1 →
    (infos.foldl cfStep acc).2.1 ≤ 8 + 15 * (infos.foldl cfStep acc).2.2.1
  | [], _, _, h => h
  | f :: rest, ⟨recs, at_, sz, lg⟩, hf, h1 => by
    obtain ⟨fa, fm, fv⟩ := hf f (by simp)
    simp only [List.foldl_cons]
    apply cf_vf rest _ (fun g hg => hf g (by simp [hg]))
    simp only [cfStep]
    simp only at h1
    have hr : Builder.roundUp at_ f.align ≤ at_ + 7 := by
      unfold Builder.roundUp; rcases fa with h | h | h | h <;> rw [h] <;> omega
    by_cases h0 : f.ssz = 0
    · rw [if_pos h0]; have := fv h0; omega
    · rw [if_neg h0]; have := fm h0; omega

theorem wsum_cons (f : Builder.Info) (l : List Builder.Info) :
    EncodeComposes.wsum (f :: l) = EncodeComposes.headOf f.ssz + EncodeComposes.wsum l := by
  simp [EncodeComposes.wsum]

theorem wsum_ge4 : ∀ (l : List Builder.Info), (∃ f ∈ l, f.ssz = 0) → 4 ≤ EncodeComposes.wsum l
  | [], ⟨_, h, _⟩ => by simp at h
  | f :: rest, ⟨g, hg, h0⟩ => by
    rw [wsum_cons]
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp [EncodeComposes.headOf, h0]
    · have := wsum_ge4 rest ⟨g, hg, h0⟩; omega

theorem wsum_pos : ∀ (l : List Builder.Info), l ≠ [] → 1 ≤ EncodeComposes.wsum l
  | [], h => absurd rfl h
  | f :: rest, _ => by
    rw [wsum_cons]
    have : 1 ≤ EncodeComposes.headOf f.ssz := by unfold EncodeComposes.headOf; split <;> omega
    omega

theorem wsum_eq (hN : MerkleSeq.AllValid D) : ∀ (fs : List TypeField) (infos : List Builder.Info),
    fs.mapM (fun f => Builder.info D D.nodesCount f.node) = some infos → (∀ f ∈ fs, f.node < D.nodesCount) →
    EncodeComposes.wsum infos = (fs.map (EncodeComposes.fw D)).sum
  | [], infos, h, _ => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; simp [EncodeComposes.wsum]
  | f :: rest, infos, h, hl => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_some _ _ _ _ h
    rw [wsum_cons, wsum_eq hN rest bs hbs (fun g hg => hl g (by simp [hg]))]
    have hc := node_of_lt (hl f (by simp))
    have := (child_info D hN _ _ b hc hb).1
    simp only [List.map_cons, List.sum_cons, EncodeComposes.fw]
    rw [this]

/-- A variable-size container has `value_fixed ≤ 19 × Σ fw` over its fields. -/
theorem var_vf19 (hN : MerkleSeq.AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindContainer) (hs : n.sszSize = 0) (fs : List TypeField) (hfs : D.fieldsOf n = some fs) :
    n.valueFixed ≤ 19 * (fs.map (EncodeComposes.fw D)).sum := by
  obtain ⟨n', x, hn', hx, hs', _, _, hvf, _, _, _, hcont, _, _, _⟩ := hN i (MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  obtain ⟨_, fs', hfs', hlt, _⟩ := hcont hk
  rw [hfs] at hfs'; cases hfs'
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn] at hx'
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kind_ne_basic (Or.inr (Or.inr hk))
  have k7 : ¬(n.kind = kindVector ∨ n.kind = kindList) := by rw [hk]; decide
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_neg k7, if_pos hk] at hx'
  simp only [hfs, bind, Option.bind_some] at hx'
  split at hx'; · cases hx'
  rename_i hne
  cases hinf : fs.mapM (fun f => Builder.info D D.nodesCount f.node) with
  | none => simp [hinf] at hx'
  | some infos =>
  simp only [hinf, Option.bind_some, pure] at hx'
  have hws := wsum_eq hN fs infos hinf (fun f hf => (hlt f hf).2)
  obtain ⟨hil, hget⟩ := MerkleBase.option_mapM_spec _ _ infos hinf
  have hih : ∀ f ∈ infos, Al8 f.align ∧ (f.ssz ≠ 0 → f.mem ≤ 8 * f.ssz) ∧ (f.ssz = 0 → f.mem ≤ 16) := by
    intro f hf
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hf
    have hy := hget k (by omega) hk'
    exact ⟨(info_mem8 D _ _ _ hy).1, (info_mem8 D _ _ _ hy).2, info_memv D _ _ _ hy⟩
  have htot := EncodeComposes.cf_total infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1)
  have hvfold := cf_vf infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1) hih
    (by dsimp only; split <;> omega)
  rw [← containerFields_eq] at htot hvfold
  generalize Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at hx' htot hvfold
  obtain ⟨recs, at_, sz, lg⟩ := cf
  simp only [Nat.zero_add] at htot hvfold
  have hne' : infos ≠ [] := by
    intro h0
    apply hne
    cases fs with
    | nil => rfl
    | cons f rest => rw [h0] at hil; simp at hil
  split at hx'
  · rename_i hvar
    cases hx'
    simp only [Builder.finish, Option.getD_some] at hvf
    have h4 := wsum_ge4 infos (by
      obtain ⟨f, hf, h0⟩ := List.any_eq_true.mp hvar; exact ⟨f, hf, by simpa using h0⟩)
    rw [hvf, ← hws]
    unfold Builder.roundUp
    omega
  · cases hx'
    simp only [Builder.finish] at hs'
    have := wsum_pos infos hne'
    omega

/-! ## Loops -/

theorem foldlM_grow {α : Type} (P : DState → Prop) (g : DState → α → Except Nat DState) (c : Nat) :
    ∀ (l : List α) (st st' : DState), P st →
      (∀ s x, x ∈ l → P s → ∀ s', g s x = .ok s' →
        P s' ∧ s.pos ≤ s'.pos ∧ s'.next + 32 * s.pos ≤ s.next + c + 32 * s'.pos) →
      l.foldlM g st = .ok st' → P st' ∧ st.pos ≤ st'.pos ∧ st'.next + 32 * st.pos ≤ st.next + c * l.length + 32 * st'.pos
  | [], st, st', hP, _, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp [hP]
  | x :: rest, st, st', hP, hs, h => by
    simp only [List.foldlM_cons] at h
    cases hg : g st x with
    | error c' => rw [hg] at h; simp [bind, Except.bind] at h
    | ok s1 =>
      rw [hg] at h
      obtain ⟨h1, h2, h3⟩ := hs st x (by simp) hP s1 hg
      obtain ⟨h4, h5, h6⟩ := foldlM_grow P g c rest s1 st' h1 (fun s y hy hs' => hs s y (by simp [hy]) hs') h
      refine ⟨h4, by omega, ?_⟩
      have : c * (x :: rest).length = c * rest.length + c := by simp [Nat.mul_succ]
      omega

theorem foldlM_exact {α : Type} (P : DState → Prop) (g : DState → α → Except Nat DState) (w : α → Nat) :
    ∀ (l : List α) (st st' : DState), P st →
      (∀ s x, x ∈ l → P s → ∀ s', g s x = .ok s' → P s' ∧ s'.next = s.next ∧ s'.pos = s.pos + w x) →
      l.foldlM g st = .ok st' → P st' ∧ st'.next = st.next ∧ st'.pos = st.pos + (l.map w).sum
  | [], st, st', hP, _, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp [hP]
  | x :: rest, st, st', hP, hs, h => by
    simp only [List.foldlM_cons] at h
    cases hg : g st x with
    | error c' => rw [hg] at h; simp [bind, Except.bind] at h
    | ok s1 =>
      rw [hg] at h
      obtain ⟨h1, h2, h3⟩ := hs st x (by simp) hP s1 hg
      obtain ⟨h4, h5, h6⟩ := foldlM_exact P g w rest s1 st' h1 (fun s y hy hs' => hs s y (by simp [hy]) hs') h
      refine ⟨h4, by rw [h5, h2], ?_⟩
      simp only [List.map_cons, List.sum_cons]
      omega

theorem sum_map_const (w : Nat) : ∀ (l : List Nat), (l.map fun _ => w).sum = l.length * w
  | [] => by simp
  | _ :: rest => by simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_const w rest, Nat.succ_mul]; omega

/-! ## Calls -/

/-- An accepted call of a fixed-size node leaves `cursor.next` and reads `ssz_size` bytes. -/
theorem fixed_acc (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (F i : Nat) (s : SlotRef) (scope : Nat)
    (st st' : DState) (h : CallOk D e pos0 F i s scope st) (hs : (nodeRec D i).sszSize ≠ 0)
    (hw : decWalk D m e F i s scope st = .ok st') :
    st'.next = st.next ∧ st'.pos = st.pos + (nodeRec D i).sszSize := by
  obtain ⟨⟨⟨hi, hform, ⟨dd, hdd, hwd⟩, hpe, _⟩, hp0, _, _, _⟩, hF⟩ := h
  have hres := walkOk_all (m := m) (show pos0 ≤ e by omega) hN hE F i s scope (st.pos - pos0) D.fuel st dd hi hF
    hform hdd hwd (by omega) (by omega)
  rw [hw] at hres
  have hfix := desc_fixed D hN D.fuel i dd hdd hwd
  rw [show szOf (nodeRec D i).sszSize = some (nodeRec D i).sszSize by simp [szOf, hs]] at hfix
  have hpl := form_place hform hs
  cases hv : V010.deser dd (dat m pos0 e) (st.pos - pos0) scope with
  | error c => rw [hv] at hres; cases hres
  | ok vp =>
    obtain ⟨val, rel'⟩ := vp
    rw [hv] at hres
    obtain ⟨_, h1, hp1, _, haft⟩ := hres
    cases h1
    have hc := consumes dd _ hfix _ _ _ _ _ hv
    unfold After at haft
    rw [if_pos hpl, if_pos hs] at haft
    exact ⟨haft.1, by omega⟩

/-- The growth of `cursor.next` of an accepted call: in place, 32 bytes per byte read;
nested or top, from the value start, plus 24 for a type that is not a container. -/
def Grow (D : Descriptor) (i : Nat) (s : SlotRef) (st st' : DState) : Prop :=
  st.pos ≤ st'.pos ∧
    (if s.form = formPlace then st'.next + 32 * st.pos ≤ st.next + 32 * st'.pos
      else st'.next + 32 * st.pos ≤ s.p + (if (nodeRec D i).kind = kindContainer then 0 else 24) + 32 * st'.pos)

/-- `Grow` for every accepted call at fuel `F` meeting `CallOk`. -/
def GrowAt (D : Descriptor) (m : Memory) (e pos0 F : Nat) : Prop :=
  ∀ j s sc st st', CallOk D e pos0 F j s sc st → decWalk D m e F j s sc st = .ok st' → Grow D j s st st'

theorem finish_inv (s : SlotRef) (r : Except Nat DState) (st' : DState) (h : decFinish s r = .ok st') :
    ∃ st'', r = .ok st'' ∧ st'.pos = st''.pos ∧ st'.next = st''.next := by
  cases r with
  | error c => cases h
  | ok st'' =>
    rw [finish_ok] at h
    simp only [Except.ok.injEq] at h
    refine ⟨st'', rfl, ?_, ?_⟩ <;> (subst h; split <;> rfl)

theorem byteAt_lt (m : Memory) (p : Nat) : (byteAt m p).toNat < 256 := (byteAt m p).toNat_lt

/-- Label 30 for a variable-size node (`decPart`). -/
theorem part_grow (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (hi : i < D.nodesCount) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hs : (nodeRec D i).sszSize = 0) (F : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1)
    (hFc : (nodeRec D i).kind = kindContainer → 2 * (D.nodesCount - i) ≤ F)
    (hG : GrowAt D m e pos0 F) (r b scope : Nat) (hsc : scope < 2 ^ 64) (st st'' : DState)
    (hI : pos0 ≤ st.pos ∧ st.pos ≤ e)
    (h : decPart D m (decWalk D m e F) i (nodeRec D i) r b scope e st = .ok st'') :
    st.pos ≤ st''.pos ∧ st''.next + 32 * st.pos ≤ st.next + 32 * st''.pos := by
  have hn := node_of_lt hi
  unfold decPart at h
  by_cases k1 : (nodeRec D i).kind = kindContainer
  · simp only [if_pos k1] at h
    have hcall : CallOk D e pos0 F i ⟨st.next, st.next, formNested⟩ scope st :=
      ⟨⟨⟨hi, Or.inr ⟨hs, Or.inl rfl⟩, hwf, hI.2, fun h => absurd h (show ¬formNested = formPlace by decide)⟩,
        hI.1, hb.1, hb.2, Or.inl hsc⟩, by
        show 2 * (D.nodesCount - i) + (if formNested = formPlace then 1 else 0) ≤ F
        rw [if_neg (by decide)]; have := hFc k1; omega⟩
    cases hw : decWalk D m e F i ⟨st.next, st.next, formNested⟩ scope st with
    | error c => rw [hw] at h; cases h
    | ok st1 =>
      rw [hw] at h
      simp only [Except.ok.injEq] at h
      subst h
      obtain ⟨g1, g2⟩ := hG _ _ _ _ _ hcall hw
      rw [if_neg (show ¬formNested = formPlace by decide), if_pos k1] at g2
      simp only [DState.store]
      exact ⟨g1, by simpa using g2⟩
  simp only [if_neg k1] at h
  by_cases k2 : (nodeRec D i).kind = kindByteList
  · simp only [if_pos k2] at h
    split at h; · cases h
    split at h; · cases h
    simp only [Except.ok.injEq] at h
    subst h
    simp only [DState.store]
    unfold roundUp8
    omega
  simp only [if_neg k2] at h
  by_cases k3 : (nodeRec D i).kind = kindBitList
  · simp only [if_pos k3] at h
    unfold decBitList at h
    split at h; · cases h
    split at h; · cases h
    rename_i _ hs0
    dsimp only at h
    split at h
    · split at h <;> cases h
    rename_i hlast
    split at h; · cases h
    simp only [Except.ok.injEq] at h
    subst h
    have hd : Nat.log2 (byteAt m (st.pos + scope - 1)).toNat < 8 :=
      (Nat.log2_lt hlast).mpr (byteAt_lt m _)
    have hpos : ∀ (x : DState), x.pos = x.pos := fun _ => rfl
    split
    · simp only [DState.store]; unfold roundUp8; omega
    · simp only [DState.store]; unfold roundUp8; omega
  simp only [if_neg k3] at h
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
  unfold decElems at h
  dsimp only at h
  by_cases hes : (nodeRec D (nodeRec D i).element).sszSize ≠ 0
  · simp only [if_pos hes] at h
    by_cases h0 : scope = 0
    · simp only [if_pos h0, Except.ok.injEq] at h; subst h; simp only [DState.store]; omega
    simp only [if_neg h0] at h
    by_cases h1 : scope % (nodeRec D (nodeRec D i).element).sszSize ≠ 0
    · simp only [if_pos h1] at h; cases h
    simp only [if_neg h1] at h
    by_cases h2 : (nodeRec D i).length < scope / (nodeRec D (nodeRec D i).element).sszSize
    · simp only [if_pos h2] at h; cases h
    simp only [if_neg h2] at h
    unfold decFixedEntries at h
    have hm := mul_le D hN _ _ (node_of_lt hel) hes scope
    have hdiv : (nodeRec D (nodeRec D i).element).sszSize * (scope / (nodeRec D (nodeRec D i).element).sszSize) =
        scope := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega))
    obtain ⟨_, hx1, hx2⟩ := foldlM_exact (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e) _
      (fun _ => (nodeRec D (nodeRec D i).element).sszSize) _ _ st''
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
        exact ⟨⟨a1, a2⟩, f1, f2⟩) h
    rw [sum_map_const] at hx2
    simp only [List.length_range, DState.store] at hx1 hx2
    rw [hx1]
    rw [Nat.mul_comm] at hdiv
    have hr := hm.2
    constructor <;> omega
  · simp only [if_neg hes] at h
    have hes' : (nodeRec D (nodeRec D i).element).sszSize = 0 := by omega
    by_cases h0 : (nodeRec D i).kind ≠ kindVector ∧ scope = 0
    · simp only [if_pos h0, Except.ok.injEq] at h; subst h; simp only [DState.store]; omega
    simp only [if_neg h0] at h
    unfold decVarEntries at h
    dsimp only at h
    split at h; · cases h
    rename_i count heq
    split at h; · cases h
    have hb4 : st.pos + 4 * count ≤ e := by
      revert heq
      repeat' split
      all_goals intro h
      all_goals (try simp only [reduceCtorEq] at h)
      all_goals (simp only [Except.ok.injEq] at h; subst h; omega)
    unfold decNestedEntries at h
    obtain ⟨_, hy1, hy2⟩ := foldlM_grow (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e) _ 24 _ _ st''
      ⟨by simp only [DState.store]; omega, by simp only [DState.store]; omega⟩ (by
        intro s' k _ hP s2 hw2
        have hsc' : (if k + 1 < count then u32At m (st.pos + 4 * (k + 1)) else scope) -
            u32At m (st.pos + 4 * k) < 2 ^ 64 := by
          have := u32_lt m (st.pos + 4 * (k + 1)); split <;> omega
        have hcall : CallOk D e pos0 F (nodeRec D i).element ⟨s'.next, s'.next, formNested⟩
            ((if k + 1 < count then u32At m (st.pos + 4 * (k + 1)) else scope) - u32At m (st.pos + 4 * k)) s' :=
          ⟨⟨entry_elem_nested D hN e i _ hn hk ⟨dd, hdd, hw⟩ hes' s' hP.2, hP.1, hb.1, hb.2, Or.inl hsc'⟩, by
            show 2 * (D.nodesCount - (nodeRec D i).element) + (if formNested = formPlace then 1 else 0) ≤ F
            rw [if_neg (by decide)]; omega⟩
        obtain ⟨a1, a2⟩ := acc_pos hN hE _ _ _ _ _ _ hcall hw2
        obtain ⟨g1, g2⟩ := hG _ _ _ _ _ hcall hw2
        rw [if_neg (show ¬formNested = formPlace by decide)] at g2
        refine ⟨⟨a1, a2⟩, g1, ?_⟩
        dsimp only at g2
        split at g2 <;> omega) h
    simp only [List.length_range, DState.store] at hy1 hy2
    constructor <;> omega

/-- Label 40 for a variable-size container whose `cursor.next` is past its fixed part. -/
theorem fields_grow (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hb : e - pos0 < 2 ^ 57 ∧ e ≤ 2 ^ 56)
    (i : Nat) (hi : i < D.nodesCount) (hwf : ∃ dd, D.descOf i = some dd ∧ dd.wellFormed = .ok ())
    (hk : (nodeRec D i).kind = kindContainer) (hs : (nodeRec D i).sszSize = 0) (F : Nat)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (hG : GrowAt D m e pos0 F) (v scope : Nat) (hsc : scope < 2 ^ 64)
    (st st'' : DState) (hI : pos0 ≤ st.pos ∧ st.pos ≤ e) (hvf : v + (nodeRec D i).valueFixed ≤ st.next)
    (h : decFields D m (decWalk D m e F) (nodeRec D i) v scope e st = .ok st'') :
    st.pos ≤ st''.pos ∧ st''.next + 32 * st.pos + (nodeRec D i).valueFixed ≤ st.next + 32 * st''.pos ∧
      v + (nodeRec D i).valueFixed ≤ st''.next := by
  have hn := node_of_lt hi
  obtain ⟨fs, hfs, _, hrec, _, _⟩ := EncodeComposes.container_facts D hN i _ hn hk
  have hfr := EncodeComposes.fieldRecs_eq D _ fs hfs
  have hff : ∀ f ∈ fs, i < f.node ∧ f.node < D.nodesCount ∧
      (fieldVariable f = true ↔ (nodeRec D f.node).sszSize = 0) := by
    intro f hf
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨cn, hcn, hlt, hfv, _⟩ := hrec k hk'
    rw [EncodeComposes.nodeRec_of hcn, hfv]
    exact ⟨hlt, MerkleReaders.node_lt hcn, by simp⟩
  have hv19 := var_vf19 hN i _ hn hk hs fs hfs
  unfold decFields at h
  dsimp only at h
  rw [hfr] at h
  cases hst1 : decFixedPass D (decWalk D m e F) v e fs st with
  | error c' => rw [hst1] at h; cases h
  | ok st1 =>
  rw [hst1] at h
  dsimp only at h
  unfold decFixedPass at hst1
  obtain ⟨hP1, hn1, hp1⟩ := foldlM_exact (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e) _ (EncodeComposes.fw D) fs st st1
    ⟨hI.1, hI.2⟩ (by
      intro s' f hf hP s2 hw2
      obtain ⟨hlt, hlt2, hfv⟩ := hff f hf
      by_cases hv : fieldVariable f = true
      · simp only [hv, if_true] at hw2
        split at hw2
        · cases hw2
        · simp only [Except.ok.injEq] at hw2
          subst hw2
          have h0 := hfv.mp hv
          refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, rfl, ?_⟩
          simp [EncodeComposes.fw, EncodeComposes.headOf, h0]
      · have hv' : fieldVariable f = false := by simpa using hv
        simp only [hv', Bool.false_eq_true, if_false] at hw2
        have hfx : (nodeRec D f.node).sszSize ≠ 0 := fun h0 => hv (hfv.mpr h0)
        have hcall : CallOk D e pos0 F f.node ⟨v + f.memOffset, v, formPlace⟩ (nodeRec D f.node).sszSize s' :=
          ⟨⟨entry_field_fixed D e i _ hn hk hwf hN fs hfs f hf hfx v s' hP.2, hP.1, hb.1, hb.2, Or.inr rfl⟩, by
            show 2 * (D.nodesCount - f.node) + (if formPlace = formPlace then 1 else 0) ≤ F
            rw [if_pos rfl]; omega⟩
        obtain ⟨a1, a2⟩ := acc_pos hN hE _ _ _ _ _ _ hcall hw2
        obtain ⟨f1, f2⟩ := fixed_acc hN hE _ _ _ _ _ _ hcall hfx hw2
        refine ⟨⟨a1, a2⟩, f1, ?_⟩
        rw [f2]; simp [EncodeComposes.fw, EncodeComposes.headOf, hfx]) hst1
  cases hfl : fs.filter fieldVariable with
  | nil =>
    rw [hfl] at h
    dsimp only at h
    split at h; · cases h
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨by omega, by omega, by omega⟩
  | cons f0 rest =>
    rw [hfl] at h
    dsimp only at h
    split at h; · cases h
    cases hcs : checkSpans (varSpans m st.pos scope (f0 :: rest)) with
    | error c' => rw [hcs] at h; cases h
    | ok u =>
    rw [hcs] at h
    dsimp only at h
    unfold decBodies at h
    obtain ⟨hz0, hz1, hz2⟩ := foldlM_grow (fun s' => pos0 ≤ s'.pos ∧ s'.pos ≤ e ∧ v + (nodeRec D i).valueFixed ≤ s'.next)
      _ 0 _ st1 st'' ⟨hP1.1, hP1.2, by omega⟩ (by
        intro s' x hx hP s2 hw2
        obtain ⟨f, start, stop⟩ := x
        obtain ⟨h1, h2⟩ := varSpans_mem m st.pos scope _ _ hx
        have h1' : f ∈ fs.filter fieldVariable := by rw [hfl]; exact h1
        have h1'' := List.mem_filter.mp h1'
        obtain ⟨hlt, hlt2, hfv'⟩ := hff f h1''.1
        have hvar : (nodeRec D f.node).sszSize = 0 := hfv'.mp h1''.2
        have hspan : stop - start < 2 ^ 64 := by
          rcases h2 with h2 | h2 <;> (dsimp only at h2; omega)
        have hcall : CallOk D e pos0 F f.node ⟨v + f.memOffset, v, formPlace⟩ (stop - start) s' :=
          ⟨⟨entry_field_var D hN hE e i _ hn hk hwf fs hfs f h1''.1 hvar v s' hP.2.1 hP.2.2, hP.1, hb.1, hb.2,
            Or.inl hspan⟩, by
            show 2 * (D.nodesCount - f.node) + (if formPlace = formPlace then 1 else 0) ≤ F
            rw [if_pos rfl]; omega⟩
        obtain ⟨a1, a2⟩ := acc_pos hN hE _ _ _ _ _ _ hcall hw2
        obtain ⟨g1, g2⟩ := hG _ _ _ _ _ hcall hw2
        rw [if_pos rfl] at g2
        have g3 := next_ge_of_walk D m hN hE e F f.node _ _ s' s2 hcall.1.1 rfl hcall.2 hw2
        exact ⟨⟨a1, a2, by omega⟩, g1, by omega⟩) h
    simp only [Nat.zero_mul, Nat.add_zero] at hz2
    exact ⟨by omega, by omega, hz0.2.2⟩

end Ssz.Proofs.Reference.DecodeEntry2
