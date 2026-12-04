import SszProofs.Reference.EncodeComposesFixed

/-!
Size facts of `EncodeComposes`: the bytes the encode walk appends for a value are
bounded by the memory the value takes.

- Builder: a fixed-size type has `ssz_size ≤ mem_size` (`node_ssz_le`); the fixed part of
  a variable-size container holds its size header and every field's in-place storage
  (`var_vf_low`).
- `caps_total`: the parts of a container lie after its fixed part and inside its size.
- `container_size`: the encoding of a variable-size container plus 7 is at most its size.
-/
namespace Ssz.Proofs.Reference.EncodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.ChildBuild

/-! ## Builder -/

/-- The memory a field takes at least: its in-place storage. -/
def wl (x : Builder.Info) : Nat := if x.ssz = 0 then x.mem else x.ssz

/-- The field loop moves `at` by at least each field's `wl`. -/
theorem cf_low : ∀ (infos : List Builder.Info) (acc : List (Nat × Nat × Nat) × Nat × Nat × Nat),
    (∀ f ∈ infos, 1 ≤ f.align ∧ (f.ssz ≠ 0 → f.ssz ≤ f.mem)) →
    acc.2.1 + (infos.map wl).sum ≤ (infos.foldl cfStep acc).2.1
  | [], _, _ => by simp
  | f :: rest, ⟨recs, at_, sz, lg⟩, hf => by
    obtain ⟨fa, fm⟩ := hf f (by simp)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have ih := cf_low rest (cfStep (recs, at_, sz, lg) f) (fun g hg => hf g (by simp [hg]))
    have hr := roundUp_ge at_ f.align fa
    simp only [cfStep] at ih ⊢
    have hw : wl f = if f.ssz = 0 then f.mem else f.ssz := rfl
    by_cases h0 : f.ssz = 0
    · rw [if_pos h0] at hw; omega
    · have := fm h0; rw [if_neg h0] at hw; omega

theorem wl_ge_headOf (x : Builder.Info) (h : x.ssz ≠ 0 → x.ssz ≤ x.mem) (h0 : x.ssz ≠ 0) : headOf x.ssz ≤ wl x := by
  unfold headOf wl; simp [h0]

/-- A fixed-size type takes at least its SSZ size in memory. -/
theorem info_ssz_le (D : Descriptor) : ∀ g i x, Builder.info D g i = some x → x.ssz ≠ 0 → x.ssz ≤ x.mem := by
  intro g
  induction g with
  | zero => intro i x h; simp [Builder.info] at h
  | succ g ih =>
    intro i x h
    cases hn : D.node? i with
    | none => rw [Builder.info, hn] at h; cases h
    | some n =>
    rw [info_succ D _ i n hn] at h
    by_cases k1 : n.kind = kindBoolean
    · rw [if_pos k1] at h; cases h; simp [Builder.finish]
    rw [if_neg k1] at h
    by_cases k2 : n.kind = kindUint
    · rw [if_pos k2] at h
      split at h
      · cases h; simp [Builder.finish]
      · cases h
    rw [if_neg k2] at h
    by_cases k3 : n.kind = kindByteVector
    · rw [if_pos k3] at h; cases h; simp [Builder.finish]
    rw [if_neg k3] at h
    by_cases k4 : n.kind = kindByteList
    · rw [if_pos k4] at h; cases h; simp [Builder.finish]
    rw [if_neg k4] at h
    by_cases k5 : n.kind = kindBitVector
    · rw [if_pos k5] at h; cases h; simp [Builder.finish]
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
      have hie := ih _ _ he
      split at h
      · rename_i hv
        cases h
        simp only [Builder.finish]
        intro _
        exact Nat.mul_le_mul_left _ (hie hv.2)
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
      have hih : ∀ f ∈ infos, 1 ≤ f.align ∧ (f.ssz ≠ 0 → f.ssz ≤ f.mem) := by
        intro f hf
        obtain ⟨hl, hget⟩ := option_mapM_spec _ _ infos hinf
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        exact ⟨align_pos D _ _ _ (hget k (by omega) hk), ih _ _ (hget k (by omega) hk)⟩
      have hlow := cf_low infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1) hih
      have htot := cf_total infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1)
      obtain ⟨_, _, _, _, _, h5, _⟩ := cf_fold infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1)
        (fun f hf => (hih f hf).1)
      rw [← containerFields_eq] at hlow htot h5
      generalize Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at h hlow htot h5
      obtain ⟨recs, at_, sz, lg⟩ := cf
      simp only [Nat.zero_add] at h hlow htot h5
      split at h
      · cases h; simp [Builder.finish]
      · rename_i hvar
        cases h
        simp only [Builder.finish]
        intro _
        have hall : ∀ f ∈ infos, f.ssz ≠ 0 := by
          intro f hf h0; apply hvar; rw [List.any_eq_true]; exact ⟨f, hf, by simp [h0]⟩
        have hle : wsum infos ≤ (infos.map wl).sum := by
          unfold wsum
          have : ∀ (l : List Builder.Info), (∀ f ∈ l, f.ssz ≠ 0 ∧ (f.ssz ≠ 0 → f.ssz ≤ f.mem)) →
              (l.map fun f => headOf f.ssz).sum ≤ (l.map wl).sum := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons y l ihl =>
              intro hy
              simp only [List.map_cons, List.sum_cons]
              have h1 := wl_ge_headOf y (hy y (by simp)).2 (hy y (by simp)).1
              have h2 := ihl (fun f hf => hy f (by simp [hf]))
              omega
          exact this infos (fun f hf => ⟨hall f hf, (hih f hf).2⟩)
        have hr := roundUp_ge at_ lg (by omega)
        have hv0 : (infos.any fun f => decide (f.ssz = 0)) = false := by simpa using hvar
        rw [hv0] at hlow
        simp only [Bool.false_eq_true, if_false, Nat.zero_add] at hlow
        omega
    · rw [if_neg k9] at h; cases h

/-- A fixed-size node takes at least its SSZ size in memory. -/
theorem node_ssz_le (D : Descriptor) (hN : AllValid D) (j : Nat) (c : TypeNode) (hc : D.node? j = some c)
    (hs : c.sszSize ≠ 0) : c.sszSize ≤ c.memSize := by
  obtain ⟨x, hx, h1, h2, _⟩ := valid_info (hN j (node_lt hc)) hc
  rw [h1, h2]; exact info_ssz_le D _ _ x hx (by rw [← h1]; exact hs)

/-- The memory a field's node takes at least. -/
def wlN (D : Descriptor) (f : TypeField) : Nat :=
  if (nodeRec D f.node).sszSize = 0 then (nodeRec D f.node).memSize else (nodeRec D f.node).sszSize

/-- A container with a variable-size field: its fixed part holds the 8-byte size header and
every field's in-place storage. -/
theorem var_vf_low (D : Descriptor) (hN : AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindContainer) (fs : List TypeField) (hfs : D.fieldsOf n = some fs)
    (hsome : ∃ k, ∃ hk : k < fs.length, (nodeRec D fs[k].node).sszSize = 0) :
    8 + (fs.map (wlN D)).sum ≤ n.valueFixed := by
  obtain ⟨n', x, hn', hx, hs', _, _, hvf, _, _, _, hcont⟩ := hN i (node_lt hn)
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
  cases hinf : fs.mapM (fun f => Builder.info D D.nodesCount f.node) with
  | none => simp [hinf] at hx'
  | some infos =>
  simp only [hinf, Option.bind_some, pure] at hx'
  obtain ⟨hil, hget⟩ := option_mapM_spec _ _ infos hinf
  have hci : ∀ k (h₁ : k < fs.length) (h₂ : k < infos.length),
      (nodeRec D fs[k].node).sszSize = infos[k].ssz ∧ (nodeRec D fs[k].node).memSize = infos[k].mem := by
    intro k h₁ h₂
    have hc : D.node? fs[k].node = some (nodeRec D fs[k].node) := by
      unfold Descriptor.node?; rw [if_pos (hlt _ (List.getElem_mem h₁)).2]; rfl
    have := child_info D hN _ _ _ hc (hget k h₁ h₂)
    exact ⟨this.1, this.2.1⟩
  have hmap : infos.map wl = fs.map (wlN D) := by
    apply List.ext_getElem
    · simp [hil]
    · intro k h₁ h₂
      simp only [List.length_map] at h₁ h₂
      simp only [List.getElem_map, wl, wlN]
      rw [(hci k h₂ h₁).1, (hci k h₂ h₁).2]
  have hih : ∀ f ∈ infos, 1 ≤ f.align ∧ (f.ssz ≠ 0 → f.ssz ≤ f.mem) := by
    intro f hf
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hf
    exact ⟨align_pos D _ _ _ (hget k (by omega) hk'), info_ssz_le D _ _ _ (hget k (by omega) hk')⟩
  have hany : infos.any (fun f => f.ssz = 0) = true := by
    obtain ⟨k, hk', h0⟩ := hsome
    rw [List.any_eq_true]
    exact ⟨infos[k]'(by omega), List.getElem_mem _, by simp [← (hci k hk' (by omega)).1, h0]⟩
  have hlow := cf_low infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1) hih
  rw [← containerFields_eq] at hlow
  generalize Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at hx' hlow
  obtain ⟨recs, at_, sz, lg⟩ := cf
  rw [hany] at hlow
  simp only [if_true] at hlow
  have hany' : (infos.any fun f => decide (f.ssz = 0)) = true := hany
  simp only [hany', if_true] at hx'
  cases hx'
  simp only [Builder.finish, Option.getD_some] at hvf
  have hr := roundUp_ge at_ 8 (by omega)
  rw [hvf, ← hmap]
  omega

/-- A variable-size node that is not a container has a 24-byte fixed part: its size
header and its `PartRef`. -/
theorem var_vf24 {D : Descriptor} (hN : AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hs : n.sszSize = 0)
    (hk : n.kind = kindByteList ∨ n.kind = kindBitList ∨ n.kind = kindVector ∨ n.kind = kindList) :
    n.valueFixed = 24 := by
  obtain ⟨n', info, hn', hi, hs', _, _, hvf, _⟩ := hN i (MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  have hi' : Builder.info D (D.nodesCount + 1) i = some info := hi
  rw [info_succ D _ i n hn] at hi'
  rw [hvf]
  rcases hk with hk | hk | hk | hk
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hi'
    cases hi'; rfl
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide),
      if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hi'
    cases hi'; rfl
  all_goals
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ChildBuild.kind_ne_basic (k := n.kind) (by omega)
    rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_pos (by omega)] at hi'
    simp only [bind, Option.bind_eq_some_iff] at hi'
    obtain ⟨en, _, x, _, hx⟩ := hi'
    split at hx
    · cases hx
      simp only [Builder.finish] at hs' ⊢
      rw [← hs']
      simp [hs]
    · cases hx; rfl

/-! ## Sums by index -/

/-- `c 0 + … + c (n − 1)`. -/
def rsum (n : Nat) (c : Nat → Nat) : Nat := ((List.range n).map c).sum

theorem rsum_zero (c : Nat → Nat) : rsum 0 c = 0 := rfl

theorem rsum_succ (n : Nat) (c : Nat → Nat) : rsum (n + 1) c = c 0 + rsum n (fun k => c (k + 1)) := by
  unfold rsum
  rw [List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem rsum_le (n : Nat) (c d : Nat → Nat) (h : ∀ k, k < n → c k ≤ d k) : rsum n c ≤ rsum n d := by
  induction n generalizing c d with
  | zero => simp [rsum_zero]
  | succ n ih =>
    rw [rsum_succ, rsum_succ]
    have h0 := h 0 (by omega)
    have := ih (fun k => c (k + 1)) (fun k => d (k + 1)) (fun k hk => h (k + 1) (by omega))
    omega

theorem rsum_add (n : Nat) (c d : Nat → Nat) : rsum n (fun k => c k + d k) = rsum n c + rsum n d := by
  induction n generalizing c d with
  | zero => simp [rsum_zero]
  | succ n ih =>
    rw [rsum_succ, rsum_succ, rsum_succ, ih]
    omega

theorem rsum_congr (n : Nat) (c d : Nat → Nat) (h : ∀ k, k < n → c k = d k) : rsum n c = rsum n d := by
  apply Nat.le_antisymm
  · exact rsum_le n c d (fun k hk => by rw [h k hk]; exact Nat.le_refl _)
  · exact rsum_le n d c (fun k hk => by rw [h k hk]; exact Nat.le_refl _)

/-- A list's sum as a sum by index. -/
theorem sum_eq_rsum : ∀ (l : List Nat), l.sum = rsum l.length (fun k => l[k]?.getD 0)
  | [] => rfl
  | x :: l => by
    rw [List.sum_cons, List.length_cons, rsum_succ, sum_eq_rsum l]
    simp

/-! ## The parts of a container -/

/-- The capacities of the parts and the fixed part lie inside the value's size. -/
theorem caps_total (fe s : Nat) (parts : PartList) (caps : List (Nat × Nat × Nat × Nat))
    (h : partCapacities fe s parts = some caps) (hne : parts ≠ []) :
    fe + (caps.map fun z => z.2.2.2).sum ≤ s := by
  unfold partCapacities at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    obtain ⟨⟨_, hhead⟩, hord⟩ := hc
    -- telescoping over the offsets
    have key : ∀ (ps : PartList) (stop : Nat),
        (∀ x ∈ List.zipWith (fun o e => decide (o ≤ e)) (ps.map fun (_, off, _) => off)
          (((ps.map fun (_, off, _) => off).drop 1) ++ [stop]), id x = true) →
        ∀ first, (ps.map fun (_, off, _) => off).head? = some first →
        first + ((List.zipWith (fun (k, off, cnt) e => (k, off, cnt, e - off)) ps
          (((ps.map fun (_, off, _) => off).drop 1) ++ [stop])).map fun z => z.2.2.2).sum ≤ stop := by
      intro ps
      induction ps with
      | nil => intro stop _ first hf; simp at hf
      | cons p rest ih =>
        intro stop hall first hf
        obtain ⟨k, off, cnt⟩ := p
        simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hf
        subst hf
        cases rest with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.drop_succ_cons, List.drop_nil, List.nil_append,
            List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_singleton, forall_eq, id,
            decide_eq_true_eq, List.sum_cons, List.sum_nil] at hall ⊢
          omega
        | cons q rest' =>
          obtain ⟨k2, off2, cnt2⟩ := q
          have h1 := hall (decide (off ≤ off2)) (by simp)
          simp only [id, decide_eq_true_eq] at h1
          have h2 := ih stop (fun x hx => hall x (by
            simp only [List.map_cons, List.drop_succ_cons, List.drop_zero, List.cons_append,
              List.zipWith_cons_cons, List.mem_cons] at hx ⊢
            exact Or.inr hx)) off2 (by simp)
          simp only [List.map_cons, List.drop_succ_cons, List.drop_zero, List.cons_append,
            List.zipWith_cons_cons, List.sum_cons] at h2 ⊢
          omega
    cases hp : parts with
    | nil => exact absurd hp hne
    | cons p rest =>
      obtain ⟨k, off, cnt⟩ := p
      rw [hp] at hhead hord
      simp only [List.map_cons, List.head?_cons, Option.map_some, Option.getD_some, decide_eq_true_eq] at hhead
      exact Nat.le_trans (Nat.add_le_add_right hhead _) (key ((k, off, cnt) :: rest) s hord off (by simp))
  · cases h

/-- The field numbers of the capacities are those of the parts. -/
theorem caps_index (fe s : Nat) (parts : PartList) (caps : List (Nat × Nat × Nat × Nat))
    (h : partCapacities fe s parts = some caps) : caps.map (fun z => z.1) = parts.map (fun y => y.1) := by
  unfold partCapacities at h
  simp only at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    have key : ∀ (ps : PartList) (ends : List Nat), ps.length ≤ ends.length →
        (List.zipWith (fun (k, off, cnt) e => (k, off, cnt, e - off)) ps ends).map (fun z => z.1) =
          ps.map (fun y => y.1) := by
      intro ps
      induction ps with
      | nil => intro ends _; simp
      | cons p rest ih =>
        intro ends hl
        cases ends with
        | nil => simp at hl
        | cons e ends =>
          obtain ⟨k, off, cnt⟩ := p
          simp only [List.zipWith_cons_cons, List.map_cons]
          rw [ih ends (by simpa using hl)]
    apply key
    simp
    omega
  · cases h

/-- Field numbers `lo`, `lo + 1`, … in increasing order. -/
def Rising : Nat → List Nat → Prop
  | _, [] => True
  | lo, k :: rest => lo ≤ k ∧ Rising (k + 1) rest

theorem rising_mono : ∀ (l : List Nat) (lo lo' : Nat), lo' ≤ lo → Rising lo l → Rising lo' l
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, ⟨h1, h2⟩ => ⟨by omega, h2⟩

theorem rising_ge : ∀ (l : List Nat) (lo : Nat), Rising lo l → ∀ k ∈ l, lo ≤ k
  | [], _, _, k, hk => by simp at hk
  | x :: rest, lo, ⟨h1, h2⟩, k, hk => by
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact h1
    · have := rising_ge rest (x + 1) h2 k hk; omega

/-- The numbered fields `(lo, f₀), (lo + 1, f₁), …` have rising numbers. -/
theorem range_zip_rising : ∀ (fs : List TypeField) (lo n : Nat),
    Rising lo (((List.range' lo n).zip fs).map fun x => x.1)
  | [], _, _ => by simp [Rising]
  | _ :: _, _, 0 => by simp [Rising]
  | f :: fs, lo, n + 1 => by
    simp only [List.range'_succ, List.zip_cons_cons, List.map_cons]
    exact ⟨Nat.le_refl _, range_zip_rising fs (lo + 1) n⟩

/-- The parts picked from numbered fields keep rising numbers. -/
theorem filterMapM_rising {β : Type} (g : Nat × TypeField → Option (Option (Nat × β)))
    (hg : ∀ x y, g x = some (some y) → y.1 = x.1) :
    ∀ (l : List (Nat × TypeField)) (lo : Nat) (out : List (Nat × β)), Rising lo (l.map fun x => x.1) →
      l.filterMapM g = some out → Rising lo (out.map fun y => y.1) := by
  intro l
  induction l with
  | nil => intro lo out _ h; simp [pure] at h; subst h; trivial
  | cons x l ih =>
    intro lo out hr h
    obtain ⟨h1, h2⟩ := hr
    have h1' : lo ≤ x.1 := h1
    rw [List.filterMapM_cons] at h
    cases hx : g x with
    | none => simp [hx] at h
    | some ox =>
      cases ox with
      | none =>
        simp only [hx, Option.bind_eq_bind, bind, Option.bind_some] at h
        exact rising_mono _ _ _ (by omega) (ih (x.1 + 1) out h2 h)
      | some b =>
        simp only [hx, bind, Option.bind_some] at h
        cases hl : l.filterMapM g with
        | none => simp [hl] at h
        | some rest =>
          simp only [hl, Option.bind_some, pure, Option.some.injEq] at h
          subst h
          have hb := hg x b hx
          simp only [List.map_cons]
          exact ⟨by omega, by rw [hb]; exact ih (x.1 + 1) rest h2 hl⟩

theorem bw_sum : ∀ (sl : Slots), bodyWidth sl = (sl.map fun x => if x.1 then 0 else x.2.size).sum
  | [] => rfl
  | (b, p) :: sl => by rw [bw_cons, bw_sum sl]; simp

/-- The values `c lo`, `c (lo + 1)`, …, each 0 or bounded by the capacity with its field
number, sum to at most the capacities. -/
theorem rsum_caps (w : Nat × Nat × Nat × Nat → Nat) : ∀ (n lo : Nat) (c : Nat → Nat)
    (caps : List (Nat × Nat × Nat × Nat)), Rising lo (caps.map fun z => z.1) →
    (∀ k, k < n → c k = 0 ∨ ∃ z ∈ caps, z.1 = lo + k ∧ c k ≤ w z) →
    rsum n c ≤ (caps.map w).sum
  | 0, _, _, _, _, _ => by simp [rsum_zero]
  | n + 1, lo, c, [], _, h => by
    rw [rsum_succ]
    have h0 : c 0 = 0 := by
      rcases h 0 (by omega) with h0 | ⟨z, hz, _⟩
      · exact h0
      · simp at hz
    have := rsum_caps w n (lo + 1) (fun k => c (k + 1)) [] trivial (fun k hk => by
      rcases h (k + 1) (by omega) with h1 | ⟨z, hz, _⟩
      · exact Or.inl h1
      · simp at hz)
    simp only [List.map_nil, List.sum_nil] at this ⊢
    omega
  | n + 1, lo, c, z0 :: ct, hr, h => by
    rw [rsum_succ]
    obtain ⟨hlo, hrest⟩ := hr
    have hlo' : lo ≤ z0.1 := hlo
    simp only [List.map_cons, List.sum_cons]
    by_cases hz0 : z0.1 = lo
    · -- the first capacity is field `lo`
      have hc0 : c 0 ≤ w z0 := by
        rcases h 0 (by omega) with h0 | ⟨z, hz, hz1, hz2⟩
        · omega
        · simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hz2
          · have := rising_ge _ _ hrest z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩)
            omega
      have := rsum_caps w n (lo + 1) (fun k => c (k + 1)) ct (by rw [← hz0]; exact hrest) (fun k hk => by
        rcases h (k + 1) (by omega) with h1 | ⟨z, hz, hz1, hz2⟩
        · exact Or.inl h1
        · simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · omega
          · exact Or.inr ⟨z, hz, by omega, hz2⟩)
      omega
    · -- no capacity is field `lo`
      have hc0 : c 0 = 0 := by
        rcases h 0 (by omega) with h0 | ⟨z, hz, hz1, _⟩
        · exact h0
        · simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · omega
          · have := rising_ge _ _ hrest z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩)
            omega
      have := rsum_caps w n (lo + 1) (fun k => c (k + 1)) (z0 :: ct)
        ⟨(by omega : lo + 1 ≤ z0.1), hrest⟩ (fun k hk => by
          rcases h (k + 1) (by omega) with h1 | ⟨z, hz, hz1, hz2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨z, hz, by omega, hz2⟩)
      simp only [List.map_cons, List.sum_cons] at this
      omega

/-- The encoding of a variable-size container plus 7 is at most its size: `ssz`, `mem` and
`psize` are each field's SSZ size, in-place size and encoding length; a variable-size field
takes 16 bytes in place and its encoding is at most one byte longer than its part's
capacity. -/
theorem container_size (len : Nat) (isVar : Nat → Bool) (ssz mem psize : Nat → Nat)
    (caps : List (Nat × Nat × Nat × Nat)) (vf s : Nat)
    (hr : Rising 0 (caps.map fun z => z.1))
    (hX : vf + (caps.map fun z => z.2.2.2).sum ≤ s)
    (hvf : 8 + rsum len (fun k => if isVar k then mem k else ssz k) ≤ vf)
    (hk : ∀ k, k < len → (isVar k = false → psize k = ssz k) ∧
      (isVar k = true → mem k = 16 ∧ ∃ z ∈ caps, z.1 = k ∧ psize k ≤ z.2.2.2 + 1)) :
    rsum len (fun k => if isVar k then 4 else ssz k) + rsum len (fun k => if isVar k then psize k else 0) + 7 ≤ s := by
  have hY := rsum_caps (fun z => z.2.2.2) len 0 (fun k => if isVar k then psize k - 1 else 0) caps hr (by
    intro k hk'
    by_cases hv : isVar k = true
    · obtain ⟨_, z, hz, hz1, hz2⟩ := (hk k hk').2 hv
      exact Or.inr ⟨z, hz, by omega, by simp only [hv, if_true]; omega⟩
    · exact Or.inl (by simp [hv]))
  have hpt := rsum_le len (fun k => (if isVar k then 4 else ssz k) + (if isVar k then psize k else 0))
    (fun k => (if isVar k then mem k else ssz k) + (if isVar k then psize k - 1 else 0)) (by
      intro k hk'
      by_cases hv : isVar k = true
      · have := ((hk k hk').2 hv).1
        simp only [hv, if_true]; omega
      · simp [hv])
  rw [rsum_add, rsum_add] at hpt
  omega

end Ssz.Proofs.Reference.EncodeComposes
