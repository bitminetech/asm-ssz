import SszProofs.Reference.ChildSlot

/-!
The child slots of a container value with a size header (`fields_child`) and of the
elements of a part (`elems_child`).
-/
namespace Ssz.Proofs.Reference.ChildFields

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleLevels Ssz.Proofs.Reference.MerklePart Ssz.Proofs.Reference.MerkleFixed
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleVar Ssz.Proofs.Reference.ChildBuild
  Ssz.Proofs.Reference.ChildRead Ssz.Proofs.Reference.ChildSlot Ssz.Contract.L0

/-- A part that reads belongs to a kind that a part can hold. -/
theorem part_kind (D : Descriptor) (m : Memory) (r j a cap cnt : Nat) (x : Value) (c : TypeNode)
    (hc : D.node? j = some c) (h : readPart D m r j a cap cnt = some x) :
    c.sszSize = 0 ∧ (c.kind = kindByteList ∨ c.kind = kindBitList ∨ c.kind = kindVector ∨ c.kind = kindList ∨
      c.kind = kindContainer) := by
  cases r with
  | zero => simp [readPart] at h
  | succ r =>
  rw [readPart_succ D m r j a cap cnt c hc] at h
  split at h; · cases h
  rename_i hs
  refine ⟨by omega, ?_⟩
  by_cases k4 : c.kind = kindByteList; · exact Or.inl k4
  by_cases k6 : c.kind = kindBitList; · exact Or.inr (Or.inl k6)
  by_cases k7 : c.kind = kindList ∨ c.kind = kindVector
  · rcases k7 with k | k
    · exact Or.inr (Or.inr (Or.inr (Or.inl k)))
    · exact Or.inr (Or.inr (Or.inl k))
  by_cases k9 : c.kind = kindContainer; · exact Or.inr (Or.inr (Or.inr (Or.inr k9)))
  rw [if_neg k4, if_neg k6, if_neg k7, if_neg k9] at h; cases h

/-- Every field record of a container value with its size header at `v` and size `s`
(progressive or not) gives a valid slot inside the value's bytes. -/
theorem fields_slots (D : Descriptor) (m : Memory) (hN : AllValid D) (hne : D.NoEmptyVector)
    (r i v s : Nat) (x : Value) (n : TypeNode) (hn : D.node? i = some n) (hco : n.kind = kindContainer)
    (hr : readVar D m r i v s = some x) (hrv : r ≤ valueFuel D) (hv8 : v % 8 = 0) (hfit : v + s < 2 ^ 64)
    (hvf : n.valueFixed ≤ s) :
    ∃ fs, D.fieldsOf n = some fs ∧ ∀ k (hkf : k < fs.length),
      SlotOk D m (fs[k].node, ⟨v + fs[k].memOffset, v, formPlace⟩) v s := by
  cases r with
  | zero => simp [readVar] at hr
  | succ r =>
  rw [readVar, hn] at hr
  simp only [Option.bind_some, bind, pure] at hr
  split at hr; · cases hr
  rename_i hs
  try (rw [if_pos hco] at hr)
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hr
  obtain ⟨fs, hfs, parts, hparts, caps, hcaps, vs, hvs, rfl⟩ := hr
  obtain ⟨hvl, hvget⟩ := option_mapM_spec _ _ vs hvs
  simp only [List.length_zip, List.length_range, Nat.min_self] at hvl
  have hfl := fieldsOf_length D n fs hfs
  refine ⟨fs, hfs, fun k hkf => ?_⟩
  have hG := hvget k (by simp; omega) (by omega)
  simp only [List.getElem_zip, List.getElem_range] at hG
  show SlotValid D m fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ ∧
    ∀ q, slotSpan D m fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ q → Within v s q
  cases hc : D.node? fs[k].node with
  | none => rw [hc] at hG; cases hG
  | some c =>
  rw [hc, Option.bind_some] at hG
  have hcf := container_field D hN i n hn hco fs hfs k hkf c hc
  by_cases hcs : c.sszSize ≠ 0
  · rw [if_pos hcs] at hG
    have hb := hcf.2.1 (by omega)
    obtain ⟨h1, h2⟩ := slot_placeFixed D m _ (v + fs[k].memOffset) v c _ hc hcs
      (fixed_lift D m r _ _ _ _ (by omega) hG) (by omega)
    exact ⟨h1, fun q hq => by have := h2 q hq; unfold Within at this ⊢; omega⟩
  rw [if_neg hcs] at hG
  simp only [Option.bind_eq_some_iff] at hG
  obtain ⟨z, hz, hrp⟩ := hG
  obtain ⟨zk, zo, zc, zcap⟩ := z
  simp only at hrp
  have hzk : zk = k := by simpa using List.find?_some hz
  have hbd := partCapacities_bound _ _ _ _ hcaps _ (List.mem_of_find?_eq_some hz)
  obtain ⟨y, hy, hzy1, hzy2, hzy3⟩ := partCapacities_mem _ _ _ _ hcaps _ (List.mem_of_find?_eq_some hz)
  obtain ⟨xx, hxx, hpx⟩ := filterMapM_mem _ _ _ hparts y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxx
  simp only [List.getElem_zip, List.getElem_range] at hpx
  have hj' : j < fs.length := by simpa using hj
  cases hcj : D.node? (fs[j]'hj').node with
  | none => simp [hcj] at hpx
  | some cj =>
  simp only [hcj, Option.bind_some] at hpx
  split at hpx
  rotate_left; · cases hpx
  simp only [Option.some.injEq] at hpx
  subst hpx
  simp only at hzy1 hzy2 hzy3
  have hjk : j = k := by omega
  subst hjk
  obtain ⟨_, hkind⟩ := part_kind D m r _ _ _ _ _ c hc hrp
  obtain ⟨hm16, ha8⟩ := var_node D hN hne _ c hc (by omega) hkind
  have hb := hcf.2.1 (by omega)
  have hal := hcf.2.2
  rw [ha8] at hal
  rw [hm16] at hb
  have hused := part_used D m r _ _ _ _ _ hrp
  rw [hzy2, hzy3] at hused hrp
  simp only at hbd
  rw [hzy2] at hbd
  obtain ⟨hb8, hbs⟩ := hbd
  have hrp' := part_lift D m r (valueFuel D) _ _ _
    (2 ^ 64 - (v + partOffset m (v + (fs[j]'hj').memOffset))) _ _ (by omega) (by omega) hrp
  obtain ⟨h1, h2⟩ := slot_placeVar D m _ (v + (fs[j]'hj').memOffset) v c _ hc (by omega)
    hrp' (by omega) hv8 hb8 (by unfold Fits; omega)
    (by omega)
  refine ⟨h1, fun q hq => ?_⟩
  rcases h2 q hq with h | h <;> (unfold Within at h ⊢; omega)

/-- Field `k` of a container value with its size header at `v` and size `s`
(not progressive: the leaf `k` of its `SSZ_MODE_FIELDS` level). -/
theorem fields_child (D : Descriptor) (m : Memory) (hN : AllValid D) (hne : D.NoEmptyVector)
    (r i v s : Nat) (x : Value) (n : TypeNode) (hn : D.node? i = some n) (hco : n.kind = kindContainer)
    (hsp : n.chunks ≠ chunksSpine)
    (hr : readVar D m r i v s = some x) (hrv : r ≤ valueFuel D) (hv8 : v % 8 = 0) (hfit : v + s < 2 ^ 64)
    (hvf : n.valueFixed ≤ s) (depth k : Nat) (hk : k < n.length) :
    ChildOk D m (fieldsLevel D depth i v) k v s := by
  obtain ⟨fs, hfs, h⟩ := fields_slots D m hN hne r i v s x n hn hco hr hrv hv8 hfit hvf
  have hfl := fieldsOf_length D n fs hfs
  have hkf : k < fs.length := by omega
  unfold ChildOk
  rw [childSlot_container D m depth i v k n hn hsp fs hfs hkf]
  exact h k hkf

theorem walk_ge (m : Memory) : ∀ t w, w ≤ walkFrom m t w
  | 0, w => by simp [walkFrom]
  | t + 1, w => by
    simp only [walkFrom]
    have := walk_ge m t (w + u64At m w)
    omega

/-- The bytes of nested value `k` of a run end at or before the run's end. -/
theorem walk_succ_le (m : Memory) (a k cnt : Nat) (hk : k < cnt) :
    walkFrom m k a + u64At m (walkFrom m k a) ≤ walkFrom m cnt a := by
  have h1 : walkFrom m (k + 1) a = walkFrom m k a + u64At m (walkFrom m k a) := by
    rw [walkFrom_add m k 1]; rfl
  have h2 : walkFrom m cnt a = walkFrom m (cnt - (k + 1)) (walkFrom m (k + 1) a) := by
    rw [← walkFrom_add, show k + 1 + (cnt - (k + 1)) = cnt by omega]
  rw [← h1, h2]
  exact walk_ge m _ _

/-- The used bytes of `cnt` elements of node `e` from `a`. -/
def elemsUsed (m : Memory) (en : TypeNode) (a cnt : Nat) : Nat :=
  if en.sszSize ≠ 0 then cnt * en.memSize else walkFrom m cnt a - a

/-- Element `k` of a run of elements of node `e` in a part at `a`. -/
theorem elems_child (D : Descriptor) (m : Memory) (r e a cap cnt : Nat) (en : TypeNode)
    (hen : D.node? e = some en) (hrv : r < valueFuel D) (ha8 : a % 8 = 0)
    (hfix : en.sszSize ≠ 0 → ∃ vs, (List.range cnt).mapM (fun k => readFixed D m r e (a + k * en.memSize)) = some vs)
    (hvar : en.sszSize = 0 → ∃ vs, readNestedSeq D m r e a cap cnt = some vs)
    (hfit : a + elemsUsed m en a cnt < 2 ^ 64) (depth mix len k : Nat)
    (hmode : (elementsLevel D depth e a cnt mix len).mode ≠ modePacked)
    (hk : k < (elementsLevel D depth e a cnt mix len).count) :
    ChildOk D m (elementsLevel D depth e a cnt mix len) k a (elemsUsed m en a cnt) := by
  unfold elementsLevel at hmode hk ⊢
  simp only [hen, Option.getD_some] at hmode hk ⊢
  by_cases hb : en.sszSize ≠ 0 ∧ Descriptor.isBasicKind en.kind = true
  · rw [if_pos hb] at hmode; exact absurd rfl hmode
  rw [if_neg hb] at hk ⊢
  by_cases hes : en.sszSize ≠ 0
  · have hu : elemsUsed m en a cnt = cnt * en.memSize := by simp [elemsUsed, hes]
    rw [hu] at hfit ⊢
    rw [if_pos hes] at hk ⊢
    have hk' : k < cnt := hk
    obtain ⟨vs, hvs⟩ := hfix hes
    obtain ⟨hvl, hget⟩ := option_mapM_spec _ _ vs hvs
    simp only [List.length_range] at hvl
    have hrk := hget k (by simpa using hk') (by omega)
    simp only [List.getElem_range] at hrk
    unfold ChildOk
    rw [childSlot_fixed D m _ k rfl]
    simp only [nodeIndex_nodeAddr]
    have := mul_succ_le k en.memSize cnt hk'
    obtain ⟨h1, h2⟩ := slot_placeFixed D m _ _ (a + k * en.memSize) en _ hen hes
      (fixed_lift D m r _ _ _ _ hrv hrk) (by omega)
    exact ⟨h1, fun q' hq' => by have := h2 q' hq'; unfold Within at this ⊢; omega⟩
  · have hu : elemsUsed m en a cnt = walkFrom m cnt a - a := by simp [elemsUsed, hes]
    rw [hu] at hfit ⊢
    rw [if_neg hes] at hk ⊢
    have hk' : k < cnt := hk
    obtain ⟨vs, hvs⟩ := hvar (by omega)
    obtain ⟨s1, _, _, s4⟩ := seq_facts D m cnt r e a cap vs hvs
    obtain ⟨r', y, hr', hy, hle, h8⟩ := s4 k hk'
    obtain ⟨r'', n', hr'', hn', hsz, hs8, hvf, _, hvar'⟩ := nested_facts D m _ _ _ _ _ _ hy
    rw [hen] at hn'; cases hn'
    unfold ChildOk
    rw [childSlot_var D m _ k rfl]
    simp only [nodeIndex_nodeAddr]
    have hw := walk_succ_le m a k cnt hk'
    obtain ⟨h1, h2⟩ := slot_nested D m e (walkFrom m k a) en _ hen (by omega) hvf
      (var_lift D m r'' _ _ _ _ _ (by omega) hvar') (h8 ha8) (by omega)
    exact ⟨h1, fun q' hq' => by have := h2 q' hq'; unfold Within at this ⊢; omega⟩

end Ssz.Proofs.Reference.ChildFields
