import SszProofs.Reference.MerkleWalkBounds
import SszProofs.Reference.ChildPositions
import SszReference.Contract.ssz_value_level
import SszReference.Contract.ssz_child_level
import SszReference.Contract.ssz_level_leaf

/-!
No-wrap facts that need the slot's read and `SlotFits`:

- `packed_cover`: the packed bytes of a valid slot's level lie inside the bytes of the
  value, which fit below 2^64, and the level's count is ceil(length / 32);
- `apart_bound`: bytes apart from a value that covers `n` bytes leave room for `k`
  more only if `n + k ≤ 2^64`;
- `ssz_value_level` (`ValueLevel.packed_nowrap`): the packed length (`count × ssz_size`,
  `ssz_size`, a `ByteList` count or ceil(count / 8)) and `length + 31` are below 2^64,
  because the 96-byte `level` lies apart from the value;
- `ssz_level_leaf` (`LevelLeaf.copy_nowrap`): each data address `a + 32 × index + t` is
  below 2^64 and inside the packed data;
- `ssz_child_level` (`ChildLevel.child_nowrap`): the child's `b + index × c` (fixed),
  `b + mem_offset` (fields), and every scan value `v` and `v + size` (variable) are
  below 2^64.

One sum is not bounded by the entry: `count + 7` of a `BitList` level in
`ssz_value_level` (see `ValueLevel.packed_nowrap`).
-/
namespace Ssz.Proofs.Reference.MerkleWalkBounds

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Contract.L0
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleReaders

/-! ## Builder facts -/

/-- A fixed-size type has at least one byte of in-place storage. -/
theorem info_mem_pos (D : Descriptor) : ∀ g i x, Builder.info D g i = some x → x.ssz ≠ 0 → 1 ≤ x.mem := by
  intro g
  induction g with
  | zero => intro i x h; simp [Builder.info] at h
  | succ g ih =>
    intro i x h hs
    cases hn : D.node? i with
    | none => rw [Builder.info, hn] at h; cases h
    | some n =>
    rw [MerkleNodes.info_succ D _ i n hn] at h
    by_cases k1 : n.kind = kindBoolean
    · rw [if_pos k1] at h; cases h; simp [Builder.finish]
    rw [if_neg k1] at h
    by_cases k2 : n.kind = kindUint
    · rw [if_pos k2] at h
      split at h
      · cases h; simp only [Builder.finish] at hs ⊢; omega
      · cases h
    rw [if_neg k2] at h
    by_cases k3 : n.kind = kindByteVector
    · rw [if_pos k3] at h; cases h; simp only [Builder.finish] at hs ⊢; omega
    rw [if_neg k3] at h
    by_cases k4 : n.kind = kindByteList
    · rw [if_pos k4] at h; cases h; simp [Builder.finish]
    rw [if_neg k4] at h
    by_cases k5 : n.kind = kindBitVector
    · rw [if_pos k5] at h; cases h; simp only [Builder.finish] at hs ⊢; omega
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
      · cases h
        simp only [Builder.finish] at hs ⊢
        have h1 : n.length ≠ 0 := fun h0 => hs (by rw [h0, Nat.zero_mul])
        have h2 : e.ssz ≠ 0 := fun h0 => hs (by rw [h0, Nat.mul_zero])
        have := ih _ _ he h2
        exact Nat.le_trans (by omega) (Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr h1) this)
      · cases h; simp [Builder.finish]
    rw [if_neg k7] at h
    by_cases k9 : n.kind = kindContainer
    · rw [if_pos k9] at h
      cases hfs : D.fieldsOf n with
      | none => simp [hfs, bind] at h
      | some fs =>
      simp only [hfs, bind, Option.bind_some] at h
      split at h; · cases h
      rename_i hne
      cases hinf : fs.mapM (fun f => Builder.info D g f.node) with
      | none => simp [hinf] at h
      | some infos =>
      simp only [hinf, Option.bind_some, pure] at h
      obtain ⟨hl, hget⟩ := MerkleBase.option_mapM_spec _ _ infos hinf
      have hal : ∀ f ∈ infos, 1 ≤ f.align := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        exact ChildBuild.align_pos D _ _ _ (hget k (by omega) hk)
      have h0 : 0 < infos.length := by
        rw [hl]; cases fs with
        | nil => simp at hne
        | cons _ _ => simp
      obtain ⟨recs, hrecs, hrl, _, _, hlg, hk⟩ :=
        ChildBuild.cf_fold infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1) hal
      rw [← ChildBuild.containerFields_eq] at hrecs hk hlg
      generalize hcf : Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at h hrecs hk hlg
      obtain ⟨recs', at_, sz, lg⟩ := cf
      simp only at h hk hlg
      split at h
      · cases h; simp [Builder.finish]
      · rename_i hvar
        cases h
        simp only [Builder.finish] at hs ⊢
        have hf0 : (infos[0]'h0).ssz ≠ 0 := by
          intro hz
          apply hvar
          simp only [List.any_eq_true, decide_eq_true_eq]
          exact ⟨_, List.getElem_mem h0, hz⟩
        have hm := ih _ _ (hget 0 (by omega) h0) hf0
        obtain ⟨_, hk2, _⟩ := hk 0 (by omega) h0
        have := ChildBuild.roundUp_ge at_ lg hlg
        omega
    · rw [if_neg k9] at h; cases h

/-- A variable-size type's `value_fixed` is at least 8. -/
theorem info_vf_ge (D : Descriptor) (g i : Nat) (x : Builder.Info) (h : Builder.info D (g + 1) i = some x)
    (hs : x.ssz = 0) : 8 ≤ x.valueFixed := by
  have hfin : ∀ ssz mem align chunks cw cl fs,
      (Builder.finish ssz mem align chunks none cw cl fs).ssz = 0 →
        8 ≤ (Builder.finish ssz mem align chunks none cw cl fs).valueFixed := by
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
    obtain ⟨hl, hget⟩ := MerkleBase.option_mapM_spec _ _ infos hinf
    have hal : ∀ f ∈ infos, 1 ≤ f.align := by
      intro f hf
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
      exact ChildBuild.align_pos D _ _ _ (hget k (by omega) hk)
    obtain ⟨_, _, _, hat, _⟩ :=
      ChildBuild.cf_fold infos ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1) hal
    rw [← ChildBuild.containerFields_eq] at hat
    generalize Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at h hat
    obtain ⟨recs', at_, sz, lg⟩ := cf
    simp only at h hat
    split at h
    · rename_i hvar
      cases h
      simp only [Builder.finish, Option.getD_some]
      simp only [hvar, if_true] at hat
      have := ChildBuild.roundUp_ge at_ 8 (by decide)
      omega
    · cases h; exact hfin _ _ _ _ _ _ _ hs
  · rw [if_neg k9] at h; cases h

theorem node_info (D : Descriptor) (hN : AllValid D) (j : Nat) (c : TypeNode) (hc : D.node? j = some c) :
    ∃ x, Builder.info D (D.nodesCount + 1) j = some x ∧ c.sszSize = x.ssz ∧ c.memSize = x.mem ∧
      c.valueFixed = x.valueFixed := by
  obtain ⟨c', x, hc', hx, hs, hm, _, hvf, _⟩ := hN j (node_lt hc)
  rw [hc] at hc'; cases hc'
  exact ⟨x, hx, hs, hm, hvf⟩

theorem node_mem_pos (D : Descriptor) (hN : AllValid D) (j : Nat) (c : TypeNode) (hc : D.node? j = some c)
    (hs : c.sszSize ≠ 0) : 1 ≤ c.memSize := by
  obtain ⟨x, hx, h1, h2, _⟩ := node_info D hN j c hc
  rw [h2]; exact info_mem_pos D _ _ x hx (by rw [← h1]; exact hs)

theorem node_vf_ge (D : Descriptor) (hN : AllValid D) (j : Nat) (c : TypeNode) (hc : D.node? j = some c)
    (hs : c.sszSize = 0) : 8 ≤ c.valueFixed := by
  obtain ⟨x, hx, h1, _, h3⟩ := node_info D hN j c hc
  rw [h3]; exact info_vf_ge D _ _ x hx (by rw [← h1]; exact hs)

/-- In-place storage of a type other than a vector, list or container holds its
serialized bytes: `ssz_size ≤ mem_size`. -/
theorem flat_ssz_le_mem (D : Descriptor) (hN : AllValid D) (j : Nat) (c : TypeNode) (hc : D.node? j = some c)
    (hk : c.kind ≠ kindVector ∧ c.kind ≠ kindContainer) : c.sszSize ≤ c.memSize := by
  obtain ⟨x, hx, h1, h2, _⟩ := node_info D hN j c hc
  rw [h1, h2]
  rw [MerkleNodes.info_succ D _ j c hc] at hx
  by_cases k1 : c.kind = kindBoolean
  · rw [if_pos k1] at hx; cases hx; simp [Builder.finish]
  rw [if_neg k1] at hx
  by_cases k2 : c.kind = kindUint
  · rw [if_pos k2] at hx
    split at hx
    · cases hx; simp [Builder.finish]
    · cases hx
  rw [if_neg k2] at hx
  by_cases k3 : c.kind = kindByteVector
  · rw [if_pos k3] at hx; cases hx; simp [Builder.finish]
  rw [if_neg k3] at hx
  by_cases k4 : c.kind = kindByteList
  · rw [if_pos k4] at hx; cases hx; simp [Builder.finish]
  rw [if_neg k4] at hx
  by_cases k5 : c.kind = kindBitVector
  · rw [if_pos k5] at hx; cases hx; simp [Builder.finish]
  rw [if_neg k5] at hx
  by_cases k6 : c.kind = kindBitList
  · rw [if_pos k6] at hx; cases hx; simp [Builder.finish]
  rw [if_neg k6] at hx
  by_cases k7 : c.kind = kindVector ∨ c.kind = kindList
  · rw [if_pos k7] at hx
    cases hen : D.node? c.element with
    | none => simp [hen, bind] at hx
    | some en =>
    cases he : Builder.info D D.nodesCount c.element with
    | none => simp [hen, he, bind] at hx
    | some e =>
    simp only [hen, he, bind, Option.bind_some, pure] at hx
    split at hx
    · rename_i hv; exact absurd hv.1 hk.1
    · cases hx; simp [Builder.finish]
  rw [if_neg k7, if_neg hk.2] at hx
  cases hx

/-! ## A valid slot's address -/

/-- The address `p` of a valid slot is below 2^64. -/
theorem slot_p_lt (D : Descriptor) (hN : AllValid D) (m : Memory) (j : Nat) (s : SlotRef)
    (hs : SlotValid D m j s) : s.p < 2 ^ 64 := by
  obtain ⟨hj, hsome, _, hfits⟩ := hs
  obtain ⟨c, hc⟩ := MerkleLinks.node_some D j hj
  unfold slotValue at hsome
  unfold SlotFits at hfits
  rw [hc] at hsome
  dsimp only at hsome
  simp only [Option.getD_some, hc] at hfits
  split at hsome
  · rename_i hform
    rw [if_pos hform] at hfits
    by_cases hz : c.sszSize = 0
    · rw [if_neg (by omega)] at hfits
      have := hfits.1; unfold Fits at this; omega
    · rw [if_pos hz] at hfits
      have := node_mem_pos D hN j c hc hz
      unfold Fits at hfits; omega
  · rename_i hform
    rw [if_neg hform] at hfits
    split at hsome
    · rename_i hv
      split at hsome
      · rename_i hle
        have := node_vf_ge D hN j c hc hv.1
        unfold Fits at hfits; omega
      · simp at hsome
    · simp at hsome

/-! ## Packed data inside the value -/

/-- `n + k ≤ 2^64` when `k ≥ 1` bytes from `w`, below 2^64, are apart from `n` bytes
from `x`, below 2^64. -/
theorem apart_bound (x n w k : Nat) (hx : x + n ≤ 2 ^ 64) (hw : w + k ≤ 2 ^ 64) (hk : 0 < k)
    (hap : ∀ q : Address, Within x n q → ¬Within w k q) : n + k ≤ 2 ^ 64 := by
  apply Classical.byContradiction
  intro hc
  let q := if x ≤ w then w else x
  have hq1 : x ≤ q ∧ q < x + n := by
    simp only [q]; split <;> omega
  have hq2 : w ≤ q ∧ q < w + k := by
    simp only [q]; split <;> omega
  have hq3 : (BitVec.ofNat 64 q).toNat = q := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  apply hap (BitVec.ofNat 64 q)
  · unfold Within; rw [hq3]; exact hq1
  · unfold Within; rw [hq3]; exact hq2

/-- A packed level of elements: the bytes start at `start`, number `count × ssz_size`
of the element, which is at most `count × mem_size`. -/
theorem elements_packed (D : Descriptor) (hN : AllValid D) (depth e start count mixin length : Nat)
    (hp : (elementsLevel D depth e start count mixin length).mode = modePacked) :
    (elementsLevel D depth e start count mixin length).a = start ∧
      (elementsLevel D depth e start count mixin length).b = count * ((D.node? e).getD default).sszSize ∧
      ((D.node? e).getD default).sszSize ≠ 0 ∧
      ((D.node? e).getD default).sszSize ≤ ((D.node? e).getD default).memSize ∧
      (elementsLevel D depth e start count mixin length).count =
        ((elementsLevel D depth e start count mixin length).b + 31) / 32 := by
  unfold elementsLevel at hp ⊢
  dsimp only at hp ⊢
  split at hp
  · rename_i hb
    rw [if_pos hb]
    cases he : D.node? e with
    | none =>
      exfalso; apply hb.1; simp [he]; rfl
    | some c =>
      simp only [he, Option.getD_some] at hb ⊢
      have hk : c.kind ≠ kindVector ∧ c.kind ≠ kindContainer := by
        have := hb.2
        unfold Descriptor.isBasicKind at this
        simp at this
        rcases this with h | h <;> rw [h] <;> decide
      exact ⟨rfl, rfl, hb.1, flat_ssz_le_mem D hN e c he hk, rfl⟩
  · split at hp <;> simp [modeFixed, modeVariable, modePacked] at hp

/-- A packed level of a part: the bytes start at the part, are at most `partUsed`, and
the count is ceil(length / 32). -/
theorem part_packed (D : Descriptor) (hN : AllValid D) (m : Memory) (depth i part cnt : Nat)
    (hp : (partLevel D depth i part cnt).mode = modePacked) :
    (partLevel D depth i part cnt).a = part ∧ (partLevel D depth i part cnt).b ≤ partUsed D m i part cnt ∧
      (partLevel D depth i part cnt).count = ((partLevel D depth i part cnt).b + 31) / 32 := by
  unfold partLevel at hp ⊢
  unfold partUsed
  dsimp only at hp ⊢
  by_cases k9 : ((D.node? i).getD default).kind = kindContainer
  · rw [if_pos k9] at hp
    exact absurd hp (ChildSlot.fieldsLevel_mode_ne_packed D depth i part)
  rw [if_neg k9] at hp ⊢
  by_cases k4 : ((D.node? i).getD default).kind = kindByteList
  · simp [k4, packedLevel]
  rw [if_neg k4] at hp ⊢
  by_cases k6 : ((D.node? i).getD default).kind = kindBitList
  · simp [k6, packedLevel, kindBitList, kindByteList]
  rw [if_neg k6] at hp ⊢
  rw [if_neg k9]
  have key : ∀ mx ln, (elementsLevel D depth ((D.node? i).getD default).element part cnt mx ln).mode = modePacked →
      (elementsLevel D depth ((D.node? i).getD default).element part cnt mx ln).a = part ∧
      (elementsLevel D depth ((D.node? i).getD default).element part cnt mx ln).b ≤
        (if ((D.node? ((D.node? i).getD default).element).getD default).sszSize ≠ 0 then
          cnt * ((D.node? ((D.node? i).getD default).element).getD default).memSize
        else walkFrom m cnt part - part) ∧
      (elementsLevel D depth ((D.node? i).getD default).element part cnt mx ln).count =
        ((elementsLevel D depth ((D.node? i).getD default).element part cnt mx ln).b + 31) / 32 := by
    intro mx ln h
    obtain ⟨h1, h2, h3, h4, h5⟩ := elements_packed D hN depth _ part cnt mx ln h
    refine ⟨h1, ?_, h5⟩
    rw [if_pos h3, h2]
    exact Nat.mul_le_mul_left _ h4
  split
  · exact key _ _ (by simpa [*] using hp)
  · exact key _ _ (by simpa [*] using hp)

/-- The packed data of a level for a valid slot lies inside the value's bytes, which
end strictly below 2^64, and its count is ceil(length / 32). -/
theorem packed_cover_lt (D : Descriptor) (hN : AllValid D) (m : Memory) (i : Nat) (s : SlotRef)
    (hs : SlotValid D m i s) (hp : (valueLevel D m i s).mode = modePacked) :
    (valueLevel D m i s).count = ((valueLevel D m i s).b + 31) / 32 ∧
      ∃ x n, x + n < 2 ^ 64 ∧ x ≤ (valueLevel D m i s).a ∧
        (valueLevel D m i s).a + (valueLevel D m i s).b ≤ x + n ∧ ∀ q, Within x n q → slotSpan D m i s q := by
  obtain ⟨hi, hsome, _, hfits⟩ := hs
  obtain ⟨c, hc⟩ := MerkleLinks.node_some D i hi
  unfold slotValue at hsome
  rw [hc] at hsome
  dsimp only at hsome
  unfold SlotFits at hfits
  simp only [hc, Option.getD_some] at hfits
  by_cases hform : s.form = formPlace
  · rw [if_pos hform] at hsome hfits
    by_cases hz : c.sszSize = 0
    · -- a `PartRef` in place
      rw [if_neg (by omega)] at hfits
      have hvl : valueLevel D m i s =
          partLevel D (depthFor c.chunks) i (s.b + partOffset m s.p) (partCount m s.p) := by
        unfold valueLevel; simp [hc, hform, hz]
      rw [hvl] at hp ⊢
      obtain ⟨ha, hb, hcnt⟩ := part_packed D hN m _ i _ _ hp
      refine ⟨hcnt, _, _, hfits.2.2, by rw [ha], by rw [ha]; omega, fun q hq => ?_⟩
      unfold slotSpan
      simp only [hc, Option.getD_some, hform, if_true, show ¬c.sszSize ≠ 0 by omega, if_false]
      exact Or.inr hq
    · rw [if_pos hz] at hfits
      have hspan : ∀ q, Within s.p c.memSize q → slotSpan D m i s q := by
        intro q hq
        unfold slotSpan
        simp only [hc, Option.getD_some, hform, if_true, hz, ne_eq, not_false_eq_true]
        exact hq
      by_cases k9 : c.kind = kindContainer
      · have hvl : valueLevel D m i s = fieldsLevel D (depthFor c.chunks) i s.p := by
          unfold valueLevel; simp [hc, hform, hz, k9]
        rw [hvl] at hp; exact absurd hp (ChildSlot.fieldsLevel_mode_ne_packed _ _ _ _)
      by_cases k7 : c.kind = kindVector
      · have hvl : valueLevel D m i s = elementsLevel D (depthFor c.chunks) c.element s.p c.length 0 0 := by
          unfold valueLevel; simp [hc, hform, hz, k9, k7, kindVector, kindContainer]
        rw [hvl] at hp ⊢
        obtain ⟨ha, hb, hes, hle, hcnt⟩ := elements_packed D hN _ c.element s.p c.length 0 0 hp
        cases hen : D.node? c.element with
        | none => simp [hen] at hes; exact absurd rfl hes
        | some en =>
        simp only [hen, Option.getD_some] at hb hes hle
        have hvm := ChildBuild.vector_fixed D hN i c hc k7 hz en hen
        refine ⟨hcnt, s.p, c.memSize, hfits.2, by rw [ha], ?_, hspan⟩
        rw [ha, hb, ← hvm]
        have := Nat.mul_le_mul_left c.length hle
        omega
      · have hvl : valueLevel D m i s = packedLevel (depthFor c.chunks) s.p c.sszSize 0 0 := by
          unfold valueLevel; simp [hc, hform, hz, k9, k7]
        rw [hvl]
        have := flat_ssz_le_mem D hN i c hc ⟨k7, k9⟩
        exact ⟨rfl, s.p, c.memSize, hfits.2, Nat.le_refl _, by simp only [packedLevel]; omega, hspan⟩
  · rw [if_neg hform] at hsome hfits
    split at hsome
    rotate_left; · simp at hsome
    rename_i hv
    split at hsome
    rotate_left; · simp at hsome
    rename_i hvf
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    have hspan : ∀ q, Within s.p (u64At m s.p) q → slotSpan D m i s q := by
      intro q hq
      unfold slotSpan
      simp only [hform, if_false]
      exact hq
    by_cases k9 : c.kind = kindContainer
    · have hvl : valueLevel D m i s = fieldsLevel D (depthFor c.chunks) i s.p := by
        unfold valueLevel; simp [hc, hform, k9]
      rw [hvl] at hp; exact absurd hp (ChildSlot.fieldsLevel_mode_ne_packed _ _ _ _)
    have hvl : valueLevel D m i s =
        partLevel D (depthFor c.chunks) i (s.p + partOffset m (s.p + 8)) (partCount m (s.p + 8)) := by
      unfold valueLevel; simp [hc, hform, k9]
    rw [hvl] at hp ⊢
    obtain ⟨ha, hb, hcnt⟩ := part_packed D hN m _ i _ _ hp
    have hr : valueFuel D = (4 * D.nodesCount + 7) + 1 := by unfold valueFuel; omega
    rw [hr, readVar, hc] at hx
    simp only [Option.bind_some, bind, pure] at hx
    split at hx; · cases hx
    try rw [if_neg k9] at hx
    split at hx
    rotate_left; · cases hx
    rename_i hoff
    have hu := ChildRead.part_used D m _ _ _ _ _ _ hx
    refine ⟨hcnt, s.p, u64At m s.p, hfits.2, by rw [ha]; omega, by rw [ha]; omega, hspan⟩

/-- The packed data of a level for a valid slot lies inside the value's bytes, which
fit below 2^64, and its count is ceil(length / 32). -/
theorem packed_cover (D : Descriptor) (hN : AllValid D) (m : Memory) (i : Nat) (s : SlotRef)
    (hs : SlotValid D m i s) (hp : (valueLevel D m i s).mode = modePacked) :
    (valueLevel D m i s).count = ((valueLevel D m i s).b + 31) / 32 ∧
      ∃ x n, x + n ≤ 2 ^ 64 ∧ x ≤ (valueLevel D m i s).a ∧
        (valueLevel D m i s).a + (valueLevel D m i s).b ≤ x + n ∧ ∀ q, Within x n q → slotSpan D m i s q := by
  obtain ⟨hc, x, n, hx, h1, h2, h3⟩ := packed_cover_lt D hN m i s hs hp
  exact ⟨hc, x, n, Nat.le_of_lt hx, h1, h2, h3⟩

/-- Every slot `ssz_child_level` gives a child of a valid level that is not in POSITIONS mode has its
address below 2^64. -/
theorem child_p_lt (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hmp : L.mode ≠ modePositions)
    (hk : k < L.count) :
    (ChildSlot.childSlot (descriptorAt m d) m L k).2.p < 2 ^ 64 := by
  have hN : AllValid (descriptorAt m d) := by
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv; exact hN
  exact slot_p_lt _ hN m _ _ (ChildMain.child_slot m d i s L k hv hL hmode hmp hk).2.1

/-- The same for every level that is not packed and every leaf that is not a gap. -/
theorem child_p_lt_any (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hk : k < L.count)
    (hgap : childGap (descriptorAt m d) L k = false) :
    (ChildSlot.childSlot (descriptorAt m d) m L k).2.p < 2 ^ 64 := by
  have hN : AllValid (descriptorAt m d) := by
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv; exact hN
  exact slot_p_lt _ hN m _ _ (ChildPositions.child_slot_any m d i s L k hv hL hmode hk hgap).2.1

end Ssz.Proofs.Reference.MerkleWalkBounds

namespace Ssz.Proofs.Reference.MerkleWalkBounds.ValueLevel

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.ValueLevel
  Ssz.Proofs.Reference.MerkleWalkBounds

/- `ssz_value_level` on a packed level: the data fits, the 96-byte `level` lies apart
from it, so the length (`count × ssz_size` for elements) is below 2^64 − 95 and
`length + 31` is below 2^64; the count is ceil(length / 32). -/
theorem packed_nowrap (m : Memory) (a : Args) (he : spec.entry m a) (W : Level)
    (hW : valueLevel (D m a) m (nodeIndex m a) (slotRef m a) = W) (hp : W.mode = modePacked) :
    W.a + W.b ≤ 2 ^ 64 ∧ W.b + 96 ≤ 2 ^ 64 ∧ W.b + 31 < 2 ^ 64 ∧ W.count = (W.b + 31) / 32 := by
  obtain ⟨⟨hv, _⟩, _, _, _, hsv, _, hfl, _, _, hap⟩ := he
  have hN : MerkleSeq.AllValid (D m a) := by
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv; exact hN
  have hfl' : a.level + 96 ≤ 2 ^ 64 := hfl
  generalize D m a = DD at hN hsv hap hW
  generalize nodeIndex m a = ii at hsv hap hW
  generalize slotRef m a = ss at hsv hap hW
  generalize a.level = lv at hfl' hap
  rw [← hW] at hp
  obtain ⟨hcnt, x, n, hx, hxa, hab, hsp⟩ := packed_cover DD hN m ii ss hsv hp
  rw [hW] at hcnt hxa hab
  have hb := apart_bound x n lv 96 hx hfl' (by decide) (fun q hq => hap q (hsp q hq))
  exact ⟨by omega, by omega, by omega, hcnt⟩

end Ssz.Proofs.Reference.MerkleWalkBounds.ValueLevel

namespace Ssz.Proofs.Reference.MerkleWalkBounds.LevelLeaf

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.LevelLeaf
  Ssz.Proofs.Reference.MerkleWalkBounds

/-- `ssz_level_leaf` on a packed level: each copied byte `t` is inside the packed data
and its address `a + 32 × index + t` is below 2^64. -/
theorem copy_nowrap (m : Memory) (a : Args) (he : spec.entry m a) (hp : (L m a).mode = modePacked)
    (t : Nat) (ht : t < packedCopyCount (L m a) (idx m a)) :
    32 * idx m a + t < (L m a).b ∧ (L m a).a + 32 * idx m a + t < 2 ^ 64 := by
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hk, _⟩ := he
  have hN : MerkleSeq.AllValid (D m a) := by
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv; exact hN
  obtain ⟨hmo, hco, ha, hb, _⟩ := SubtreeContract.walkOf_same m _ _ hL.2
  rw [hmo] at hp
  obtain ⟨hcnt, x, n, hx, _, hab, _⟩ := packed_cover (D m a) hN m _ _ hL.1 hp
  have hk' : idx m a < ((L m a).b + 31) / 32 := by rw [hb, ← hcnt, ← hco]; exact hk
  have := packed_copy_le (L m a) (idx m a) hk'
  rw [ha, hb] at *
  omega

end Ssz.Proofs.Reference.MerkleWalkBounds.LevelLeaf

namespace Ssz.Proofs.Reference.MerkleWalkBounds.ChildLevel

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.ChildLevel
  Ssz.Proofs.Reference.MerkleWalkBounds

/- `ssz_child_level`: the child address of every mode is below 2^64. Fixed mode:
`b + index × c`; fields mode: the child slot's `p`, which `ChildSlot.childSlot_fields`
gives as `b + mem_offset`; variable mode: every scan value
`v` of an element and, before the last element, `v + size`. -/
theorem child_nowrap (m : Memory) (a : Args) (he : spec.entry m a) :
    ((L m a).mode = modeFixed → (L m a).b + idx m a * (L m a).c < 2 ^ 64) ∧
    ((L m a).mode = modeFields → (ChildSlot.childSlot (D m a) m (L m a) (idx m a)).2.p < 2 ^ 64) ∧
    ((L m a).mode = modeVariable → ∀ j, j < (L m a).count →
      walkFrom m j (L m a).b < 2 ^ 64 ∧
        (j + 1 < (L m a).count → walkFrom m j (L m a).b + u64At m (walkFrom m j (L m a).b) < 2 ^ 64)) := by
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hmode, hk, _⟩ := he
  have hD : D m a = descriptorAt m a.desc := rfl
  rw [hD] at hL ⊢
  generalize L m a = LL at hL hmode hk ⊢
  generalize idx m a = kk at hk ⊢
  have hp : ∀ j, j < LL.count → LL.mode ≠ modePositions →
      (ChildSlot.childSlot (descriptorAt m a.desc) m LL j).2.p < 2 ^ 64 :=
    fun j hj hmp => child_p_lt m a.desc a.node a.slot LL j hv hL hmode hmp hj
  refine ⟨fun hm => ?_, fun hm => hp _ hk (by rw [hm]; decide), fun hm j hj => ⟨?_, fun hj1 => ?_⟩⟩
  · have := hp _ hk (by rw [hm]; decide)
    rw [ChildSlot.childSlot_fixed _ m _ _ hm] at this
    exact this
  · have := hp _ hj (by rw [hm]; decide)
    rw [ChildSlot.childSlot_var _ m _ _ hm] at this
    exact this
  · have := hp _ hj1 (by rw [hm]; decide)
    rw [ChildSlot.childSlot_var _ m _ _ hm, MerkleLevels.walkFrom_add m j 1] at this
    exact this

/-- `ssz_child_level` in `SSZ_MODE_POSITIONS`, at a leaf that is not a gap: the child slot's `p`
(`b + mem_offset` of the field found) is below 2^64. -/
theorem child_nowrap_pos (m : Memory) (a : Args) (he : spec.entry m a) (hm : (L m a).mode = modePositions)
    (hgap : childGap (D m a) (L m a) (idx m a) = false) :
    (ChildSlot.childSlot (D m a) m (L m a) (idx m a)).2.p < 2 ^ 64 := by
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hmode, hk, _⟩ := he
  have hD : D m a = descriptorAt m a.desc := rfl
  rw [hD] at hgap hL ⊢
  exact child_p_lt_any m a.desc a.node a.slot (L m a) (idx m a) hv hL hmode hk hgap

end Ssz.Proofs.Reference.MerkleWalkBounds.ChildLevel
