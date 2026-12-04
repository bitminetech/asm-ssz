import SszProofs.Reference.ChildFields

/-!
The child slot lemma. For every level that the L0 entries accept (`LevelOf`) and
every leaf `k` of a level that is not packed, the slot `childSlot` that
`ssz_child_level` passes to `ssz_value_level`:
- gives the child level (`childLevel` is `valueLevel` of the child slot);
- is a valid slot (`SlotValid`: the value reads, `SlotAligned`, `SlotFits`);
- has its bytes inside the parent's bytes, so `ApartFromValue` carries to it.
-/
namespace Ssz.Proofs.Reference.ChildMain

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleLevels Ssz.Proofs.Reference.MerklePart Ssz.Proofs.Reference.MerkleFixed
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleVar Ssz.Proofs.Reference.ChildBuild
  Ssz.Proofs.Reference.ChildRead Ssz.Proofs.Reference.ChildSlot Ssz.Proofs.Reference.ChildFields
  Ssz.Contract.L0

/-- The child slots of a part of a variable-size type. -/
theorem part_child (D : Descriptor) (m : Memory) (hN : AllValid D) (hne : D.NoEmptyVector)
    (r i a cap cnt : Nat) (x : Value) (hr : readPart D m r i a cap cnt = some x) (hrv : r ≤ valueFuel D)
    (ha8 : a % 8 = 0) (hfit : a + partUsed D m i a cnt < 2 ^ 64) (hsp : NonSpine D i) (depth k : Nat)
    (hmode : (partLevel D depth i a cnt).mode ≠ modePacked) (hk : k < (partLevel D depth i a cnt).count) :
    ChildOk D m (partLevel D depth i a cnt) k a (partUsed D m i a cnt) := by
  cases r with
  | zero => simp [readPart] at hr
  | succ r =>
  cases hn : D.node? i with
  | none => rw [readPart, hn] at hr; cases hr
  | some n =>
  rw [readPart_succ D m r i a cap cnt n hn] at hr
  split at hr; · cases hr
  rw [partLevel_eq D depth i a cnt n hn] at hmode hk ⊢
  by_cases k9 : n.kind = kindContainer
  · rw [if_pos k9] at hmode hk ⊢
    have k4 : n.kind ≠ kindByteList := by rw [k9]; decide
    have k6 : n.kind ≠ kindBitList := by rw [k9]; decide
    have k7 : ¬(n.kind = kindList ∨ n.kind = kindVector) := by rw [k9]; decide
    rw [if_neg k4, if_neg k6, if_neg k7, if_pos k9] at hr
    split at hr
    rotate_left; · cases hr
    cases hq : readNested D m r i a cap with
    | none => rw [hq] at hr; cases hr
    | some y =>
    obtain ⟨y1, y2⟩ := y
    rw [hq] at hr
    obtain ⟨r', n', hr', hn', hs, _, hvf, _, hvar⟩ := nested_facts D m r i a cap y1 y2 hq
    rw [hn] at hn'; cases hn'
    have hpu : partUsed D m i a cnt = u64At m a := by
      unfold partUsed; simp only [hn, Option.getD_some]; rw [if_neg k4, if_neg k6, if_pos k9]
    rw [hpu] at hfit ⊢
    rw [fieldsLevel_count D depth i a n hn (hsp n hn k9)] at hk
    rw [← hs] at hfit ⊢
    exact fields_child D m hN hne r' i a y2 y1 n hn k9 (hsp n hn k9) hvar (by omega) ha8 hfit hvf depth k hk
  rw [if_neg k9] at hmode hk ⊢
  by_cases k4 : n.kind = kindByteList
  · rw [if_pos k4] at hmode; exact absurd rfl hmode
  by_cases k6 : n.kind = kindBitList
  · rw [if_neg k4, if_pos k6] at hmode; exact absurd rfl hmode
  rw [if_neg k4, if_neg k6] at hmode hk ⊢
  by_cases k7 : n.kind = kindList ∨ n.kind = kindVector
  · rw [if_neg k4, if_neg k6, if_pos k7] at hr
    cases hen : D.node? n.element with
    | none => rw [hen] at hr; cases hr
    | some en =>
    rw [hen, Option.bind_some] at hr
    have hpu : partUsed D m i a cnt = elemsUsed m en a cnt := by
      unfold partUsed elemsUsed; simp only [hn, hen, Option.getD_some]; rw [if_neg k4, if_neg k6, if_neg k9]
    rw [hpu] at hfit ⊢
    split at hr; · cases hr
    split at hr; · cases hr
    have hfix : en.sszSize ≠ 0 → ∃ vs, (List.range cnt).mapM
        (fun k => readFixed D m r n.element (a + k * en.memSize)) = some vs := by
      intro hes
      rw [if_pos hes] at hr
      split at hr
      · obtain ⟨vs, hvs, _⟩ := Option.map_eq_some_iff.mp hr; exact ⟨vs, hvs⟩
      · cases hr
    have hvar : en.sszSize = 0 → ∃ vs, readNestedSeq D m r n.element a cap cnt = some vs := by
      intro hes
      rw [if_neg (by omega)] at hr
      obtain ⟨vs, hvs, _⟩ := Option.map_eq_some_iff.mp hr; exact ⟨vs, hvs⟩
    by_cases kl : n.kind = kindList
    · rw [if_pos kl] at hmode hk ⊢
      exact elems_child D m r n.element a cap cnt en hen (by omega) ha8 hfix hvar hfit depth 1 cnt k hmode hk
    · rw [if_neg kl] at hmode hk ⊢
      exact elems_child D m r n.element a cap cnt en hen (by omega) ha8 hfix hvar hfit depth 0 0 k hmode hk
  · rw [if_neg k4, if_neg k6, if_neg k7, if_neg k9] at hr; cases hr

/-- The child slots of a value with a size header. -/
theorem var_child (D : Descriptor) (m : Memory) (hN : AllValid D) (hne : D.NoEmptyVector)
    (r i v s : Nat) (x : Value) (n : TypeNode) (hn : D.node? i = some n) (hr : readVar D m r i v s = some x)
    (hrv : r ≤ valueFuel D) (hv8 : v % 8 = 0) (hfit : v + s < 2 ^ 64) (hvf : n.valueFixed ≤ s)
    (hsp : NonSpine D i) (q form : Nat) (hform : form ≠ formPlace) (k : Nat)
    (hmode : (valueLevel D m i ⟨v, q, form⟩).mode ≠ modePacked)
    (hk : k < (valueLevel D m i ⟨v, q, form⟩).count) :
    ChildOk D m (valueLevel D m i ⟨v, q, form⟩) k v s := by
  rw [valueLevel_top D m i v q form n hn hform] at hmode hk ⊢
  by_cases k9 : n.kind = kindContainer
  · rw [if_pos k9] at hmode hk ⊢
    rw [fieldsLevel_count D _ i v n hn (hsp n hn k9)] at hk
    exact fields_child D m hN hne r i v s x n hn k9 (hsp n hn k9) hr hrv hv8 hfit hvf _ k hk
  rw [if_neg k9] at hmode hk ⊢
  cases r with
  | zero => simp [readVar] at hr
  | succ r =>
  rw [readVar, hn] at hr
  simp only [Option.bind_some, bind, pure] at hr
  split at hr; · cases hr
  try (rw [if_neg k9] at hr)
  split at hr
  rotate_left; · cases hr
  rename_i hc
  have hu := part_used D m r _ _ _ _ _ hr
  have := part_child D m hN hne r i _ _ _ x hr (by omega) (by omega) (by omega) hsp _ k hmode hk
  exact childOk_mono D m _ k _ _ v s this (by omega) (by omega)

/-- Every field record of a container part gives a valid slot inside the part's bytes
(progressive or not). -/
theorem part_fields (D : Descriptor) (m : Memory) (hN : AllValid D) (hne : D.NoEmptyVector)
    (r i a cap cnt : Nat) (x : Value) (hr : readPart D m r i a cap cnt = some x) (hrv : r ≤ valueFuel D)
    (ha8 : a % 8 = 0) (hfit : a + partUsed D m i a cnt < 2 ^ 64) (n : TypeNode) (hn : D.node? i = some n)
    (hco : n.kind = kindContainer) :
    ∃ fs, D.fieldsOf n = some fs ∧ ∀ k (hk : k < fs.length),
      SlotOk D m (fs[k].node, ⟨a + fs[k].memOffset, a, formPlace⟩) a (partUsed D m i a cnt) := by
  cases r with
  | zero => simp [readPart] at hr
  | succ r =>
  rw [readPart_succ D m r i a cap cnt n hn] at hr
  split at hr; · cases hr
  have k4 : n.kind ≠ kindByteList := by rw [hco]; decide
  have k6 : n.kind ≠ kindBitList := by rw [hco]; decide
  have k7 : ¬(n.kind = kindList ∨ n.kind = kindVector) := by rw [hco]; decide
  simp only [if_neg k4, if_neg k6, if_neg k7, if_pos hco] at hr
  split at hr
  rotate_left; · cases hr
  cases hq : readNested D m r i a cap with
  | none => rw [hq] at hr; cases hr
  | some y =>
  obtain ⟨y1, y2⟩ := y
  rw [hq] at hr
  obtain ⟨r', n', hr', hn', hs, _, hvf, _, hvar⟩ := nested_facts D m r i a cap y1 y2 hq
  rw [hn] at hn'; cases hn'
  have hpu : partUsed D m i a cnt = u64At m a := by
    unfold partUsed; simp only [hn, Option.getD_some]; rw [if_neg k4, if_neg k6, if_pos hco]
  rw [hpu] at hfit ⊢
  rw [← hs] at hfit ⊢
  exact fields_slots D m hN hne r' i a y2 y1 n hn hco hvar (by omega) ha8 hfit hvf

/-- The valid slot of a container node: its level is its fields level at some start `st`, and
every field record gives a valid slot `(f.node, ⟨st + f.memOffset, st, formPlace⟩)` whose bytes lie
inside the container's bytes (progressive or not). -/
theorem container_slots (m : Memory) (d i : Nat) (s : SlotRef) (hv : DescriptorValid m d)
    (hs : SlotValid (descriptorAt m d) m i s) (n : TypeNode) (hn : (descriptorAt m d).node? i = some n)
    (hco : n.kind = kindContainer) :
    ∃ st fs, valueLevel (descriptorAt m d) m i s = fieldsLevel (descriptorAt m d) (depthFor n.chunks) i st ∧
      (descriptorAt m d).fieldsOf n = some fs ∧ ∀ k (hk : k < fs.length),
        SlotValid (descriptorAt m d) m fs[k].node ⟨st + fs[k].memOffset, st, formPlace⟩ ∧
        ∀ q, slotSpan (descriptorAt m d) m fs[k].node ⟨st + fs[k].memOffset, st, formPlace⟩ q →
          slotSpan (descriptorAt m d) m i s q := by
  obtain ⟨_, _, _, _, _, _, _, _, hN, _, _, hne, _⟩ := hv
  generalize descriptorAt m d = D at hN hne hs hn ⊢
  obtain ⟨hi, hsome, hal, hfits⟩ := hs
  obtain ⟨p, b, form⟩ := s
  unfold slotValue at hsome
  rw [hn] at hsome
  simp only at hsome
  by_cases hf : form = formPlace
  · subst hf
    rw [if_pos rfl] at hsome
    by_cases hz : n.sszSize ≠ 0
    · rw [if_pos hz] at hsome
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
      have hft : Fits p n.memSize ∧ p + n.memSize < 2 ^ 64 := by simpa [SlotFits, hn, hz] using hfits
      obtain ⟨fs, hfs, h⟩ := fixed_fields D m hN _ i p x hx (Nat.le_refl _) n hn hft.2 hco
      refine ⟨p, fs, ?_, hfs, fun k hk => ⟨(h k hk).1, fun q hq => ?_⟩⟩
      · rw [valueLevel_place D m i p b n hn hz, if_pos hco]
      · have := (h k hk).2 q hq
        simpa [slotSpan, hn, hz] using this
    · rw [if_neg hz] at hsome
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
      have hal' : p % 8 = 0 ∧ b % 8 = 0 ∧ partOffset m p % 8 = 0 := by
        simpa [SlotAligned, hn, hz] using hal
      have hft : Fits p 16 ∧ Fits (b + partOffset m p) (partUsed D m i (b + partOffset m p) (partCount m p)) ∧
          b + partOffset m p + partUsed D m i (b + partOffset m p) (partCount m p) < 2 ^ 64 := by
        simpa [SlotFits, hn, hz] using hfits
      obtain ⟨fs, hfs, h⟩ := part_fields D m hN hne _ i _ _ _ x hx (Nat.le_refl _) (by omega) hft.2.2 n hn hco
      refine ⟨b + partOffset m p, fs, ?_, hfs, fun k hk => ⟨(h k hk).1, fun q hq => ?_⟩⟩
      · have hW : valueLevel D m i ⟨p, b, formPlace⟩ =
            partLevel D (depthFor n.chunks) i (b + partOffset m p) (partCount m p) := by
          simp [valueLevel, hn, show n.sszSize = 0 by omega]
        rw [hW, partLevel_eq D _ i _ _ n hn, if_pos hco]
      · have h1 := (h k hk).2 q hq
        have h2 : slotSpan D m i ⟨p, b, formPlace⟩ q ↔
            (Within p 16 q ∨ Within (b + partOffset m p) (partUsed D m i (b + partOffset m p) (partCount m p)) q) := by
          simp [slotSpan, hn, show n.sszSize = 0 by omega]
        exact h2.mpr (Or.inr h1)
  · rw [if_neg hf] at hsome
    split at hsome
    rotate_left; · simp at hsome
    rename_i hc
    split at hsome
    rotate_left; · simp at hsome
    rename_i hvf
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    have hp8 : p % 8 = 0 := by
      have : ¬(form = formPlace ∧ n.sszSize ≠ 0) := fun h => hf h.1
      simp only [SlotAligned, hn, Option.getD_some] at hal
      rw [if_neg this] at hal
      exact hal.1
    have hft : Fits p (u64At m p) ∧ p + u64At m p < 2 ^ 64 := by simpa [SlotFits, hn, hf] using hfits
    obtain ⟨fs, hfs, h⟩ := fields_slots D m hN hne _ i p _ x n hn hco hx (Nat.le_refl _) hp8 hft.2 hvf
    refine ⟨p, fs, ?_, hfs, fun k hk => ⟨(h k hk).1, fun q hq => ?_⟩⟩
    · rw [MerkleVar.valueLevel_top D m i p b form n hn hf, if_pos hco]
    · have := (h k hk).2 q hq
      simpa [slotSpan, hn, hf] using this

/-- `ssz_child_level` builds the child level as `ssz_value_level` of the child slot (at a gap
there is no child slot: `hgap`). -/
theorem childLevel_slot (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (hgap : childGap D L k = false)
    (hw : L.mode = modeVariable → L.walkI ≤ k → L.walkV = walkFrom m L.walkI L.b) :
    (childLevel D m L k).1 = valueLevel D m (childSlot D m L k).1 (childSlot D m L k).2 := by
  by_cases h1 : L.mode = modeFixed
  · unfold childLevel childSlot; rw [if_pos h1, if_pos h1]
  by_cases h2 : L.mode = modeVariable
  · rw [MerkleLinks.childLevel_var D m L k h2 (hw h2), childSlot_var D m L k h2]
  by_cases h3 : L.mode = modePositions
  · obtain ⟨f, hf⟩ := positionField_of_not_gap D L k h3 hgap
    rw [childLevel_pos D m L k h3 f hf, childSlot_pos D m L k h3 f hf]
  · unfold childLevel childSlot
    simp only [if_neg h1, if_neg h2, if_neg h3]

/-- The child slot lemma: the child level, a valid child slot, and its bytes inside the
parent's bytes. -/
theorem child_slot (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hmp : L.mode ≠ modePositions)
    (hk : k < L.count) :
    (childLevel (descriptorAt m d) m L k).1 =
        valueLevel (descriptorAt m d) m (childSlot (descriptorAt m d) m L k).1 (childSlot (descriptorAt m d) m L k).2 ∧
      SlotValid (descriptorAt m d) m (childSlot (descriptorAt m d) m L k).1 (childSlot (descriptorAt m d) m L k).2 ∧
      ∀ p, slotSpan (descriptorAt m d) m (childSlot (descriptorAt m d) m L k).1 (childSlot (descriptorAt m d) m L k).2 p →
        slotSpan (descriptorAt m d) m i s p := by
  obtain ⟨_, _, _, _, _, _, _, _, hN, _, _, hne, _⟩ := hv
  generalize descriptorAt m d = D at hN hne hL ⊢
  obtain ⟨⟨hi, hsome, hal, hfits⟩, hw⟩ := hL
  obtain ⟨hw0, hwv⟩ := MerkleLinks.value_wz D m i s
  -- The walk fields do not change the child slot.
  have hsame : childSlot D m L k = childSlot D m (valueLevel D m i s) k ∧
      L.mode = (valueLevel D m i s).mode ∧ L.count = (valueLevel D m i s).count := by
    rcases hw with rfl | ⟨_, k', _, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨by unfold childSlot; rfl, rfl, rfl⟩
  have hwalk : L.mode = modeVariable → L.walkI ≤ k → L.walkV = walkFrom m L.walkI L.b := by
    rcases hw with rfl | ⟨_, k', _, rfl⟩
    · intro hm _; rw [hw0, hwv hm]; rfl
    · intro _ _; rfl
  refine ⟨childLevel_slot D m L k (childGap_of_ne D L k hmp) hwalk, ?_⟩
  rw [hsame.1]
  have hnsp : NonSpine D i := nonSpine_of_mode D m i s (by rw [← hsame.2.1]; exact hmp)
  rw [hsame.2.1] at hmode
  rw [hsame.2.2] at hk
  suffices h : ∃ R0 R1, ChildOk D m (valueLevel D m i s) k R0 R1 ∧ ∀ p, Within R0 R1 p → slotSpan D m i s p by
    obtain ⟨R0, R1, ⟨h1, h2⟩, h3⟩ := h
    exact ⟨h1, fun p hp => h3 p (h2 p hp)⟩
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
  obtain ⟨p, b, form⟩ := s
  unfold slotValue at hsome
  rw [hn] at hsome
  simp only at hsome
  by_cases hf : form = formPlace
  · subst hf
    rw [if_pos rfl] at hsome
    by_cases hs : n.sszSize ≠ 0
    · rw [if_pos hs] at hsome
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
      have hft : Fits p n.memSize ∧ p + n.memSize < 2 ^ 64 := by simpa [SlotFits, hn, hs] using hfits
      refine ⟨p, n.memSize, fixed_child D m hN _ i p b x hx (Nat.le_refl _) n hn hft.2 (hnsp n hn) k hmode hk, ?_⟩
      intro q hq; simpa [slotSpan, hn, hs] using hq
    · rw [if_neg hs] at hsome
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
      have hal' : p % 8 = 0 ∧ b % 8 = 0 ∧ partOffset m p % 8 = 0 := by
        simpa [SlotAligned, hn, hs] using hal
      have hft : Fits p 16 ∧ Fits (b + partOffset m p) (partUsed D m i (b + partOffset m p) (partCount m p)) ∧
          b + partOffset m p + partUsed D m i (b + partOffset m p) (partCount m p) < 2 ^ 64 := by
        simpa [SlotFits, hn, hs] using hfits
      have hW : valueLevel D m i ⟨p, b, formPlace⟩ =
          partLevel D (depthFor n.chunks) i (b + partOffset m p) (partCount m p) := by
        simp [valueLevel, hn, show n.sszSize = 0 by omega]
      rw [hW] at hmode hk ⊢
      refine ⟨_, _, part_child D m hN hne _ i _ _ _ x hx (Nat.le_refl _) (by omega) hft.2.2 hnsp _ k hmode hk, ?_⟩
      intro q hq
      have : slotSpan D m i ⟨p, b, formPlace⟩ q ↔
          (Within p 16 q ∨ Within (b + partOffset m p) (partUsed D m i (b + partOffset m p) (partCount m p)) q) := by
        simp [slotSpan, hn, show n.sszSize = 0 by omega]
      exact this.mpr (Or.inr hq)
  · rw [if_neg hf] at hsome
    split at hsome
    rotate_left; · simp at hsome
    rename_i hc
    split at hsome
    rotate_left; · simp at hsome
    rename_i hvf
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    have hp8 : p % 8 = 0 := by
      have : ¬(form = formPlace ∧ n.sszSize ≠ 0) := fun h => hf h.1
      simp only [SlotAligned, hn, Option.getD_some] at hal
      rw [if_neg this] at hal
      exact hal.1
    have hft : Fits p (u64At m p) ∧ p + u64At m p < 2 ^ 64 := by simpa [SlotFits, hn, hf] using hfits
    refine ⟨p, u64At m p, var_child D m hN hne _ i p _ x n hn hx (Nat.le_refl _) hp8 hft.2 hvf hnsp b form hf k hmode hk, ?_⟩
    intro q hq; simpa [slotSpan, hn, hf] using hq

/-- The child level is a level of the child slot (`LevelOf`), so `ssz_level_leaf` meets the
`LevelOf` entry of `ssz_level_root`, and `ssz_build_proof` that of `ssz_subtree_root`. -/
theorem child_levelOf (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hmp : L.mode ≠ modePositions)
    (hk : k < L.count) :
    LevelOf (descriptorAt m d) m (childSlot (descriptorAt m d) m L k).1 (childSlot (descriptorAt m d) m L k).2
      (childLevel (descriptorAt m d) m L k).1 := by
  obtain ⟨h1, h2, _⟩ := child_slot m d i s L k hv hL hmode hmp hk
  exact ⟨h2, Or.inl h1⟩

/-- A buffer apart from the parent's value is apart from the child's value. -/
theorem child_apart (m : Memory) (d i : Nat) (s : SlotRef) (L : Level) (k : Nat) (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hmp : L.mode ≠ modePositions)
    (hk : k < L.count) (w n : Nat)
    (ha : ApartFromValue (descriptorAt m d) m i s w n) :
    ApartFromValue (descriptorAt m d) m (childSlot (descriptorAt m d) m L k).1 (childSlot (descriptorAt m d) m L k).2 w n := by
  obtain ⟨_, _, h3⟩ := child_slot m d i s L k hv hL hmode hmp hk
  exact fun p hp => ha p (h3 p hp)

/-- The child slot lemma from a valid slot alone, for the walks that build no `Level`
(`ssz_encode_value`, `ssz_decode_value`): the children of a value are the leaves of
its `valueLevel`. -/
theorem child_of_slot (m : Memory) (d i : Nat) (s : SlotRef) (k : Nat) (hv : DescriptorValid m d)
    (hs : SlotValid (descriptorAt m d) m i s)
    (hmode : (valueLevel (descriptorAt m d) m i s).mode ≠ modePacked)
    (hmp : (valueLevel (descriptorAt m d) m i s).mode ≠ modePositions)
    (hk : k < (valueLevel (descriptorAt m d) m i s).count) :
    let c := childSlot (descriptorAt m d) m (valueLevel (descriptorAt m d) m i s) k
    SlotValid (descriptorAt m d) m c.1 c.2 ∧ ∀ p, slotSpan (descriptorAt m d) m c.1 c.2 p →
      slotSpan (descriptorAt m d) m i s p := by
  obtain ⟨_, h2, h3⟩ := child_slot m d i s _ k hv ⟨hs, Or.inl rfl⟩ hmode hmp hk
  exact ⟨h2, h3⟩

end Ssz.Proofs.Reference.ChildMain
