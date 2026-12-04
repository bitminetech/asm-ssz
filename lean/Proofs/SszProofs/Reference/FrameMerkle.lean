import SszProofs.Reference.FrameValue
import SszProofs.Reference.ChildPositions

/-!
Frame lemmas, part 3a: the `Level` references `valueLevel`, `childLevel`, `walkFrom`,
`WalkOf` and `LevelOf`, and the view swap of every Merkle reference.

- `*_same`: a function of a view `D'` with `DescSame D D'` is the function of `D`.
- `SlotAgree m m' d i s`: a valid descriptor at `d` and a valid slot `s` of node `i` in
  `m`, and `m'` agrees with `m` on the descriptor's bytes and on the slot's bytes.
- Under `SlotAgree`: `valueLevel_frame`, `walk_frame`, `childLevel_frame`,
  `levelOf_frame` give the same results in `m'` as in `m`.
-/
namespace Ssz.Proofs.Reference.Frame

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.ChildSlot Ssz.Contract.L0

/-! ## View swap -/

section Swap

variable {D D' : Descriptor} (hD : DescSame D D')
include hD

theorem elementsLevel_same (depth e start count mixin length : Nat) :
    elementsLevel D' depth e start count mixin length = elementsLevel D depth e start count mixin length := by
  simp only [elementsLevel, hD.node, nodeAddr_same hD]

theorem lastPosition_same (n : TypeNode) : D'.lastPosition n = D.lastPosition n := by
  simp only [Descriptor.lastPosition, hD.field]

theorem fieldsLevel_same (depth i start : Nat) : fieldsLevel D' depth i start = fieldsLevel D depth i start := by
  simp only [fieldsLevel, hD.node, nodeAddr_same hD, lastPosition_same hD]

theorem partLevel_same (depth i part count : Nat) : partLevel D' depth i part count = partLevel D depth i part count := by
  simp only [partLevel, hD.node, fieldsLevel_same hD, elementsLevel_same hD]

theorem valueLevel_same (m : Memory) (i : Nat) (s : SlotRef) : valueLevel D' m i s = valueLevel D m i s := by
  simp only [valueLevel, hD.node, fieldsLevel_same hD, elementsLevel_same hD, partLevel_same hD]

theorem findPosition_same (idx : Nat) : ∀ r e, D'.findPosition idx e r = D.findPosition idx e r
  | 0, _ => rfl
  | r + 1, e => by
    simp only [Descriptor.findPosition, hD.field, findPosition_same idx r (e + 1)]

theorem positionField_same (n : TypeNode) (idx : Nat) : D'.positionField n idx = D.positionField n idx :=
  findPosition_same hD idx _ _

theorem childGap_same (L : Level) (k : Nat) : childGap D' L k = childGap D L k := by
  simp only [childGap, hD.node, nodeIndex_same hD, positionField_same hD]

theorem childSlot_same (m : Memory) (L : Level) (k : Nat) : childSlot D' m L k = childSlot D m L k := by
  simp only [childSlot, hD.node, hD.field, nodeIndex_same hD, positionField_same hD]

theorem childLevel_same (m : Memory) (L : Level) (k : Nat) : childLevel D' m L k = childLevel D m L k := by
  simp only [childLevel, hD.node, hD.field, nodeIndex_same hD, valueLevel_same hD, positionField_same hD]

theorem positionsOf_same (n : TypeNode) : D'.positionsOf n = D.positionsOf n := by
  simp only [Descriptor.positionsOf, Descriptor.fieldsOf, hD.field]

theorem levelRoot_same (m : Memory) : ∀ f L, levelRoot D' m f L = levelRoot D m f L
  | 0, _ => rfl
  | f + 1, L => by
    simp only [levelRoot, childLevel_same hD, childGap_same hD, positionsOf_same hD, nodeIndex_same hD,
      hD.node, levelRoot_same m f]

theorem leafRoot_same (m : Memory) (f : Nat) (L : Level) (k : Nat) : leafRoot D' m f L k = leafRoot D m f L k := by
  simp only [leafRoot, childLevel_same hD, childGap_same hD, levelRoot_same hD]

theorem subtreeRoot_same (m : Memory) (f : Nat) (L : Level) (lo depth : Nat) :
    subtreeRoot D' m f L lo depth = subtreeRoot D m f L lo depth := by
  unfold Reference.subtreeRoot
  have : leafRoot D' m f L = leafRoot D m f L := funext (leafRoot_same hD m f L)
  rw [this]

theorem workNeed_same (i : Nat) : workNeed D' i = workNeed D i := by
  unfold workNeed; rw [info_same hD, fuel_same hD]

theorem leafWorkNeed_same (i : Nat) : leafWorkNeed D' i = leafWorkNeed D i := by
  unfold leafWorkNeed; rw [workNeed_same hD, hD.node]

end Swap

/-! ## Memory frame of the `Level` references -/

theorem allValid_of {m : Memory} {d : Nat} (hv : DescriptorValid m d) : AllValid (descriptorAt m d) :=
  hv.2.2.2.2.2.2.2.2.1

theorem noEmpty_of {m : Memory} {d : Nat} (hv : DescriptorValid m d) : (descriptorAt m d).NoEmptyVector :=
  hv.2.2.2.2.2.2.2.2.2.2.2.1

/-- A valid descriptor at `d`, a valid slot `s` of node `i` in `m`, and `m'` agreeing with
`m` on the descriptor's bytes and on the slot's bytes. -/
structure SlotAgree (m m' : Memory) (d i : Nat) (s : SlotRef) : Prop where
  valid : DescriptorValid m d
  slot : SlotValid (descriptorAt m d) m i s
  desc : AgreeOn (descriptorBytes m d) m m'
  span : AgreeOn (slotSpan (descriptorAt m d) m i s) m m'

theorem SlotAgree.same {m m' : Memory} {d i : Nat} {s : SlotRef} (h : SlotAgree m m' d i s) :
    DescSame (descriptorAt m d) (descriptorAt m' d) := descSame_of_agree h.valid h.desc

theorem SlotAgree.slotSame {m m' : Memory} {d i : Nat} {s : SlotRef} (h : SlotAgree m m' d i s) :
    SlotSame (descriptorAt m d) (descriptorAt m' d) m m' i s := slot_frame_at h.valid h.desc h.slot h.span

/-- A slot inside the bytes of a slot that agrees also agrees. -/
theorem SlotAgree.sub {m m' : Memory} {d i : Nat} {s : SlotRef} (h : SlotAgree m m' d i s) (j : Nat) (t : SlotRef)
    (hv : SlotValid (descriptorAt m d) m j t)
    (hsub : ∀ p, slotSpan (descriptorAt m d) m j t p → slotSpan (descriptorAt m d) m i s p) :
    SlotAgree m m' d j t := ⟨h.valid, hv, h.desc, h.span.mono hsub⟩

/-- A nested slot's size header: at least 8 bytes (24 for every kind but a container),
and the slot's bytes are the value's size. -/
theorem nested_header (D : Descriptor) (hN : AllValid D) (m : Memory) (j : Nat) (s : SlotRef)
    (hf : s.form ≠ formPlace) (hv : SlotValid D m j s) :
    8 ≤ u64At m s.p ∧ s.p + u64At m s.p < 2 ^ 64 ∧ slotSpan D m j s = Within s.p (u64At m s.p) ∧
      (((D.node? j).getD default).kind ≠ kindContainer → 24 ≤ u64At m s.p) := by
  obtain ⟨hi, hsome, _, hfit⟩ := hv
  obtain ⟨n, hn⟩ := MerkleLinks.node_some D j hi
  obtain ⟨p, b, form⟩ := s
  simp only at hf ⊢
  have hx := hsome
  simp only [slotValue, hn, if_neg hf] at hx
  split at hx
  · rename_i hc
    split at hx
    · rename_i hle
      obtain ⟨h8, h24⟩ := var_vf D hN j n hn hc.1
      have hft : Fits p (u64At m p) ∧ p + u64At m p < 2 ^ 64 := by simpa [SlotFits, hn, hf] using hfit
      refine ⟨by omega, hft.2, ?_, ?_⟩
      · funext q; simp [slotSpan, hn, hf]
      · intro hk; simp only [hn, Option.getD_some] at hk; have := h24 hk; omega
    · simp at hx
  · simp at hx

/-- `valueLevel` reads only the slot's bytes. -/
theorem valueLevel_mem (D : Descriptor) (hN : AllValid D) {m m' : Memory} (i : Nat) (s : SlotRef)
    (hv : SlotValid D m i s) (ha : AgreeOn (slotSpan D m i s) m m') : valueLevel D m' i s = valueLevel D m i s := by
  obtain ⟨p, b, form⟩ := s
  by_cases hf : form = formPlace
  · subst hf
    obtain ⟨hi, _, _, hfit⟩ := hv
    obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hi
    by_cases hs0 : n.sszSize ≠ 0
    · simp [valueLevel, hn, hs0, formPlace]
    · have hss : n.sszSize = 0 := by omega
      have hft : Fits p 16 ∧ Fits (b + partOffset m p) (partUsed D m i (b + partOffset m p) (partCount m p)) ∧
          b + partOffset m p + partUsed D m i (b + partOffset m p) (partCount m p) < 2 ^ 64 := by
        simpa [SlotFits, hn, hss, formPlace] using hfit
      have h16 := sameBytes_of_agree (ha.mono fun q hq => by simp [slotSpan, hn, hss, formPlace]; exact Or.inl hq) hft.1
      have e1 : partOffset m' p = partOffset m p := u64At_same (sb_sub h16 (Nat.le_refl p) (by omega))
      have e2 : partCount m' p = partCount m p := u64_in h16 8 (by omega)
      simp [valueLevel, hn, hss, formPlace, e1, e2]
  · obtain ⟨h8, hft, hsp, h24⟩ := nested_header D hN m i ⟨p, b, form⟩ hf hv
    simp only at h8 hft hsp h24
    rw [hsp] at ha
    have hb := sameBytes_of_agree ha (by omega)
    obtain ⟨n, hn⟩ := MerkleLinks.node_some D i hv.1
    by_cases hk : n.kind = kindContainer
    · simp [valueLevel, hn, hf, hk]
    · have := h24 (by simp [hn]; exact hk)
      have e1 : partOffset m' (p + 8) = partOffset m (p + 8) := u64_in hb 8 (by omega)
      have e2 : partCount m' (p + 8) = partCount m (p + 8) := by
        show u64At m' (p + 8 + 8) = u64At m (p + 8 + 8)
        rw [show p + 8 + 8 = p + 16 by omega]
        exact u64_in hb 16 (by omega)
      simp [valueLevel, hn, hf, hk, e1, e2]

/-- `valueLevel` of an agreeing slot is the same in `m'`. -/
theorem valueLevel_frame {m m' : Memory} {d i : Nat} {s : SlotRef} (h : SlotAgree m m' d i s) :
    valueLevel (descriptorAt m' d) m' i s = valueLevel (descriptorAt m d) m i s := by
  rw [valueLevel_same h.same]
  exact valueLevel_mem _ (allValid_of h.valid) i s h.slot h.span

/-- The walk over the nested values of a variable-size level reads only the value's bytes. -/
theorem walk_frame {m m' : Memory} {d i : Nat} {s : SlotRef} (h : SlotAgree m m' d i s)
    (hm : (valueLevel (descriptorAt m d) m i s).mode = modeVariable) :
    ∀ k, k ≤ (valueLevel (descriptorAt m d) m i s).count →
      walkFrom m' k (valueLevel (descriptorAt m d) m i s).b = walkFrom m k (valueLevel (descriptorAt m d) m i s).b := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hc := ChildMain.child_of_slot m d i s k h.valid h.slot (by rw [hm]; decide) (by rw [hm]; decide) (by omega)
    dsimp only at hc
    obtain ⟨hcv, hcs⟩ := hc
    rw [childSlot_var _ m _ k hm] at hcv hcs
    obtain ⟨h8, hft, hsp, _⟩ := nested_header _ (allValid_of h.valid) m _ _ (by simp [formNested, formPlace]) hcv
    simp only at h8 hft hsp
    rw [hsp] at hcs
    have hb : SameBytes m m' (walkFrom m k (valueLevel (descriptorAt m d) m i s).b) 8 :=
      sameBytes_of_agree (h.span.mono fun q hq => hcs q (by unfold Within at hq ⊢; omega)) (by omega)
    rw [MerkleLevels.walkFrom_add m k 1, MerkleLevels.walkFrom_add m' k 1, ih']
    simp only [walkFrom]
    rw [u64At_same hb]

/-- The walk fields of a level the L0 entries accept: from the walk of its value. -/
theorem walk_of_levelOf {m : Memory} {D : Descriptor} {i : Nat} {s : SlotRef} {L : Level}
    (hL : LevelOf D m i s L) (k : Nat) :
    L.mode = modeVariable → L.walkI ≤ k → L.walkV = walkFrom m L.walkI L.b := by
  obtain ⟨hw0, hwv⟩ := MerkleLinks.value_wz D m i s
  rcases hL.2 with rfl | ⟨_, k', _, rfl⟩
  · intro hm _; rw [hw0, hwv hm]; rfl
  · intro _ _; rfl

/-- A level the L0 entries accept has the mode, count, `a` and `b` of its value's level. -/
theorem levelOf_shape {m : Memory} {D : Descriptor} {i : Nat} {s : SlotRef} {L : Level}
    (hL : LevelOf D m i s L) :
    L.mode = (valueLevel D m i s).mode ∧ L.count = (valueLevel D m i s).count ∧
      L.a = (valueLevel D m i s).a ∧ L.b = (valueLevel D m i s).b := by
  rcases hL.2 with rfl | ⟨_, k', _, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem walk_frame_level {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (hm : L.mode = modeVariable) :
    ∀ k, k ≤ L.count → walkFrom m' k L.b = walkFrom m k L.b := by
  obtain ⟨e1, e2, _, e4⟩ := levelOf_shape hL
  rw [e2, e4]; rw [e1] at hm
  exact walk_frame h hm

/-- `LevelOf` holds in `m'`. -/
theorem levelOf_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) : LevelOf (descriptorAt m' d) m' i s L := by
  refine ⟨slotValid_frame_at h.valid h.desc h.slot h.span, ?_⟩
  rw [valueLevel_frame h]
  rcases hL.2 with hEq | ⟨hm, k, hk, hEq⟩
  · exact Or.inl hEq
  · refine Or.inr ⟨hm, k, hk, ?_⟩
    rw [walk_frame h hm k (by omega)]; exact hEq

theorem childLevel_snd_var (D : Descriptor) (m : Memory) (L : Level) (k : Nat) (hm : L.mode = modeVariable)
    (hw : L.walkI ≤ k → L.walkV = walkFrom m L.walkI L.b) : (childLevel D m L k).2 = (k, walkFrom m k L.b) := by
  unfold childLevel
  rw [if_neg (by rw [hm]; decide), if_pos hm]
  by_cases hk : L.walkI ≤ k
  · simp only [hk, if_true]
    rw [hw hk, ← MerkleLevels.walkFrom_add, Nat.add_sub_cancel' hk]
  · simp only [hk, if_false, Nat.sub_zero]

/-- The child slot of a leaf of an accepted level is the same in `m'`. -/
theorem childSlot_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} {k : Nat} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (hk : k < L.count) :
    childSlot (descriptorAt m' d) m' L k = childSlot (descriptorAt m d) m L k := by
  rw [childSlot_same h.same]
  by_cases hm : L.mode = modeVariable
  · rw [childSlot_var _ m' _ k hm, childSlot_var _ m _ k hm, walk_frame_level h hL hm k (by omega)]
  · unfold childSlot
    simp only [hm, if_false]

/-- `ssz_child_level`'s reference is the same in `m'`, for every leaf of an accepted level. -/
theorem childLevel_frame {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} {k : Nat} (h : SlotAgree m m' d i s)
    (hL : LevelOf (descriptorAt m d) m i s L) (hmode : L.mode ≠ modePacked) (hk : k < L.count) :
    childLevel (descriptorAt m' d) m' L k = childLevel (descriptorAt m d) m L k := by
  have hw := walk_of_levelOf hL k
  have hwf := walk_frame_level h hL
  have hw' : L.mode = modeVariable → L.walkI ≤ k → L.walkV = walkFrom m' L.walkI L.b := by
    intro hm hle; rw [hw hm hle, hwf hm _ (by omega)]
  by_cases hg : childGap (descriptorAt m d) L k = true
  · have hg' : childGap (descriptorAt m' d) L k = true := by rw [childGap_same h.same]; exact hg
    rw [childLevel_gap _ m' L k hg', childLevel_gap _ m L k hg]
  have hg0 : childGap (descriptorAt m d) L k = false := by simpa using hg
  obtain ⟨_, hcv, hcs⟩ := ChildPositions.child_slot_any m d i s L k h.valid hL hmode hk hg0
  have hsub := h.sub _ _ hcv hcs
  rw [childLevel_same h.same]
  refine Prod.ext ?_ ?_
  · rw [ChildMain.childLevel_slot _ m' L k hg0 hw', ChildMain.childLevel_slot _ m L k hg0 hw,
      ← childSlot_same h.same m' L k, childSlot_frame h hL hk]
    exact valueLevel_mem _ (allValid_of h.valid) _ _ hcv hsub.span
  · by_cases hm : L.mode = modeVariable
    · rw [childLevel_snd_var _ m' L k hm (hw' hm), childLevel_snd_var _ m L k hm (hw hm), hwf hm k (by omega)]
    · rw [childLevel_walk_ne _ m' L k hm, childLevel_walk_ne _ m L k hm]

end Ssz.Proofs.Reference.Frame
