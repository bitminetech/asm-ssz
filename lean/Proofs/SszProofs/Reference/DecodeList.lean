import SszProofs.Reference.DecodeVector

/-!
Lists: the v0.1.0 stream decode of `List[e, l]` agrees with EthLib's slice decode,
given agreement for the element type.
-/
namespace Ssz.Proofs.Reference.DecodeList

open EthLib.Serialization.Ssz Ssz.Reference Ssz.Proofs.Reference.DecodeHelpers
  Ssz.Proofs.Reference.DecodeSeq Ssz.Proofs.Reference.DecodeSlices Ssz.Proofs.Reference.DecodeVector

theorem listSlices_empty (e : Desc) (l : Nat) (sl : ByteArray) (h : sl.size = 0) :
    (listSlices e (some l) sl).toOption = some [] := by
  unfold listSlices
  have big : ¬4294967296 ≤ sl.size := by omega
  simp only [ge_iff_le, DecodeBasic.pow32, if_neg big, bind, Except.bind, pure, Except.pure, h,
    beq_self_eq_true, if_true]
  rfl

theorem listSlices_fixed (e : Desc) (l w : Nat) (sl : ByteArray) (hw : e.fixedSize = some w) (hw0 : w ≠ 0)
    (h0 : sl.size ≠ 0) (small : sl.size < 2 ^ 32) :
    (listSlices e (some l) sl).toOption =
      if sl.size % w ≠ 0 then none
      else if l < sl.size / w then none
      else some ((List.range (sl.size / w)).map fun i => sl.extract (i * w) ((i + 1) * w)) := by
  unfold listSlices
  have big : ¬4294967296 ≤ sl.size := by omega
  have h0' : (sl.size == 0) = false := by simp [h0]
  have hw0' : (w == 0) = false := by simp [hw0]
  simp only [ge_iff_le, DecodeBasic.pow32, if_neg big, bind, Except.bind, pure, Except.pure, h0',
    Bool.false_eq_true, if_false, hw, hw0']
  by_cases hm : sl.size % w ≠ 0
  · have : (sl.size % w != 0) = true := by simp [hm]
    simp only [this, if_true]; rw [if_pos hm]; rfl
  · have : (sl.size % w != 0) = false := by simp at hm; simp [hm]
    simp only [this, Bool.false_eq_true, if_false]
    rw [if_neg hm]
    by_cases hl : l < sl.size / w
    · simp only [gt_iff_lt, hl, if_true]; rfl
    · simp only [gt_iff_lt, hl, if_false]; rfl

theorem listSlices_widthless (e : Desc) (l : Nat) (sl : ByteArray) (hw : e.fixedSize = some 0)
    (h0 : sl.size ≠ 0) (small : sl.size < 2 ^ 32) :
    (listSlices e (some l) sl).toOption = none := by
  unfold listSlices
  have big : ¬4294967296 ≤ sl.size := by omega
  have h0' : (sl.size == 0) = false := by simp [h0]
  simp only [ge_iff_le, DecodeBasic.pow32, if_neg big, bind, Except.bind, pure, Except.pure, h0',
    Bool.false_eq_true, if_false, hw, beq_self_eq_true, if_true]
  rfl

/-- The first offset of a list, and the checks EthLib and v0.1.0 make on it. -/
def FirstOk (l scope first : Nat) : Prop :=
  4 ≤ first ∧ first % 4 = 0 ∧ first ≤ scope ∧ first / 4 ≤ l

instance (l scope first : Nat) : Decidable (FirstOk l scope first) := by
  unfold FirstOk; infer_instance

theorem listSlices_var (e : Desc) (l : Nat) (sl : ByteArray) (hw : e.fixedSize = none)
    (h0 : sl.size ≠ 0) (small : sl.size < 2 ^ 32) :
    (listSlices e (some l) sl).toOption =
      if sl.size < 4 then none
      else if FirstOk l sl.size (readUint sl 0 4) then
        (offsetSpans (readOffsets sl (readUint sl 0 4 / 4)) sl.size).toOption.map fun ss =>
          List.zipWith (fun start span => sl.extract start (start + span)) (readOffsets sl (readUint sl 0 4 / 4)) ss
      else none := by
  unfold listSlices
  have big : ¬4294967296 ≤ sl.size := by omega
  have h0' : (sl.size == 0) = false := by simp [h0]
  simp only [ge_iff_le, DecodeBasic.pow32, if_neg big, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw, h0', Bool.false_eq_true, if_false, hw,
    show bytesPerOffset = 4 from rfl]
  by_cases h4 : sl.size < 4
  · rw [if_pos h4, if_pos h4]; rfl
  · rw [if_neg h4, if_neg h4]
    generalize readUint sl 0 4 = first
    unfold FirstOk
    by_cases a : first < 4
    · rw [if_pos a, if_neg (by omega)]; rfl
    · rw [if_neg a]
      by_cases b : first % 4 ≠ 0
      · have : (first % 4 != 0) = true := by simp; exact b
        simp only [this, if_true]; rw [if_neg (by omega)]; rfl
      · have : (first % 4 != 0) = false := by simp; omega
        simp only [this, Bool.false_eq_true, if_false]
        by_cases c : first > sl.size
        · simp only [c, if_true]; rw [if_neg (by omega)]; rfl
        · simp only [c, if_false]
          by_cases d : first / 4 > l
          · simp only [d, if_true]; rw [if_neg (by omega)]; rfl
          · simp only [d, if_false]
            rw [if_pos (by omega)]
            cases offsetSpans (readOffsets sl (first / 4)) sl.size <;> rfl

theorem list_empty (e : Desc) (l : Nat) (data : ByteArray) (pos : Nat) (hpos : pos ≤ data.size) :
    (deserialize (.list e l) (slice data pos 0)).toOption = some (.seq []) := by
  rw [list_toOption, listSlices_empty _ _ _ (slice_size data pos 0 (by omega))]
  rfl

theorem list_fixed_eqn (e : Desc) (l w : Nat) (hw : e.fixedSize = some w) (data : ByteArray)
    (small : data.size < 2 ^ 32) (helem : ∀ p s, Eqn e data p s) (pos scope : Nat) :
    Eqn (.list e l) data pos scope := by
  unfold Eqn
  intro hpos0
  rw [V010.deser]
  by_cases hs0 : scope = 0
  · subst hs0
    rw [if_pos rfl, if_pos (by omega), list_empty e l data pos hpos0]
    rfl
  · rw [if_neg hs0]
    simp only [hw]
    by_cases hw0 : w = 0
    · subst hw0
      rw [if_pos rfl]
      split
      · rename_i hfit
        rw [list_toOption, listSlices_widthless e l _ hw (by rw [slice_size data pos scope hfit]; exact hs0)
          (by rw [slice_size data pos scope hfit]; omega)]
        rfl
      · rfl
    · rw [if_neg hw0]
      by_cases hm : scope % w ≠ 0
      · rw [if_pos hm]
        split
        · rename_i hfit
          rw [list_toOption, listSlices_fixed e l w _ hw hw0 (by rw [slice_size data pos scope hfit]; exact hs0)
            (by rw [slice_size data pos scope hfit]; omega), slice_size data pos scope hfit, if_pos hm]
          rfl
        · rfl
      · rw [if_neg hm]
        by_cases hl : l < scope / w
        · rw [if_pos hl]
          split
          · rename_i hfit
            rw [list_toOption, listSlices_fixed e l w _ hw hw0 (by rw [slice_size data pos scope hfit]; exact hs0)
              (by rw [slice_size data pos scope hfit]; omega), slice_size data pos scope hfit, if_neg hm, if_pos hl]
            rfl
          · rfl
        · rw [if_neg hl, map_seq_toOption]
          have hsc : w * (scope / w) = scope := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega))
          have hsum : (List.replicate (scope / w) w).sum = scope := by rw [sum_replicate, hsc]
          by_cases hfit : pos + scope ≤ data.size
          · rw [readElems_eqn e data helem _ pos hpos0, hsum, if_pos hfit, if_pos hfit, list_toOption,
              listSlices_fixed e l w _ hw hw0 (by rw [slice_size data pos scope hfit]; exact hs0)
                (by rw [slice_size data pos scope hfit]; omega),
              slice_size data pos scope hfit, if_neg hm, if_neg hl]
            have hsl := fixed_slices data pos w (scope / w) (by rw [hsc]; exact hfit)
            rw [hsc] at hsl
            rw [hsl]
            simp only [Option.bind_some]
            cases (slicesOf data pos (List.replicate (scope / w) w)).mapM (deserialize e) <;> rfl
          · rw [if_neg hfit, readElems_short e data helem pos hpos0 _ (by rw [hsum]; omega)]
            rfl

/-- The offsets v0.1.0 reads for a list (the first, then the rest) are EthLib's. -/
theorem list_offsets (data : ByteArray) (pos scope first : Nat) (hfit : pos + scope ≤ data.size)
    (hf : readUint (slice data pos scope) 0 4 = first) (h4 : 4 ≤ first) (h4' : first % 4 = 0) (hle : first ≤ scope) :
    first :: (List.range (first / 4 - 1)).map (fun i => readUint (slice data (pos + 4) (4 * (first / 4 - 1))) (4 * i) 4) =
      readOffsets (slice data pos scope) (first / 4) := by
  unfold readOffsets
  obtain ⟨k, hk⟩ : ∃ k, first / 4 = k + 1 := ⟨first / 4 - 1, by omega⟩
  rw [hk, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.add_sub_cancel]
  rw [List.cons.injEq]
  constructor
  · rw [← hf]; rfl
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    simp only [Function.comp]
    rw [readUint_slice data (pos + 4) (4 * k) (4 * i) 4 (by omega) (by omega),
      readUint_slice data pos scope ((i + 1) * bytesPerOffset) bytesPerOffset
        (by show (i + 1) * 4 + 4 ≤ scope; omega) hfit]
    show readUint data (pos + 4 + 4 * i) 4 = readUint data (pos + (i + 1) * 4) 4
    rw [show pos + 4 + 4 * i = pos + (i + 1) * 4 by omega]

theorem list_var_eqn (e : Desc) (l : Nat) (hw : e.fixedSize = none) (data : ByteArray)
    (small : data.size < 2 ^ 32) (helem : ∀ p s, Eqn e data p s) (pos scope : Nat) :
    Eqn (.list e l) data pos scope := by
  unfold Eqn
  intro hpos0
  rw [V010.deser]
  by_cases hs0 : scope = 0
  · subst hs0
    rw [if_pos rfl, if_pos (by omega), list_empty e l data pos hpos0]
    rfl
  · rw [if_neg hs0]
    simp only [hw]
    by_cases h4 : scope < 4
    · rw [if_pos h4]
      split
      · rename_i hfit
        rw [list_toOption, listSlices_var e l _ hw (by rw [slice_size data pos scope hfit]; exact hs0)
          (by rw [slice_size data pos scope hfit]; omega), slice_size data pos scope hfit, if_pos h4]
        rfl
      · rfl
    · rw [if_neg h4]
      unfold V010.readOffsets
      by_cases hr1 : pos + 4 * 1 ≤ data.size
      · rw [read_some data pos (4 * 1) hr1]
        dsimp only
        have hfirst : ((List.range 1).map fun i => readUint (slice data pos (4 * 1)) (4 * i) 4).headD 0 =
            readUint data pos 4 := by
          simp only [List.range_one, List.map_cons, List.map_nil, List.headD_cons]
          rw [readUint_slice data pos (4 * 1) (4 * 0) 4 (by omega) hr1]
          rfl
        rw [hfirst]
        generalize hf : readUint data pos 4 = first
        by_cases a : first < 4
        · rw [if_pos a]
          split
          · rename_i hfit
            rw [list_toOption, listSlices_var e l _ hw (by rw [slice_size data pos scope hfit]; exact hs0)
              (by rw [slice_size data pos scope hfit]; omega), slice_size data pos scope hfit, if_neg h4,
              readUint_slice data pos scope 0 4 (by omega) hfit, show pos + 0 = pos from rfl, hf, if_neg (fun h => by
                unfold FirstOk at h; omega)]
            rfl
          · rfl
        · rw [if_neg a]
          by_cases b : first % 4 ≠ 0
          · rw [if_pos b]
            split
            · rename_i hfit
              rw [list_toOption, listSlices_var e l _ hw (by rw [slice_size data pos scope hfit]; exact hs0)
                (by rw [slice_size data pos scope hfit]; omega), slice_size data pos scope hfit, if_neg h4,
                readUint_slice data pos scope 0 4 (by omega) hfit, show pos + 0 = pos from rfl, hf, if_neg (fun h => by
                  unfold FirstOk at h; omega)]
              rfl
            · rfl
          · rw [if_neg b]
            by_cases c : scope < first
            · rw [if_pos c]
              split
              · rename_i hfit
                rw [list_toOption, listSlices_var e l _ hw (by rw [slice_size data pos scope hfit]; exact hs0)
                  (by rw [slice_size data pos scope hfit]; omega), slice_size data pos scope hfit, if_neg h4,
                  readUint_slice data pos scope 0 4 (by omega) hfit, show pos + 0 = pos from rfl, hf, if_neg (fun h => by
                    unfold FirstOk at h; omega)]
                rfl
              · rfl
            · rw [if_neg c]
              by_cases d : l < first / 4
              · rw [if_pos d]
                split
                · rename_i hfit
                  rw [list_toOption, listSlices_var e l _ hw (by rw [slice_size data pos scope hfit]; exact hs0)
                    (by rw [slice_size data pos scope hfit]; omega), slice_size data pos scope hfit, if_neg h4,
                    readUint_slice data pos scope 0 4 (by omega) hfit, show pos + 0 = pos from rfl, hf, if_neg (fun h => by
                      unfold FirstOk at h; omega)]
                  rfl
                · rfl
              · rw [if_neg d]
                by_cases hr2 : pos + 4 + 4 * (first / 4 - 1) ≤ data.size
                · rw [read_some data (pos + 4) (4 * (first / 4 - 1)) hr2]
                  dsimp only
                  by_cases hfit : pos + scope ≤ data.size
                  · rw [if_pos hfit, list_toOption, listSlices_var e l _ hw
                      (by rw [slice_size data pos scope hfit]; exact hs0)
                      (by rw [slice_size data pos scope hfit]; omega), slice_size data pos scope hfit, if_neg h4,
                      readUint_slice data pos scope 0 4 (by omega) hfit, show pos + 0 = pos from rfl, hf,
                      if_pos (show FirstOk l scope first by unfold FirstOk; omega)]
                    rw [← list_offsets data pos scope first hfit
                      (by rw [readUint_slice data pos scope 0 4 (by omega) hfit, show pos + 0 = pos from rfl, hf])
                      (by omega) (by omega) (by omega)]
                    generalize List.map (fun i => readUint (slice data (pos + 4) (4 * (first / 4 - 1))) (4 * i) 4)
                      (List.range (first / 4 - 1)) = rest
                    unfold V010.spans
                    cases hs : V010.spans.go scope (first :: rest) with
                    | error f => rw [spans_toOption_error _ _ f hs]; rfl
                    | ok ss =>
                      rw [spans_toOption_ok _ _ ss hs]
                      simp only [Option.map_some, Option.bind_some]
                      rw [map_seq_toOption, body_loop e data helem pos scope first (first :: rest) ss hs rfl hfit]
                      cases (List.zipWith (fun start span => (slice data pos scope).extract start (start + span))
                        (first :: rest) ss).mapM (deserialize e) <;> rfl
                  · rw [if_neg hfit]
                    generalize List.map (fun i => readUint (slice data (pos + 4) (4 * (first / 4 - 1))) (4 * i) 4)
                      (List.range (first / 4 - 1)) = rest
                    unfold V010.spans
                    cases hs : V010.spans.go scope (first :: rest) with
                    | error f => rfl
                    | ok ss =>
                      have hsum := (spans_go_ok scope (first :: rest) ss hs).2 first rfl
                      show ((V010.readElems e data (pos + first) ss).map _).toOption = none
                      rw [map_seq_toOption, readElems_short e data helem (pos + first) (by omega) ss (by omega)]
                      rfl
                · rw [read_none data (pos + 4) (4 * (first / 4 - 1)) hr2]
                  show none = _
                  rw [if_neg (by omega)]
      · rw [read_none data pos (4 * 1) hr1]
        show none = _
        rw [if_neg (by omega)]

end Ssz.Proofs.Reference.DecodeList
