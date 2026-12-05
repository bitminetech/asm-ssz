import SszProofs.Reference.DecodeSlices

/-!
Vectors: the v0.1.0 stream decode of `Vector[e, n]` (`n` not 0) agrees with
EthLib's slice decode, given agreement for the element type.
-/
namespace Ssz.Proofs.Reference.DecodeVector

open EthLib.Serialization.Ssz Ssz.Reference Ssz.Proofs.Reference.DecodeHelpers
  Ssz.Proofs.Reference.DecodeSeq Ssz.Proofs.Reference.DecodeSlices

theorem sum_replicate (n w : Nat) : (List.replicate n w).sum = w * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.mul_succ]
    omega

/-- A loop whose spans run past the end of the stream refuses. -/
theorem readElems_short (e : Desc) (data : ByteArray) (helem : ∀ p s, Eqn e data p s)
    (pos : Nat) (hpos : pos ≤ data.size) (ss : List Nat) (hshort : data.size < pos + ss.sum) :
    (V010.readElems e data pos ss).toOption = none := by
  rw [readElems_eqn e data helem ss pos hpos, if_neg (by omega)]

/-- The result of a vector decode, as the stream method maps it. -/
theorem map_seq_toOption (r : Except V010.Fault (List Value × Nat)) :
    (r.map fun (vs, p) => (Value.seq vs, p)).toOption = r.toOption.map fun (vs, p) => (Value.seq vs, p) := by
  cases r <;> rfl

theorem vector_fixed_eqn (e : Desc) (n w : Nat) (hw : e.fixedSize = some w) (data : ByteArray)
    (small : data.size < 2 ^ 32) (helem : ∀ p s, Eqn e data p s) (hn : n ≠ 0) (pos scope : Nat) :
    Eqn (.vector e n) data pos scope := by
  unfold Eqn
  intro hpos0
  rw [V010.deser]
  simp only [hw]
  by_cases hs : scope = w * n
  · rw [if_neg (by omega)]
    subst hs
    rw [map_seq_toOption]
    have hsum : (List.replicate n w).sum = w * n := sum_replicate n w
    by_cases hfit : pos + w * n ≤ data.size
    · rw [readElems_eqn e data helem _ pos (by omega), hsum, if_pos hfit, if_pos hfit,
        vector_toOption, vectorSlices_fixed e n w _ hw (by rw [slice_size data pos _ hfit]; omega),
        slice_size data pos _ hfit, if_pos rfl, fixed_slices data pos w n hfit]
      simp only [Option.bind_some]
      cases (slicesOf data pos (List.replicate n w)).mapM (deserialize e) <;> rfl
    · rw [if_neg hfit]
      rw [readElems_short e data helem pos hpos0 _ (by rw [hsum]; omega)]
      rfl
  · rw [if_pos (by omega)]
    split
    · rename_i hfit
      rw [vector_toOption, vectorSlices_fixed e n w _ hw (by rw [slice_size data pos _ hfit]; omega),
        slice_size data pos _ hfit, if_neg hs]
      rfl
    · rfl

/-- The offsets v0.1.0 reads from the stream are the offsets EthLib reads from the slice. -/
theorem offsets_eq (data : ByteArray) (pos scope n : Nat) (hn : 4 * n ≤ scope) (hfit : pos + scope ≤ data.size) :
    (List.range n).map (fun i => readUint (slice data pos (4 * n)) (4 * i) 4) =
      readOffsets (slice data pos scope) n := by
  unfold readOffsets
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  rw [readUint_slice data pos (4 * n) (4 * i) 4 (by omega) (by omega),
    readUint_slice data pos scope (i * bytesPerOffset) bytesPerOffset (by show i * 4 + 4 ≤ scope; omega) hfit]
  congr 1
  show pos + 4 * i = pos + i * 4
  omega

/-- From the accepted spans of a table whose first offset is `o`, v0.1.0's loop and
EthLib's slices agree. -/
theorem body_loop (e : Desc) (data : ByteArray) (helem : ∀ p s, Eqn e data p s) (pos scope o : Nat)
    (offsets ss : List Nat) (hspans : V010.spans.go scope offsets = .ok ss) (ho : offsets.head? = some o)
    (hfit : pos + scope ≤ data.size) :
    (V010.readElems e data (pos + o) ss).toOption =
      ((List.zipWith (fun start span => (slice data pos scope).extract start (start + span)) offsets ss).mapM
        (deserialize e)).toOption.map (·, pos + scope) := by
  have hsum := (spans_go_ok scope offsets ss hspans).2 o ho
  have h1 : pos + o + ss.sum = pos + scope := by omega
  rw [readElems_eqn e data helem ss (pos + o) (by omega), h1, if_pos hfit,
    offset_slices data pos scope hfit offsets ss o hspans ho]

/-- A table of `n` (not 0) offsets read from the stream starts with its first offset. -/
theorem head_of_range (n : Nat) (hn : n ≠ 0) (f : Nat → Nat) :
    ((List.range n).map f).head? = some (f 0) := by
  cases n with
  | zero => exact absurd rfl hn
  | succ n => simp [List.range_succ_eq_map]

theorem vectorSlices_var (e : Desc) (n : Nat) (sl : ByteArray) (hw : e.fixedSize = none) (hn : n ≠ 0)
    (small : sl.size < 2 ^ 32) :
    (vectorSlices e n sl).toOption =
      if sl.size < n * 4 then none
      else if (readOffsets sl n).headD 0 = n * 4 then
        (offsetSpans (readOffsets sl n) sl.size).toOption.map fun ss =>
          List.zipWith (fun start span => sl.extract start (start + span)) (readOffsets sl n) ss
      else none := by
  unfold vectorSlices
  have big : ¬4294967296 ≤ sl.size := by omega
  have hn' : (n == 0) = false := by simp [hn]
  simp only [ge_iff_le, DecodeBasic.pow32, if_neg big, hw, bind, Except.bind, pure, Except.pure]
  by_cases hl : sl.size < n * 4
  · rw [if_pos hl, if_pos (show sl.size < n * bytesPerOffset from hl)]; rfl
  · rw [if_neg hl, if_neg (show ¬sl.size < n * bytesPerOffset from hl)]
    simp only [hn', Bool.false_eq_true, if_false]
    by_cases hf : (readOffsets sl n).headD 0 = n * 4
    · have hne : ((readOffsets sl n).headD 0 != n * bytesPerOffset) = false := by
        simp only [bne_eq_false_iff_eq]; exact hf
      rw [if_pos hf]
      simp only [hne, Bool.false_eq_true, if_false]
      cases offsetSpans (readOffsets sl n) sl.size <;> rfl
    · have hne : ((readOffsets sl n).headD 0 != n * bytesPerOffset) = true := by
        simp only [bne_iff_ne, ne_eq]; exact hf
      rw [if_neg hf]
      simp only [hne, if_true]
      rfl

theorem spans_toOption_ok (offs : List Nat) (scope : Nat) (ss : List Nat)
    (h : V010.spans.go scope offs = .ok ss) : (offsetSpans offs scope).toOption = some ss := by
  rw [offsetSpans_eq]; unfold V010.spans; rw [h]; rfl

theorem spans_toOption_error (offs : List Nat) (scope : Nat) (f : Nat)
    (h : V010.spans.go scope offs = .error f) : (offsetSpans offs scope).toOption = none := by
  rw [offsetSpans_eq]; unfold V010.spans; rw [h]; rfl

theorem vector_var_eqn (e : Desc) (n : Nat) (hw : e.fixedSize = none) (data : ByteArray)
    (small : data.size < 2 ^ 32) (helem : ∀ p s, Eqn e data p s) (hn : n ≠ 0) (pos scope : Nat) :
    Eqn (.vector e n) data pos scope := by
  unfold Eqn
  intro hpos0
  rw [V010.deser]
  simp only [hw]
  by_cases hfit : pos + scope ≤ data.size
  · have hsz := slice_size data pos scope hfit
    rw [if_pos hfit, vector_toOption, vectorSlices_var e n _ hw hn (by rw [hsz]; omega), hsz]
    by_cases hlow : scope < n * 4
    · rw [if_pos hlow, if_pos hlow]; rfl
    · rw [if_neg hlow, if_neg hlow]
      unfold V010.readOffsets
      rw [read_some data pos (4 * n) (by omega)]
      dsimp only
      rw [offsets_eq data pos scope n (by omega) hfit]
      generalize hoffs : readOffsets (slice data pos scope) n = offs
      have hlen : offs.length = n := by rw [← hoffs]; simp [readOffsets]
      by_cases hf : offs.headD 0 = n * 4
      · rw [if_neg (by omega), if_pos hf]
        have hho : offs.head? = some (4 * n) := by
          cases offs with
          | nil => simp at hlen; exact absurd hlen.symm hn
          | cons o rest => simp at hf ⊢; omega
        cases hs : V010.spans.go scope offs with
        | error f =>
          have := spans_toOption_error offs scope f hs
          unfold V010.spans; rw [hs, this]; rfl
        | ok ss =>
          have := spans_toOption_ok offs scope ss hs
          unfold V010.spans; rw [hs, this]
          simp only [Option.map_some, Option.bind_some]
          rw [map_seq_toOption, body_loop e data helem pos scope (4 * n) offs ss hs hho hfit]
          cases (List.zipWith (fun start span => (slice data pos scope).extract start (start + span)) offs ss).mapM
            (deserialize e) <;> rfl
      · rw [if_pos (by omega), if_neg hf]; rfl
  · rw [if_neg hfit]
    by_cases hlow : scope < n * 4
    · rw [if_pos hlow]; rfl
    · rw [if_neg hlow]
      unfold V010.readOffsets
      by_cases hread : pos + 4 * n ≤ data.size
      · rw [read_some data pos (4 * n) hread]
        dsimp only
        generalize hoffs : List.map (fun i => readUint (slice data pos (4 * n)) (4 * i) 4) (List.range n) = offs
        have hlen : offs.length = n := by rw [← hoffs]; simp
        split
        · rfl
        · rename_i hf
          unfold V010.spans
          cases hs : V010.spans.go scope offs with
          | error f => rfl
          | ok ss =>
            have hho : offs.head? = some (4 * n) := by
              cases offs with
              | nil => simp at hlen; exact absurd hlen.symm hn
              | cons o rest => simp at hf ⊢; omega
            have hsum := (spans_go_ok scope offs ss hs).2 (4 * n) hho
            have hl := (spans_go_ok scope offs ss hs).1
            show ((V010.readElems e data (pos + 4 * n) ss).map _).toOption = none
            rw [map_seq_toOption, readElems_short e data helem _ hread ss (by omega)]
            rfl
      · rw [read_none data pos (4 * n) hread]; rfl

end Ssz.Proofs.Reference.DecodeVector
