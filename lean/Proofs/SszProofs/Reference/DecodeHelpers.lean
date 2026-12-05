import SszReference.Reference.V010

/-!
Helper facts for relating the v0.1.0 stream decoder `V010.deser` to EthLib's
slice decoder `deserialize`: slices of the stream, little-endian reads, offset
spans, and EthLib's accumulating loops as `mapM`.
-/
namespace Ssz.Proofs.Reference.DecodeHelpers

open EthLib.Serialization.Ssz Ssz.Reference

/-- The `n` bytes of the stream at `pos`. -/
def slice (data : ByteArray) (pos n : Nat) : ByteArray := data.extract pos (pos + n)

/-- Agreement of one stream decode with EthLib's slice decode, from a position inside
the stream: the stream decode is EthLib's decode of the `scope` bytes at `pos` when
they exist, and refuses when they do not. Refusal codes are not compared. -/
def Eqn (d : Desc) (data : ByteArray) (pos scope : Nat) : Prop :=
  pos ≤ data.size → (V010.deser d data pos scope).toOption =
    if pos + scope ≤ data.size then (deserialize d (slice data pos scope)).toOption.map (·, pos + scope)
    else none

/-- Simp set for EthLib's `do` blocks in the `Except` monad. -/
macro "simp_except" : tactic =>
  `(tactic| simp_all [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    Except.toOption, Except.map])

theorem slice_size (data : ByteArray) (pos n : Nat) (h : pos + n ≤ data.size) :
    (slice data pos n).size = n := by
  rw [slice, ByteArray.size_extract]
  omega

/-- A slice of a slice is a slice of the stream. -/
theorem slice_slice (data : ByteArray) (pos n a k : Nat) (h : a + k ≤ n) :
    (slice data pos n).extract a (a + k) = slice data (pos + a) k := by
  simp only [slice, ByteArray.extract_extract]
  congr 1
  omega

theorem read_some (data : ByteArray) (pos n : Nat) (h : pos + n ≤ data.size) :
    V010.read data pos n = some (slice data pos n) := by
  simp [V010.read, h, slice]

theorem read_none (data : ByteArray) (pos n : Nat) (h : ¬pos + n ≤ data.size) :
    V010.read data pos n = none := by
  simp [V010.read, h]

theorem read_some_iff (data : ByteArray) (pos n : Nat) (b : ByteArray) :
    V010.read data pos n = some b ↔ pos + n ≤ data.size ∧ b = slice data pos n := by
  unfold V010.read
  by_cases h : pos + n ≤ data.size
  · simp [h, eq_comm, slice]
  · simp [h]

/-- `readUint` reads only its bytes: two arrays that agree on them give one number. -/
theorem readUint_congr (a b : ByteArray) (s₁ s₂ width : Nat)
    (h : ∀ i, i < width → a[s₁ + i]? = b[s₂ + i]?) :
    readUint a s₁ width = readUint b s₂ width := by
  unfold readUint
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  rw [h i hi]

/-- Bytes of a slice are bytes of the stream. -/
theorem slice_getElem? (data : ByteArray) (pos n i : Nat) (hi : i < n) (h : pos + n ≤ data.size) :
    (slice data pos n)[i]? = data[pos + i]? := by
  have hs : i < (slice data pos n).size := by rw [slice_size data pos n h]; exact hi
  have hd : pos + i < data.size := by omega
  rw [getElem?_pos (slice data pos n) i hs, getElem?_pos data (pos + i) hd]
  simp only [slice, ByteArray.getElem_extract]

/-- A number read inside a slice is the number read from the stream. -/
theorem readUint_slice (data : ByteArray) (pos n start width : Nat) (hw : start + width ≤ n)
    (h : pos + n ≤ data.size) :
    readUint (slice data pos n) start width = readUint data (pos + start) width := by
  apply readUint_congr
  intro i hi
  rw [slice_getElem? data pos n (start + i) (by omega) h, Nat.add_assoc]

/-! ## EthLib's loops as `mapM` -/

theorem deserializeEachFrom_eq (e : Desc) :
    ∀ (slices : List ByteArray) (acc : List Value),
      deserializeEachFrom e slices acc = (slices.mapM (deserialize e)).map (acc.reverse ++ ·)
  | [], acc => by
    rw [deserializeEachFrom]
    simp [List.mapM_nil, Except.map, pure, Except.pure]
  | s :: rest, acc => by
    rw [deserializeEachFrom, List.mapM_cons]
    simp only [bind, Except.bind]
    cases h : deserialize e s with
    | error err => simp [Except.map]
    | ok v =>
      simp only
      rw [deserializeEachFrom_eq e rest (v :: acc)]
      cases hr : rest.mapM (deserialize e) with
      | error err => simp [Except.map]
      | ok vs => simp [Except.map, pure, Except.pure]

theorem deserializeEach_eq (e : Desc) (slices : List ByteArray) :
    deserializeEach e slices = slices.mapM (deserialize e) := by
  rw [deserializeEach, deserializeEachFrom_eq]
  cases slices.mapM (deserialize e) <;> simp [Except.map]

/-! ## Offset spans -/

/-- The spans of EthLib and of v0.1.0 accept the same tables, with the same spans. -/
theorem offsetSpansFrom_eq (scope : Nat) :
    ∀ (offsets : List Nat) (acc : List Nat),
      (offsetSpansFrom offsets scope acc).toOption =
        ((V010.spans.go scope offsets).toOption).map (acc.reverse ++ ·)
  | [], acc => by simp [offsetSpansFrom, V010.spans.go, Except.toOption]
  | [s], acc => by
    simp only [offsetSpansFrom, V010.spans.go]
    split <;> simp [Except.toOption, List.reverse_cons]
  | s :: t :: rest, acc => by
    simp only [offsetSpansFrom, V010.spans.go]
    split
    · simp [Except.toOption]
    · rw [offsetSpansFrom_eq scope (t :: rest) ((t - s) :: acc)]
      cases V010.spans.go scope (t :: rest) <;> simp [Except.toOption, Except.map]

theorem offsetSpans_eq (offsets : List Nat) (scope : Nat) :
    (offsetSpans offsets scope).toOption = (V010.spans offsets scope).toOption := by
  rw [offsetSpans, offsetSpansFrom_eq]
  simp only [V010.spans, List.reverse_nil, List.nil_append]
  cases V010.spans.go scope offsets <;> simp [Except.toOption]

/-- Accepted spans: the offsets climb and end at the scope, each span the gap to the next. -/
theorem spans_go_ok (scope : Nat) :
    ∀ (offsets ss : List Nat), V010.spans.go scope offsets = .ok ss →
      ss.length = offsets.length ∧
      (∀ o, offsets.head? = some o → o + ss.sum = scope)
  | [], ss, h => by simp [V010.spans.go] at h; subst h; simp
  | [s], ss, h => by
    simp only [V010.spans.go] at h
    split at h
    · simp at h
    · simp only [Except.ok.injEq] at h; subst h
      refine ⟨rfl, ?_⟩
      intro o ho; simp at ho; subst ho; simp; omega
  | s :: t :: rest, ss, h => by
    simp only [V010.spans.go] at h
    split at h
    · simp at h
    · rename_i hts
      cases hr : V010.spans.go scope (t :: rest) with
      | error e => rw [hr] at h; simp [Except.map] at h
      | ok ss' =>
        rw [hr] at h
        simp only [Except.map, Except.ok.injEq] at h
        subst h
        obtain ⟨hl, hsum⟩ := spans_go_ok scope (t :: rest) ss' hr
        refine ⟨by simp [hl], ?_⟩
        intro o ho; simp at ho; subst ho
        have := hsum t rfl
        simp only [List.sum_cons]
        omega

end Ssz.Proofs.Reference.DecodeHelpers
