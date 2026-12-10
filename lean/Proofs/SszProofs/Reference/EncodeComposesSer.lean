import SszProofs.Reference.EncodeComposesPasses

/-!
EthLib's `serialize` taken apart for each kind of type that a descriptor names, the
v0.1.0 encoder `V010Encode.serialize` for each kind (`vser_*`), and the layout with no
offset check (`raw`) with the verdict of a value (`Enc`, `enc_*`).
-/
namespace Ssz.Proofs.Reference.EncodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

theorem ser_byteVector (len : Nat) (data bytes : ByteArray)
    (h : EthLib.Serialization.Ssz.serialize (.byteVector len) (.bytes data) = .ok bytes) : bytes = data := by
  rw [EthLib.Serialization.Ssz.serialize] at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [Except.ok.injEq] at h; exact h.symm

theorem ser_byteList (len : Nat) (data bytes : ByteArray)
    (h : EthLib.Serialization.Ssz.serialize (.byteList len) (.bytes data) = .ok bytes) : bytes = data := by
  rw [EthLib.Serialization.Ssz.serialize] at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [Except.ok.injEq] at h; exact h.symm

theorem ser_bitVector (len : Nat) (bits : Array Bool) (bytes : ByteArray)
    (h : EthLib.Serialization.Ssz.serialize (.bitVector len) (.bits bits) = .ok bytes) :
    bytes = packBits bits ((len + 7) / 8) := by
  rw [EthLib.Serialization.Ssz.serialize] at h
  split at h
  · simp only [Except.ok.injEq] at h; exact h.symm
  · cases h

theorem ser_bitList (len : Nat) (bits : Array Bool) (bytes : ByteArray)
    (h : EthLib.Serialization.Ssz.serialize (.bitList len) (.bits bits) = .ok bytes) :
    bytes = packBitsDelimited bits := by
  rw [EthLib.Serialization.Ssz.serialize] at h
  split at h
  · simp only [Except.ok.injEq] at h; exact h.symm
  · cases h

theorem ser_seq_parts (ed : Desc) (vs : List Value) (bytes : ByteArray)
    (h : (do let parts ← serializeEach ed vs; assembleSequence ed parts : Except Err ByteArray) = .ok bytes) :
    ∃ parts, serializeEach ed vs = .ok parts ∧ assembleSequence ed parts = .ok bytes := by
  simp only [bind, Except.bind] at h
  cases hp : serializeEach ed vs with
  | error _ => rw [hp] at h; cases h
  | ok parts => rw [hp] at h; exact ⟨parts, rfl, h⟩

theorem ser_vector (ed : Desc) (N : Nat) (vs : List Value) (bytes : ByteArray)
    (h : EthLib.Serialization.Ssz.serialize (.vector ed N) (.seq vs) = .ok bytes) :
    ∃ parts, serializeEach ed vs = .ok parts ∧ assembleSequence ed parts = .ok bytes := by
  rw [EthLib.Serialization.Ssz.serialize] at h
  split at h
  · exact ser_seq_parts ed vs bytes h
  · cases h

theorem ser_list (ed : Desc) (N : Nat) (vs : List Value) (bytes : ByteArray)
    (h : EthLib.Serialization.Ssz.serialize (.list ed N) (.seq vs) = .ok bytes) :
    ∃ parts, serializeEach ed vs = .ok parts ∧ assembleSequence ed parts = .ok bytes := by
  rw [EthLib.Serialization.Ssz.serialize] at h
  split at h
  · exact ser_seq_parts ed vs bytes h
  · cases h

theorem ser_progList (ed : Desc) (vs : List Value) (bytes : ByteArray)
    (h : EthLib.Serialization.Ssz.serialize (.progressiveList ed none) (.seq vs) = .ok bytes) :
    ∃ parts, serializeEach ed vs = .ok parts ∧ assembleSequence ed parts = .ok bytes := by
  rw [EthLib.Serialization.Ssz.serialize] at h
  simp only [boundCheck, bind, Except.bind] at h
  cases hp : serializeEach ed vs with
  | error _ => rw [hp] at h; cases h
  | ok parts => rw [hp] at h; exact ⟨parts, rfl, h⟩

theorem ser_progContainer (active : List Bool) (names : List String) (ds : List Desc) (vs : List Value)
    (bytes : ByteArray)
    (h : EthLib.Serialization.Ssz.serialize (.progressiveContainer active names ds) (.seq vs) = .ok bytes) :
    ∃ parts, serializeFields ds vs = .ok parts ∧ assembleStruct ds parts = .ok bytes := by
  rw [EthLib.Serialization.Ssz.serialize] at h
  simp only [bind, Except.bind] at h
  cases hp : serializeFields ds vs with
  | error _ => rw [hp] at h; cases h
  | ok parts => rw [hp] at h; exact ⟨parts, rfl, h⟩

theorem ser_container (names : List String) (ds : List Desc) (vs : List Value) (bytes : ByteArray)
    (h : EthLib.Serialization.Ssz.serialize (.container names ds) (.seq vs) = .ok bytes) :
    ∃ parts, serializeFields ds vs = .ok parts ∧ assembleStruct ds parts = .ok bytes := by
  rw [EthLib.Serialization.Ssz.serialize] at h
  simp only [bind, Except.bind] at h
  cases hp : serializeFields ds vs with
  | error _ => rw [hp] at h; cases h
  | ok parts => rw [hp] at h; exact ⟨parts, rfl, h⟩

/-- A struct's layout: each part with its field type's fixedness. -/
theorem assembleStruct_eq (ds : List Desc) (parts : List ByteArray) (bytes : ByteArray)
    (h : assembleStruct ds parts = .ok bytes) :
    bytes = headZ (List.zipWith Prod.mk (ds.map Desc.isFixed) parts).length
        (headWidth (List.zipWith Prod.mk (ds.map Desc.isFixed) parts)) (List.zipWith Prod.mk (ds.map Desc.isFixed) parts) ++
      bodiesOfFrom (List.zipWith Prod.mk (ds.map Desc.isFixed) parts) .empty :=
  assemble_eq _ _ _ h

theorem isFixed_vector (ed : Desc) (N : Nat) : (Desc.vector ed N).isFixed = ed.isFixed := by
  simp [Desc.isFixed, Desc.fixedSize]

theorem fieldsFixed_some : ∀ (ds : List Desc), (∀ d ∈ ds, d.isFixed = true) → (Desc.fieldsFixedSize ds).isSome = true
  | [], _ => rfl
  | d :: ds, h => by
    have h1 := h d (by simp)
    have h2 := fieldsFixed_some ds (fun x hx => h x (by simp [hx]))
    simp only [Desc.isFixed] at h1
    rw [Desc.fieldsFixedSize]
    cases hd : d.fixedSize with
    | none => rw [hd] at h1; cases h1
    | some w =>
      cases hr : Desc.fieldsFixedSize ds with
      | none => rw [hr] at h2; cases h2
      | some w' => rfl

theorem fieldsFixed_none : ∀ (ds : List Desc), (∃ d ∈ ds, d.isFixed = false) → Desc.fieldsFixedSize ds = none
  | [], h => by simp at h
  | d :: ds, h => by
    rw [Desc.fieldsFixedSize]
    by_cases h0 : d.isFixed = false
    · simp only [Desc.isFixed, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h0
      rw [h0]
    · obtain ⟨x, hx, hxf⟩ := h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd hxf h0
      · rw [fieldsFixed_none ds ⟨x, hx, hxf⟩]
        cases d.fixedSize <;> rfl

theorem isFixed_container_true (names : List String) (ds : List Desc) (h : ∀ d ∈ ds, d.isFixed = true) :
    (Desc.container names ds).isFixed = true := by
  simp only [Desc.isFixed, Desc.fixedSize]; exact fieldsFixed_some ds h

theorem isFixed_container_false (names : List String) (ds : List Desc) (h : ∃ d ∈ ds, d.isFixed = false) :
    (Desc.container names ds).isFixed = false := by
  simp only [Desc.isFixed, Desc.fixedSize]; rw [fieldsFixed_none ds h]; rfl

theorem isFixed_of_basic (d : Desc) (h : d.isBasic = true) : d.isFixed = true := by
  cases d <;> simp_all [Desc.isBasic, Desc.isFixed, Desc.fixedSize]

/-! ## Width sums -/

theorem hw_sum : ∀ (sl : Slots) (ws : List Nat), sl.length = ws.length →
    (∀ j (h₁ : j < sl.length) (h₂ : j < ws.length), (if sl[j].1 then sl[j].2.size else 4) = ws[j]) →
    headWidth sl = ws.sum
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (b, p) :: sl, w :: ws, hl, hk => by
    rw [hw_cons, List.sum_cons, hw_sum sl ws (by simpa using hl)
      (fun j h₁ h₂ => hk (j + 1) (by simpa using h₁) (by simpa using h₂))]
    have := hk 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at this
    rw [this]

theorem bw_inline : ∀ (sl : Slots), (∀ x ∈ sl, x.1 = true) → bodyWidth sl = 0
  | [], _ => rfl
  | (b, p) :: sl, h => by
    have hb : b = true := h (b, p) (by simp)
    subst hb
    rw [bw_cons, bw_inline sl (fun x hx => h x (by simp [hx]))]; simp

theorem foldl_concat_size (w : Nat) : ∀ (parts : List ByteArray) (acc : ByteArray),
    (∀ x ∈ parts, x.size = w) → (parts.foldl (fun t p => t ++ p) acc).size = acc.size + parts.length * w
  | [], acc, _ => by simp
  | p :: ps, acc, h => by
    rw [List.foldl_cons, foldl_concat_size w ps (acc ++ p) (fun x hx => h x (by simp [hx])),
      ByteArray.size_append, h p (by simp)]
    simp [Nat.succ_mul]; omega

/-! ## The v0.1.0 encoder for each kind -/

theorem vser_basic (d : Desc) (v : Value) (b : ByteArray) (hb : d.isBasic = true)
    (h : EthLib.Serialization.Ssz.serialize d v = .ok b) : V010Encode.serialize d v = .ok b := by
  cases d <;> simp [Desc.isBasic] at hb
  · cases v <;> simp only [EthLib.Serialization.Ssz.serialize, reduceCtorEq] at h
    simp only [V010Encode.serialize]
    simp only [Except.ok.injEq] at h ⊢; exact h
  · cases v <;> simp only [EthLib.Serialization.Ssz.serialize, reduceCtorEq] at h
    simp only [V010Encode.serialize]
    split at h
    · rename_i hf; rw [if_pos hf]
      simp only [Except.ok.injEq] at h ⊢; exact h
    · cases h

theorem vser_byteVector (len : Nat) (data : ByteArray) (h : data.size = len) :
    V010Encode.serialize (.byteVector len) (.bytes data) = .ok data := by
  simp [V010Encode.serialize, h]

theorem vser_byteList (len : Nat) (data : ByteArray) (h : data.size ≤ len) :
    V010Encode.serialize (.byteList len) (.bytes data) = .ok data := by
  simp [V010Encode.serialize, h]

theorem vser_bitVector (len : Nat) (bits : Array Bool) (h : bits.size = len) :
    V010Encode.serialize (.bitVector len) (.bits bits) = .ok (packBits bits ((len + 7) / 8)) := by
  simp [V010Encode.serialize, h]

theorem vser_bitList (len : Nat) (bits : Array Bool) (h : bits.size ≤ len) :
    V010Encode.serialize (.bitList len) (.bits bits) = .ok (packBitsDelimited bits) := by
  simp [V010Encode.serialize, h]

theorem vser_progressiveBitList (l : Option Nat) (bits : Array Bool) :
    V010Encode.serialize (.progressiveBitList l) (.bits bits) = .ok (packBitsDelimited bits) := by
  simp [V010Encode.serialize]

/-- A progressive list whose elements have the verdicts `oks` and the bytes `parts`. -/
theorem vser_progressiveList (ed : Desc) (l : Option Nat) (vs : List Value) (parts : List ByteArray)
    (oks : List Bool) (hpl : parts.length = vs.length) (hol : oks.length = vs.length)
    (hk : ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length) (h₃ : k < oks.length),
      V010Encode.serialize ed vs[k] = verdict oks[k] parts[k]) :
    V010Encode.serialize (.progressiveList ed l) (.seq vs) =
      verdict (offsetsOk (headWidth (parts.map fun p => (ed.isFixed, p))) (parts.map fun p => (ed.isFixed, p)) &&
        oks.all id) (seqLayout ed.isFixed parts) := by
  rw [V010Encode.serialize, serializeEach_verdict ed vs parts oks hpl hol hk]
  exact seq_verdict ed parts oks

/-- A vector whose elements have the verdicts `oks` and the bytes `parts`. -/
theorem vser_vector (ed : Desc) (N : Nat) (vs : List Value) (parts : List ByteArray) (oks : List Bool)
    (hN : vs.length = N) (hpl : parts.length = vs.length) (hol : oks.length = vs.length)
    (hk : ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length) (h₃ : k < oks.length),
      V010Encode.serialize ed vs[k] = verdict oks[k] parts[k]) :
    V010Encode.serialize (.vector ed N) (.seq vs) =
      verdict (offsetsOk (headWidth (parts.map fun p => (ed.isFixed, p))) (parts.map fun p => (ed.isFixed, p)) &&
        oks.all id) (seqLayout ed.isFixed parts) := by
  rw [V010Encode.serialize, if_pos hN, serializeEach_verdict ed vs parts oks hpl hol hk]
  exact seq_verdict ed parts oks

/-- A list whose elements have the verdicts `oks` and the bytes `parts`. -/
theorem vser_list (ed : Desc) (N : Nat) (vs : List Value) (parts : List ByteArray) (oks : List Bool)
    (hN : vs.length ≤ N) (hpl : parts.length = vs.length) (hol : oks.length = vs.length)
    (hk : ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length) (h₃ : k < oks.length),
      V010Encode.serialize ed vs[k] = verdict oks[k] parts[k]) :
    V010Encode.serialize (.list ed N) (.seq vs) =
      verdict (offsetsOk (headWidth (parts.map fun p => (ed.isFixed, p))) (parts.map fun p => (ed.isFixed, p)) &&
        oks.all id) (seqLayout ed.isFixed parts) := by
  rw [V010Encode.serialize, if_pos hN, serializeEach_verdict ed vs parts oks hpl hol hk]
  exact seq_verdict ed parts oks

/-- A container whose fields have the verdicts `oks` and the bytes `parts`. -/
theorem vser_container (names : List String) (ds : List Desc) (vs : List Value) (parts : List ByteArray)
    (oks : List Bool) (hdl : ds.length = vs.length) (hpl : parts.length = vs.length)
    (hol : oks.length = vs.length)
    (hk : ∀ k (h₀ : k < ds.length) (h₁ : k < vs.length) (h₂ : k < parts.length) (h₃ : k < oks.length),
      V010Encode.serialize ds[k] vs[k] = verdict oks[k] parts[k]) :
    V010Encode.serialize (.container names ds) (.seq vs) =
      verdict (offsetsOk (headWidth (List.zipWith Prod.mk (ds.map Desc.isFixed) parts))
          (List.zipWith Prod.mk (ds.map Desc.isFixed) parts) && oks.all id)
        (headZ (List.zipWith Prod.mk (ds.map Desc.isFixed) parts).length
            (headWidth (List.zipWith Prod.mk (ds.map Desc.isFixed) parts))
            (List.zipWith Prod.mk (ds.map Desc.isFixed) parts) ++
          bodiesOfFrom (List.zipWith Prod.mk (ds.map Desc.isFixed) parts) .empty) := by
  rw [V010Encode.serialize, serializeFields_verdict ds vs parts oks hdl hpl hol hk]
  cases h : oks.all id
  · simp [verdict]
  · simp only [if_true, Bool.and_true]
    exact layout_eq _ _

/-- A container whose fields have the verdicts `oks` and the bytes `parts`. -/
theorem vser_progressiveContainer (active : List Bool) (names : List String) (ds : List Desc) (vs : List Value) (parts : List ByteArray)
    (oks : List Bool) (hdl : ds.length = vs.length) (hpl : parts.length = vs.length)
    (hol : oks.length = vs.length)
    (hk : ∀ k (h₀ : k < ds.length) (h₁ : k < vs.length) (h₂ : k < parts.length) (h₃ : k < oks.length),
      V010Encode.serialize ds[k] vs[k] = verdict oks[k] parts[k]) :
    V010Encode.serialize (.progressiveContainer active names ds) (.seq vs) =
      verdict (offsetsOk (headWidth (List.zipWith Prod.mk (ds.map Desc.isFixed) parts))
          (List.zipWith Prod.mk (ds.map Desc.isFixed) parts) && oks.all id)
        (headZ (List.zipWith Prod.mk (ds.map Desc.isFixed) parts).length
            (headWidth (List.zipWith Prod.mk (ds.map Desc.isFixed) parts))
            (List.zipWith Prod.mk (ds.map Desc.isFixed) parts) ++
          bodiesOfFrom (List.zipWith Prod.mk (ds.map Desc.isFixed) parts) .empty) := by
  rw [V010Encode.serialize, serializeFields_verdict ds vs parts oks hdl hpl hol hk]
  cases h : oks.all id
  · simp [verdict]
  · simp only [if_true, Bool.and_true]
    exact layout_eq _ _

/-! ## The bytes without the offset check

`raw` lays a value out as the v0.1.0 encoder does, with every offset reduced modulo 2^32
and no refusal. The walk's bytes are `raw` of the value, whether or not the reference
refuses it, so they depend only on the type and the value. -/

mutual

/-- The v0.1.0 layout of a value with no offset check. -/
def raw : Desc → Value → Option ByteArray
  | .bool, .bool b => some ⟨#[if b then 1 else 0]⟩
  | .uint width, .uint n => if uintFits width n then some (uintBytes width n) else none
  | .byteVector length, .bytes data => if data.size = length then some data else none
  | .byteList limit, .bytes data => if data.size ≤ limit then some data else none
  | .bitVector length, .bits data =>
    if data.size = length then some (packBits data ((length + 7) / 8)) else none
  | .bitList limit, .bits data => if data.size ≤ limit then some (packBitsDelimited data) else none
  | .vector element length, .seq elements =>
    if elements.length = length then
      match rawEach element elements with
      | some parts => some (seqLayout element.isFixed parts)
      | none => none
    else none
  | .list element limit, .seq elements =>
    if elements.length ≤ limit then
      match rawEach element elements with
      | some parts => some (seqLayout element.isFixed parts)
      | none => none
    else none
  | .container _ fields, .seq values =>
    match rawFields fields values with
    | some parts =>
      some (headZ (List.zipWith Prod.mk (fields.map Desc.isFixed) parts).length
          (headWidth (List.zipWith Prod.mk (fields.map Desc.isFixed) parts))
          (List.zipWith Prod.mk (fields.map Desc.isFixed) parts) ++
        bodiesOfFrom (List.zipWith Prod.mk (fields.map Desc.isFixed) parts) .empty)
    | none => none
  | .progressiveBitList _, .bits data => some (packBitsDelimited data)
  | .progressiveList element _, .seq elements =>
    match rawEach element elements with
    | some parts => some (seqLayout element.isFixed parts)
    | none => none
  | .progressiveContainer _ _ fields, .seq values =>
    match rawFields fields values with
    | some parts =>
      some (headZ (List.zipWith Prod.mk (fields.map Desc.isFixed) parts).length
          (headWidth (List.zipWith Prod.mk (fields.map Desc.isFixed) parts))
          (List.zipWith Prod.mk (fields.map Desc.isFixed) parts) ++
        bodiesOfFrom (List.zipWith Prod.mk (fields.map Desc.isFixed) parts) .empty)
    | none => none
  | _, _ => none
termination_by structural _ value => value

def rawEach (element : Desc) : List Value → Option (List ByteArray)
  | [] => some []
  | value :: rest =>
    match raw element value with
    | none => none
    | some head =>
      match rawEach element rest with
      | some tail => some (head :: tail)
      | none => none

def rawFields : List Desc → List Value → Option (List ByteArray)
  | [], [] => some []
  | field :: fields, value :: values =>
    match raw field value with
    | none => none
    | some head =>
      match rawFields fields values with
      | some tail => some (head :: tail)
      | none => none
  | _, _ => none

end

theorem rawEach_ok (e : Desc) : ∀ (vs : List Value) (parts : List ByteArray), parts.length = vs.length →
    (∀ k (h₁ : k < vs.length) (h₂ : k < parts.length), raw e vs[k] = some parts[k]) →
    rawEach e vs = some parts
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | v :: vs, p :: parts, hl, hk => by
    have h0 := hk 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [rawEach, h0, rawEach_ok e vs parts (by simpa using hl)
      (fun k h₁ h₂ => hk (k + 1) (by simp; omega) (by simp; omega))]

theorem rawFields_ok : ∀ (ds : List Desc) (vs : List Value) (parts : List ByteArray), ds.length = vs.length →
    parts.length = vs.length →
    (∀ k (h₀ : k < ds.length) (h₁ : k < vs.length) (h₂ : k < parts.length), raw ds[k] vs[k] = some parts[k]) →
    rawFields ds vs = some parts
  | [], [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | [], [], _ :: _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ => by simp at h
  | d :: ds, v :: vs, p :: parts, hdl, hl, hk => by
    have h0 := hk 0 (by simp) (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [rawFields, h0, rawFields_ok ds vs parts (by simpa using hdl) (by simpa using hl)
      (fun k h₀ h₁ h₂ => hk (k + 1) (by simp; omega) (by simp; omega) (by simp; omega))]

/-- The verdict and the bytes of a value: the reference gives `verdict ok bytes`, and
`bytes` is the layout with no offset check. -/
def Enc (d : Desc) (v : Value) (ok : Bool) (bytes : ByteArray) : Prop :=
  V010Encode.serialize d v = verdict ok bytes ∧ raw d v = some bytes

theorem enc_basic (d : Desc) (v : Value) (b : ByteArray) (hb : d.isBasic = true)
    (h : EthLib.Serialization.Ssz.serialize d v = .ok b) : Enc d v true b := by
  refine ⟨vser_basic d v b hb h, ?_⟩
  cases d <;> simp [Desc.isBasic] at hb
  · cases v <;> simp only [EthLib.Serialization.Ssz.serialize, reduceCtorEq] at h
    simp only [raw]
    simp only [Except.ok.injEq] at h; rw [h]
  · cases v <;> simp only [EthLib.Serialization.Ssz.serialize, reduceCtorEq] at h
    simp only [raw]
    split at h
    · rename_i hf; rw [if_pos hf]
      simp only [Except.ok.injEq] at h; rw [h]
    · cases h

theorem enc_byteVector (len : Nat) (data : ByteArray) (h : data.size = len) :
    Enc (.byteVector len) (.bytes data) true data :=
  ⟨vser_byteVector len data h, by simp [raw, h]⟩

theorem enc_byteList (len : Nat) (data : ByteArray) (h : data.size ≤ len) :
    Enc (.byteList len) (.bytes data) true data :=
  ⟨vser_byteList len data h, by simp [raw, h]⟩

theorem enc_bitVector (len : Nat) (bits : Array Bool) (h : bits.size = len) :
    Enc (.bitVector len) (.bits bits) true (packBits bits ((len + 7) / 8)) :=
  ⟨vser_bitVector len bits h, by simp [raw, h]⟩

theorem enc_bitList (len : Nat) (bits : Array Bool) (h : bits.size ≤ len) :
    Enc (.bitList len) (.bits bits) true (packBitsDelimited bits) :=
  ⟨vser_bitList len bits h, by simp [raw, h]⟩

theorem enc_vector (ed : Desc) (N : Nat) (vs : List Value) (parts : List ByteArray) (oks : List Bool)
    (hN : vs.length = N) (hpl : parts.length = vs.length) (hol : oks.length = vs.length)
    (hk : ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length) (h₃ : k < oks.length),
      Enc ed vs[k] oks[k] parts[k]) :
    Enc (.vector ed N) (.seq vs)
      (offsetsOk (headWidth (parts.map fun p => (ed.isFixed, p))) (parts.map fun p => (ed.isFixed, p)) &&
        oks.all id) (seqLayout ed.isFixed parts) := by
  refine ⟨vser_vector ed N vs parts oks hN hpl hol (fun k h₁ h₂ h₃ => (hk k h₁ h₂ h₃).1), ?_⟩
  rw [raw, if_pos hN, rawEach_ok ed vs parts hpl (fun k h₁ h₂ => (hk k h₁ h₂ (by omega)).2)]

theorem enc_list (ed : Desc) (N : Nat) (vs : List Value) (parts : List ByteArray) (oks : List Bool)
    (hN : vs.length ≤ N) (hpl : parts.length = vs.length) (hol : oks.length = vs.length)
    (hk : ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length) (h₃ : k < oks.length),
      Enc ed vs[k] oks[k] parts[k]) :
    Enc (.list ed N) (.seq vs)
      (offsetsOk (headWidth (parts.map fun p => (ed.isFixed, p))) (parts.map fun p => (ed.isFixed, p)) &&
        oks.all id) (seqLayout ed.isFixed parts) := by
  refine ⟨vser_list ed N vs parts oks hN hpl hol (fun k h₁ h₂ h₃ => (hk k h₁ h₂ h₃).1), ?_⟩
  rw [raw, if_pos hN, rawEach_ok ed vs parts hpl (fun k h₁ h₂ => (hk k h₁ h₂ (by omega)).2)]

theorem enc_container (names : List String) (ds : List Desc) (vs : List Value) (parts : List ByteArray)
    (oks : List Bool) (hdl : ds.length = vs.length) (hpl : parts.length = vs.length)
    (hol : oks.length = vs.length)
    (hk : ∀ k (h₀ : k < ds.length) (h₁ : k < vs.length) (h₂ : k < parts.length) (h₃ : k < oks.length),
      Enc ds[k] vs[k] oks[k] parts[k]) :
    Enc (.container names ds) (.seq vs)
      (offsetsOk (headWidth (List.zipWith Prod.mk (ds.map Desc.isFixed) parts))
          (List.zipWith Prod.mk (ds.map Desc.isFixed) parts) && oks.all id)
        (headZ (List.zipWith Prod.mk (ds.map Desc.isFixed) parts).length
            (headWidth (List.zipWith Prod.mk (ds.map Desc.isFixed) parts))
            (List.zipWith Prod.mk (ds.map Desc.isFixed) parts) ++
          bodiesOfFrom (List.zipWith Prod.mk (ds.map Desc.isFixed) parts) .empty) := by
  refine ⟨vser_container names ds vs parts oks hdl hpl hol (fun k h₀ h₁ h₂ h₃ => (hk k h₀ h₁ h₂ h₃).1), ?_⟩
  rw [raw, rawFields_ok ds vs parts hdl hpl (fun k h₀ h₁ h₂ => (hk k h₀ h₁ h₂ (by omega)).2)]

/-! ## The progressive twins of the bounded types -/

theorem isFixed_progContainer (a : List Bool) (names : List String) (ds : List Desc) :
    (Desc.progressiveContainer a names ds).isFixed = (Desc.container names ds).isFixed := rfl

theorem isFixed_progList (e : Desc) (l : Option Nat) (N : Nat) :
    (Desc.progressiveList e l).isFixed = (Desc.list e N).isFixed := rfl

theorem fixedSize_progContainer (a : List Bool) (names : List String) (ds : List Desc) :
    (Desc.progressiveContainer a names ds).fixedSize = (Desc.container names ds).fixedSize := rfl

theorem enc_progContainer_of (a : List Bool) (names : List String) (ds : List Desc) (v : Value) (ok : Bool)
    (b : ByteArray) (h : Enc (.container names ds) v ok b) : Enc (.progressiveContainer a names ds) v ok b := by
  obtain ⟨h1, h2⟩ := h
  unfold Enc
  cases v <;> simp only [V010Encode.serialize, raw, reduceCtorEq] at h1 h2 ⊢ <;> exact ⟨h1, h2⟩

theorem enc_progList_of (e : Desc) (l : Option Nat) (N : Nat) (vs : List Value) (ok : Bool) (b : ByteArray)
    (hN : vs.length ≤ N) (h : Enc (.list e N) (.seq vs) ok b) : Enc (.progressiveList e l) (.seq vs) ok b := by
  obtain ⟨h1, h2⟩ := h
  unfold Enc
  simp only [V010Encode.serialize, raw, hN, if_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

theorem enc_progBitList_of (l : Option Nat) (N : Nat) (bits : Array Bool) (h : bits.size ≤ N) :
    Enc (.progressiveBitList l) (.bits bits) true (packBitsDelimited bits) :=
  ⟨by simp [V010Encode.serialize, verdict], by simp [raw]⟩

theorem isFixed_cIte (s : Prop) [Decidable s] (a : List Bool) (names : List String) (ds : List Desc) :
    (if s then Desc.progressiveContainer a names ds else Desc.container names ds).isFixed =
      (Desc.container names ds).isFixed := by
  split <;> rfl

theorem fixedSize_cIte (s : Prop) [Decidable s] (a : List Bool) (names : List String) (ds : List Desc) :
    (if s then Desc.progressiveContainer a names ds else Desc.container names ds).fixedSize =
      (Desc.container names ds).fixedSize := by
  split <;> rfl

theorem enc_cIte (s : Prop) [Decidable s] (a : List Bool) (names : List String) (ds : List Desc) (v : Value)
    (ok : Bool) (b : ByteArray) (h : Enc (.container names ds) v ok b) :
    Enc (if s then Desc.progressiveContainer a names ds else Desc.container names ds) v ok b := by
  split
  · exact enc_progContainer_of a names ds v ok b h
  · exact h

theorem isFixed_lIte (s : Prop) [Decidable s] (e : Desc) (N : Nat) :
    (if s then Desc.progressiveList e none else Desc.list e N).isFixed = (Desc.list e N).isFixed := by
  split <;> rfl

theorem enc_lIte (s : Prop) [Decidable s] (e : Desc) (N : Nat) (vs : List Value) (ok : Bool) (b : ByteArray)
    (hN : vs.length ≤ N) (h : Enc (.list e N) (.seq vs) ok b) :
    Enc (if s then Desc.progressiveList e none else Desc.list e N) (.seq vs) ok b := by
  split
  · exact enc_progList_of e none N vs ok b hN h
  · exact h

theorem enc_bIte (s : Prop) [Decidable s] (N : Nat) (bits : Array Bool) (h : bits.size ≤ N) :
    Enc (if s then Desc.progressiveBitList none else Desc.bitList N) (.bits bits) true (packBitsDelimited bits) := by
  split
  · exact enc_progBitList_of none N bits h
  · exact enc_bitList N bits h

theorem isFixed_bIte (s : Prop) [Decidable s] (N : Nat) :
    (if s then Desc.progressiveBitList none else Desc.bitList N).isFixed = false := by
  split <;> rfl

end Ssz.Proofs.Reference.EncodeComposes
