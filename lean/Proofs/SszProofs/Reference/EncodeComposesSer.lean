import SszProofs.Reference.EncodeComposesPasses

/-!
EthLib's `serialize` taken apart for each kind of type that a descriptor names.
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
      (fun j h₁ h₂ => by simpa using hk (j + 1) (by simpa using h₁) (by simpa using h₂))]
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

end Ssz.Proofs.Reference.EncodeComposes
