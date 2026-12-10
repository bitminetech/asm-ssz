import SszReference.Reference.Adapter
import EthLib.Serialization.Ssz.Codec.Serialize

/-!
Local reference of ssz-specs v0.1.0 encoding (commit 7bce07f, `src/ssz/`):
`encode_bytes` and the stream method `serialize(stream)` of each type in the
asm-ssz scope (uint, boolean, byte vector, byte list, bit vector, bit list,
vector, list, container).

The one refusal of a value of its type is `RANGE`: v0.1.0 writes each offset as
`Uint32(offset)`, which raises `ValueFault.RANGE` when the offset is 2^32 or
more (`uint.py` line 94). Values are EthLib `Value`s, and the bytes of each part
are laid out with EthLib's `headWidth`, `uintBytes` and `bodiesOfFrom`, so this
encoder can be compared with EthLib's `serialize`
(`SszProofs.Reference.V010EncodeAgree`).

Correspondence, by v0.1.0 method:
- `boolean.py` `serialize` (lines 144 to 148) and `uint.py` `serialize`
  (lines 154 to 158): the bytes of the value.
- `byte_arrays.py` ByteVector `serialize` (lines 169 to 172) and ByteList
  `serialize` (lines 386 to 389): the bytes as they are, of any length.
- `bitfields.py` Bitvector `serialize` (lines 125 to 129) and Bitlist
  `serialize` (lines 354 to 358): the packed bits, of any length.
- `collections.py` Vector `serialize` (lines 413 to 417) and List `serialize`
  (lines 537 to 543): fixed-size elements one after another; variable-size
  elements through `_write_variable_payload` (lines 203 to 225), which writes
  `Uint32(offset)` for each element in order (lines 220 to 222).
- `container.py` `serialize` (lines 165 to 181): each field in declaration
  order, a variable-size field as `Uint32(offset)` (line 178), then the bodies.
- `ssz_base.py` `encode_bytes` (lines 289 to 298): `serialize` into an empty stream.

v0.1.0 holds only values of their type. A `Value` that is not of the `Desc`
(a wrong shape, a wrong length, a count above the limit) has no encoding here:
`noCode`, which no u64 status equals.

Each part is encoded before the offsets are checked. v0.1.0 checks an offset
before it encodes that body; a value of its type refuses only with `RANGE`, so
both orders give the same result.
-/
namespace Ssz.Reference.V010Encode

open EthLib.Serialization.Ssz

/-- The fixed part so far, then the fixed part of `parts`, whose first body begins at
`start`: an inline part in full, else `Uint32(offset)` of its body, in write order.
An offset of 2^32 or more is `RANGE` (`container.py` line 178, `collections.py` line 221,
`uint.py` line 94). -/
def headFrom : Nat → List (Bool × ByteArray) → ByteArray → Except Nat ByteArray
  | _, [], out => .ok out
  | start, (true, part) :: rest, out => headFrom start rest (out ++ part)
  | start, (false, part) :: rest, out =>
    if start < 2 ^ 32 then headFrom (start + part.size) rest (out ++ uintBytes 4 start)
    else .error Status.RANGE

/-- Encoded parts laid out as a container or a sequence writes them: the fixed part,
its first body starting right after it, then the bodies in order. -/
def layout (inline : List Bool) (parts : List ByteArray) : Except Nat ByteArray :=
  let slots := List.zipWith Prod.mk inline parts
  match headFrom (headWidth slots) slots .empty with
  | .ok head => .ok (bodiesOfFrom slots head)
  | .error c => .error c

mutual

/-- `serialize` of v0.1.0 for a value read against its type.

Local extension of ssz-specs v0.1.0 (it has no progressive types): `ProgressiveList` follows the
`List` rule with no limit (the descriptor's limit is 2^64 - 1, never reached), `ProgressiveBitList`
the `BitList` rule with no limit, and `ProgressiveContainer` the `Container` rule, as EIP-7916 and
EIP-7495 serialize them and as the unchanged assembly encodes them. -/
def serialize : Desc → Value → Except Nat ByteArray
  | .bool, .bool b => .ok ⟨#[if b then 1 else 0]⟩
  | .uint width, .uint n => if uintFits width n then .ok (uintBytes width n) else .error noCode
  | .byteVector length, .bytes data => if data.size = length then .ok data else .error noCode
  | .byteList limit, .bytes data => if data.size ≤ limit then .ok data else .error noCode
  | .bitVector length, .bits data =>
    if data.size = length then .ok (packBits data ((length + 7) / 8)) else .error noCode
  | .bitList limit, .bits data => if data.size ≤ limit then .ok (packBitsDelimited data) else .error noCode
  | .vector element length, .seq elements =>
    if elements.length = length then
      match serializeEach element elements with
      | .ok parts => layout (parts.map fun _ => element.isFixed) parts
      | .error c => .error c
    else .error noCode
  | .list element limit, .seq elements =>
    if elements.length ≤ limit then
      match serializeEach element elements with
      | .ok parts => layout (parts.map fun _ => element.isFixed) parts
      | .error c => .error c
    else .error noCode
  | .container _ fields, .seq values =>
    match serializeFields fields values with
    | .ok parts => layout (fields.map Desc.isFixed) parts
    | .error c => .error c
  | .progressiveBitList _, .bits data => .ok (packBitsDelimited data)
  | .progressiveList element _, .seq elements =>
    match serializeEach element elements with
    | .ok parts => layout (parts.map fun _ => element.isFixed) parts
    | .error c => .error c
  | .progressiveContainer _ _ fields, .seq values =>
    match serializeFields fields values with
    | .ok parts => layout (fields.map Desc.isFixed) parts
    | .error c => .error c
  | _, _ => .error noCode
termination_by structural _ value => value

/-- Each element of a sequence encoded on its own. -/
def serializeEach (element : Desc) : List Value → Except Nat (List ByteArray)
  | [] => .ok []
  | value :: rest =>
    match serialize element value with
    | .error c => .error c
    | .ok head =>
      match serializeEach element rest with
      | .ok tail => .ok (head :: tail)
      | .error c => .error c

/-- Each field of a container encoded on its own, against its declared type. -/
def serializeFields : List Desc → List Value → Except Nat (List ByteArray)
  | [], [] => .ok []
  | field :: fields, value :: values =>
    match serialize field value with
    | .error c => .error c
    | .ok head =>
      match serializeFields fields values with
      | .ok tail => .ok (head :: tail)
      | .error c => .error c
  | _, _ => .error noCode

end

/-! ## The refusals -/

theorem headFrom_error : ∀ (slots : List (Bool × ByteArray)) (start : Nat) (out : ByteArray) (c : Nat),
    headFrom start slots out = .error c → c = Status.RANGE
  | [], _, _, _, h => by simp [headFrom] at h
  | (true, part) :: rest, start, out, c, h => by
    rw [headFrom] at h; exact headFrom_error rest _ _ c h
  | (false, part) :: rest, start, out, c, h => by
    rw [headFrom] at h
    split at h
    · exact headFrom_error rest _ _ c h
    · simp only [Except.error.injEq] at h; exact h.symm

theorem layout_error (inline : List Bool) (parts : List ByteArray) (c : Nat)
    (h : layout inline parts = .error c) : c = Status.RANGE := by
  unfold layout at h
  dsimp only at h
  split at h
  · cases h
  · rename_i c' hc
    simp only [Except.error.injEq] at h
    subst h
    exact headFrom_error _ _ _ _ hc

theorem serializeEach_error (element : Desc) (P : Nat → Prop) : ∀ (vs : List Value),
    (∀ v ∈ vs, ∀ c, serialize element v = .error c → P c) → ∀ c, serializeEach element vs = .error c → P c
  | [], _, c, h => by simp [serializeEach] at h
  | value :: rest, ih, c, h => by
    rw [serializeEach] at h
    split at h
    · rename_i c' hc
      simp only [Except.error.injEq] at h; subst h
      exact ih value (by simp) _ hc
    · split at h
      · cases h
      · rename_i c' hc
        simp only [Except.error.injEq] at h; subst h
        exact serializeEach_error element P rest (fun v hv => ih v (by simp [hv])) _ hc

theorem serializeFields_error (P : Nat → Prop) (hP : P noCode) : ∀ (ds : List Desc) (vs : List Value),
    (∀ v ∈ vs, ∀ d c, serialize d v = .error c → P c) → ∀ c, serializeFields ds vs = .error c → P c
  | [], [], _, c, h => by simp [serializeFields] at h
  | [], _ :: _, _, c, h => by
    simp only [serializeFields, Except.error.injEq] at h; subst h; exact hP
  | _ :: _, [], _, c, h => by
    simp only [serializeFields, Except.error.injEq] at h; subst h; exact hP
  | field :: fields, value :: values, ih, c, h => by
    rw [serializeFields] at h
    split at h
    · rename_i c' hc
      simp only [Except.error.injEq] at h; subst h
      exact ih value (by simp) _ _ hc
    · split at h
      · cases h
      · rename_i c' hc
        simp only [Except.error.injEq] at h; subst h
        exact serializeFields_error P hP fields values (fun v hv => ih v (by simp [hv])) _ hc

/-- A refusal is `RANGE`, or `noCode` for a value that is not of the type. -/
theorem serialize_error : ∀ (v : Value) (d : Desc) (c : Nat),
    serialize d v = .error c → c = Status.RANGE ∨ c = noCode
  | .seq elements, d, c, h => by
    have ih : ∀ x ∈ elements, ∀ d' c', serialize d' x = .error c' → c' = Status.RANGE ∨ c' = noCode :=
      fun x hx d' c' hc' =>
        have : sizeOf x < sizeOf (Value.seq elements) := by
          have := List.sizeOf_lt_of_mem hx
          simp only [Value.seq.sizeOf_spec]; omega
        serialize_error x d' c' hc'
    cases d <;> simp only [serialize] at h
    case vector element length =>
      split at h
      · split at h
        · exact Or.inl (layout_error _ _ _ h)
        · rename_i c' hc
          simp only [Except.error.injEq] at h; subst h
          exact serializeEach_error element _ elements (fun x hx c' hc' => ih x hx element c' hc') _ hc
      · simp only [Except.error.injEq] at h; exact Or.inr h.symm
    case list element limit =>
      split at h
      · split at h
        · exact Or.inl (layout_error _ _ _ h)
        · rename_i c' hc
          simp only [Except.error.injEq] at h; subst h
          exact serializeEach_error element _ elements (fun x hx c' hc' => ih x hx element c' hc') _ hc
      · simp only [Except.error.injEq] at h; exact Or.inr h.symm
    case progressiveList element limit =>
      split at h
      · exact Or.inl (layout_error _ _ _ h)
      · rename_i c' hc
        simp only [Except.error.injEq] at h; subst h
        exact serializeEach_error element _ elements (fun x hx c' hc' => ih x hx element c' hc') _ hc
    case container names fields =>
      split at h
      · exact Or.inl (layout_error _ _ _ h)
      · rename_i c' hc
        simp only [Except.error.injEq] at h; subst h
        exact serializeFields_error _ (Or.inr rfl) fields elements ih _ hc
    case progressiveContainer a names fields =>
      split at h
      · exact Or.inl (layout_error _ _ _ h)
      · rename_i c' hc
        simp only [Except.error.injEq] at h; subst h
        exact serializeFields_error _ (Or.inr rfl) fields elements ih _ hc
    all_goals (simp only [Except.error.injEq] at h; exact Or.inr h.symm)
  | .bool b, d, c, h => by
    cases d <;> simp only [serialize, Except.error.injEq, reduceCtorEq] at h <;> exact Or.inr h.symm
  | .uint n, d, c, h => by
    cases d <;> simp only [serialize, Except.error.injEq] at h
    case uint w => split at h <;> simp only [Except.error.injEq, reduceCtorEq] at h; exact Or.inr h.symm
    all_goals exact Or.inr h.symm
  | .bytes data, d, c, h => by
    cases d <;> simp only [serialize, Except.error.injEq] at h
    case byteVector l => split at h <;> simp only [Except.error.injEq, reduceCtorEq] at h; exact Or.inr h.symm
    case byteList l => split at h <;> simp only [Except.error.injEq, reduceCtorEq] at h; exact Or.inr h.symm
    all_goals exact Or.inr h.symm
  | .bits data, d, c, h => by
    cases d <;> simp only [serialize, Except.error.injEq] at h
    case bitVector l => split at h <;> simp only [Except.error.injEq, reduceCtorEq] at h; exact Or.inr h.symm
    case bitList l => split at h <;> simp only [Except.error.injEq, reduceCtorEq] at h; exact Or.inr h.symm
    case progressiveBitList l => cases h
    all_goals exact Or.inr h.symm
  | .union selector data, d, c, h => by
    cases d <;> simp only [serialize, Except.error.injEq] at h <;> exact Or.inr h.symm
termination_by v => sizeOf v

/-- No refusal is `BUFFER_TOO_SMALL`. -/
theorem serialize_error_ne (d : Desc) (v : Value) (c : Nat) (h : serialize d v = .error c) :
    c ≠ Status.BUFFER_TOO_SMALL := by
  rcases serialize_error v d c h with rfl | rfl <;> decide

end Ssz.Reference.V010Encode
