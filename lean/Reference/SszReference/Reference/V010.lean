import SszReference.Reference.Adapter
import EthLib.Serialization.Ssz.Codec.Deserialize

/-!
Local reference of ssz-specs v0.1.0 decoding (commit 7bce07f, `src/ssz/`):
`decode_bytes` and the stream method `deserialize(stream, scope)` of each type
in the asm-ssz scope (uint, boolean, byte vector, byte list, bit vector,
bit list, vector, list, container).

The stream is the whole input: a read past its end is short, which v0.1.0
refuses as `TRUNCATED`. Each refusal is the asm-ssz status code of the
v0.1.0 `ValueFault` the method raises, in the order the method checks.
Values are EthLib `Value`s, so this decoder can be compared with EthLib's.

Correspondence, by v0.1.0 method:
- `uint.py` `deserialize`: SCOPE, then TRUNCATED. `decode_bytes`: TRUNCATED.
- `boolean.py` `deserialize`: SCOPE, then `decode_bytes` of one read byte:
  TRUNCATED, NOT_A_BIT.
- `byte_arrays.py` ByteVector `deserialize`: SCOPE, TRUNCATED;
  `decode_bytes`: the constructor's COUNT.
- `byte_arrays.py` ByteList `deserialize`: LIMIT, TRUNCATED; `decode_bytes`: LIMIT.
- `bitfields.py` Bitvector `deserialize`: SCOPE, TRUNCATED, then `decode_bytes`
  (TRUNCATED, PADDING_BITS).
- `bitfields.py` Bitlist `deserialize`: TRUNCATED, then `decode_bytes`
  (EMPTY_ENCODING, NO_DELIMITER, TRAILING_ZEROS, LIMIT).
- `collections.py` Vector and List `deserialize`, `_read_offsets`,
  `_read_bodies`, and `offsets.py` `offset_table_spans`.
- `container.py` `deserialize`.
- `ssz_base.py` `decode_bytes`: `deserialize(stream, len(data))`, then TRAILING_BYTES.
-/
namespace Ssz.Reference.V010

open EthLib.Serialization.Ssz

/-- A refusal: an asm-ssz status code. -/
abbrev Fault := Nat

/-- `stream.read(n)` at `pos`: the bytes, or a short read. -/
def read (data : ByteArray) (pos n : Nat) : Option ByteArray :=
  if pos + n ≤ data.size then some (data.extract pos (pos + n)) else none

/-- Little-endian number of a byte string. -/
def leNat (b : ByteArray) : Nat := readUint b 0 b.size

/-- `offset_table_spans`: the span of each body, or the fault of the first bad boundary. -/
def spans (offsets : List Nat) (scope : Nat) : Except Fault (List Nat) :=
  go offsets
where
  go : List Nat → Except Fault (List Nat)
    | [] => .ok []
    | [start] => if scope < start then .error Status.OFFSET_PAST_SCOPE else .ok [scope - start]
    | start :: next :: rest =>
      if next < start then .error Status.OFFSET_UNORDERED
      else (go (next :: rest)).map ((next - start) :: ·)

/-- `_read_offsets`: `count` uint32 table entries from `pos`. -/
def readOffsets (data : ByteArray) (pos count : Nat) : Except Fault (List Nat) :=
  match read data pos (4 * count) with
  | none => .error Status.TRUNCATED
  | some table => .ok ((List.range count).map fun i => readUint table (4 * i) 4)

/-- `Bitlist.decode_bytes` on the read bytes. -/
def bitListBytes (limit : Nat) (data : ByteArray) : Except Fault Value :=
  if data.size = 0 then .error Status.EMPTY_ENCODING
  else if data.data.all (· == 0) then .error Status.NO_DELIMITER
  else if data[data.size - 1]!.toNat = 0 then .error Status.TRAILING_ZEROS
  else
    let count := 8 * (data.size - 1) + highestBit data[data.size - 1]!
    if limit < count then .error Status.LIMIT else .ok (.bits (unpackBits data count))

/-- `Bitvector.decode_bytes` after its length check: the padding bits. -/
def bitVectorBytes (length : Nat) (data : ByteArray) : Except Fault Value :=
  if length % 8 ≠ 0 ∧ (data[data.size - 1]! >>> UInt8.ofNat (length % 8)) ≠ 0 then .error Status.PADDING_BITS
  else .ok (.bits (unpackBits data length))

/-- `Boolean.decode_bytes`. -/
def boolBytes (data : ByteArray) : Except Fault Value :=
  if data.size ≠ 1 then .error Status.TRUNCATED
  else if data[0]! = 0 then .ok (.bool false)
  else if data[0]! = 1 then .ok (.bool true)
  else .error Status.NOT_A_BIT

mutual

/-- `deserialize(stream, scope)` at position `pos`: the value and the position after it.

Local extension of ssz-specs v0.1.0 (it has no progressive types): `ProgressiveList` follows the
`List` rule with limit 2^64 - 1, `ProgressiveBitList` the `BitList` rule with limit 2^64 - 8, and
`ProgressiveContainer` the `Container` rule, as EIP-7916 and EIP-7495 serialize them and as the
unchanged assembly decodes them (a node's `length` is that limit). -/
def deser : Desc → ByteArray → Nat → Nat → Except Fault (Value × Nat)
  | .bool, data, pos, scope =>
    if scope ≠ 1 then .error Status.SCOPE
    else
      let got := data.extract pos (min (pos + 1) data.size)
      (boolBytes got).map fun v => (v, pos + got.size)
  | .uint width, data, pos, scope =>
    if scope ≠ width then .error Status.SCOPE
    else match read data pos width with
      | none => .error Status.TRUNCATED
      | some b => .ok (.uint (leNat b), pos + width)
  | .byteVector length, data, pos, scope =>
    if scope ≠ length then .error Status.SCOPE
    else match read data pos scope with
      | none => .error Status.TRUNCATED
      | some b => .ok (.bytes b, pos + scope)
  | .byteList limit, data, pos, scope =>
    if limit < scope then .error Status.LIMIT
    else match read data pos scope with
      | none => .error Status.TRUNCATED
      | some b => .ok (.bytes b, pos + scope)
  | .bitVector length, data, pos, scope =>
    if scope ≠ (length + 7) / 8 then .error Status.SCOPE
    else match read data pos scope with
      | none => .error Status.TRUNCATED
      | some b => (bitVectorBytes length b).map fun v => (v, pos + scope)
  | .bitList limit, data, pos, scope =>
    match read data pos scope with
    | none => .error Status.TRUNCATED
    | some b => (bitListBytes limit b).map fun v => (v, pos + scope)
  | .vector element length, data, pos, scope =>
    match element.fixedSize with
    | some width =>
      if scope ≠ width * length then .error Status.SCOPE
      else (readElems element data pos (List.replicate length width)).map fun (vs, p) => (.seq vs, p)
    | none =>
      if scope < length * 4 then .error Status.SCOPE_TOO_SMALL
      else match readOffsets data pos length with
        | .error f => .error f
        | .ok offsets =>
          if offsets.headD 0 ≠ length * 4 then .error Status.FIRST_OFFSET
          else match spans offsets scope with
            | .error f => .error f
            | .ok ss => (readElems element data (pos + 4 * length) ss).map fun (vs, p) => (.seq vs, p)
  | .list element limit, data, pos, scope =>
    if scope = 0 then .ok (.seq [], pos)
    else match element.fixedSize with
    | some width =>
      if width = 0 then .error noCode
      else if scope % width ≠ 0 then .error Status.SCOPE_UNDIVIDED
      else if limit < scope / width then .error Status.LIMIT
      else (readElems element data pos (List.replicate (scope / width) width)).map fun (vs, p) => (.seq vs, p)
    | none =>
      if scope < 4 then .error Status.SCOPE_TOO_SMALL
      else match readOffsets data pos 1 with
        | .error f => .error f
        | .ok firsts =>
          let first := firsts.headD 0
          if first < 4 then .error Status.OFFSET_BELOW_TABLE
          else if first % 4 ≠ 0 then .error Status.OFFSET_UNALIGNED
          else if scope < first then .error Status.OFFSET_PAST_SCOPE
          else if limit < first / 4 then .error Status.LIMIT
          else match readOffsets data (pos + 4) (first / 4 - 1) with
            | .error f => .error f
            | .ok rest =>
              match spans (first :: rest) scope with
              | .error f => .error f
              | .ok ss => (readElems element data (pos + first) ss).map fun (vs, p) => (.seq vs, p)
  | .container _ fields, data, pos, scope =>
    match readFields fields data pos with
    | .error f => .error f
    | .ok (slots, offsets, bytesRead, p) =>
      if offsets.isEmpty then
        if scope ≠ bytesRead then .error Status.SCOPE
        else .ok (.seq (slots.map fun s => s.getD default), p)
      else if offsets.headD 0 ≠ bytesRead then .error Status.FIRST_OFFSET
      else match spans offsets scope with
        | .error f => .error f
        | .ok ss =>
          match readBodies fields slots data p ss with
          | .error f => .error f
          | .ok (bodies, p') => .ok (.seq (fillVariable slots bodies), p')
  | .progressiveBitList _, data, pos, scope =>
    match read data pos scope with
    | none => .error Status.TRUNCATED
    | some b => (bitListBytes (2 ^ 64 - 8) b).map fun v => (v, pos + scope)
  | .progressiveList element _, data, pos, scope =>
    if scope = 0 then .ok (.seq [], pos)
    else match element.fixedSize with
    | some width =>
      if width = 0 then .error noCode
      else if scope % width ≠ 0 then .error Status.SCOPE_UNDIVIDED
      else if (2 ^ 64 - 1) < scope / width then .error Status.LIMIT
      else (readElems element data pos (List.replicate (scope / width) width)).map fun (vs, p) => (.seq vs, p)
    | none =>
      if scope < 4 then .error Status.SCOPE_TOO_SMALL
      else match readOffsets data pos 1 with
        | .error f => .error f
        | .ok firsts =>
          let first := firsts.headD 0
          if first < 4 then .error Status.OFFSET_BELOW_TABLE
          else if first % 4 ≠ 0 then .error Status.OFFSET_UNALIGNED
          else if scope < first then .error Status.OFFSET_PAST_SCOPE
          else if (2 ^ 64 - 1) < first / 4 then .error Status.LIMIT
          else match readOffsets data (pos + 4) (first / 4 - 1) with
            | .error f => .error f
            | .ok rest =>
              match spans (first :: rest) scope with
              | .error f => .error f
              | .ok ss => (readElems element data (pos + first) ss).map fun (vs, p) => (.seq vs, p)
  | .progressiveContainer _ _ fields, data, pos, scope =>
    match readFields fields data pos with
    | .error f => .error f
    | .ok (slots, offsets, bytesRead, p) =>
      if offsets.isEmpty then
        if scope ≠ bytesRead then .error Status.SCOPE
        else .ok (.seq (slots.map fun s => s.getD default), p)
      else if offsets.headD 0 ≠ bytesRead then .error Status.FIRST_OFFSET
      else match spans offsets scope with
        | .error f => .error f
        | .ok ss =>
          match readBodies fields slots data p ss with
          | .error f => .error f
          | .ok (bodies, p') => .ok (.seq (fillVariable slots bodies), p')
  | _, _, _, _ => .error noCode
termination_by d => (sizeOf d, 0)

/-- `_read_elements`: one element per span, read in turn from `pos`. -/
def readElems (element : Desc) (data : ByteArray) (pos : Nat) : List Nat → Except Fault (List Value × Nat)
  | [] => .ok ([], pos)
  | span :: rest =>
    match deser element data pos span with
    | .error f => .error f
    | .ok (v, p) => (readElems element data p rest).map fun (vs, q) => (v :: vs, q)
termination_by spans => (sizeOf element, spans.length + 1)

/-- The fixed part of a container: each fixed field read in place (`some` value), each
variable field's uint32 offset (`none`). Returns the offsets, the bytes read and the
position after them. -/
def readFields : List Desc → ByteArray → Nat → Except Fault (List (Option Value) × List Nat × Nat × Nat)
  | [], _, pos => .ok ([], [], 0, pos)
  | field :: rest, data, pos =>
    match field.fixedSize with
    | some width =>
      match deser field data pos width with
      | .error f => .error f
      | .ok (v, p) =>
        (readFields rest data p).map fun (slots, offs, n, q) => (some v :: slots, offs, width + n, q)
    | none =>
      match read data pos 4 with
      | none => .error Status.TRUNCATED
      | some b =>
        (readFields rest data (pos + 4)).map fun (slots, offs, n, q) =>
          (none :: slots, leNat b :: offs, 4 + n, q)
termination_by fields => (sizeOf fields, 0)

/-- The bodies of the variable fields (those with a `none` slot), in order, one per span. -/
def readBodies : List Desc → List (Option Value) → ByteArray → Nat → List Nat → Except Fault (List Value × Nat)
  | _ :: rest, some _ :: slots, data, pos, ss => readBodies rest slots data pos ss
  | field :: rest, none :: slots, data, pos, span :: ss =>
    match deser field data pos span with
    | .error f => .error f
    | .ok (v, p) => (readBodies rest slots data p ss).map fun (vs, q) => (v :: vs, q)
  | _, _, _, pos, _ => .ok ([], pos)
termination_by fields => (sizeOf fields, 0)

/-- The field values in order: fixed ones from the fixed part, variable ones from the bodies. -/
def fillVariable : List (Option Value) → List Value → List Value
  | [], _ => []
  | some v :: slots, bodies => v :: fillVariable slots bodies
  | none :: slots, b :: bodies => b :: fillVariable slots bodies
  | none :: slots, [] => default :: fillVariable slots []
termination_by slots => (0, slots.length)

end

/-- `decode_bytes` of the type: the top-level rules of each type, else
`deserialize(stream, len(data))` and the TRAILING_BYTES check of `ssz_base.py`. -/
def decodeBytes (d : Desc) (data : ByteArray) : Except Fault Value :=
  match d with
  | .uint width => if data.size ≠ width then .error Status.TRUNCATED else .ok (.uint (leNat data))
  | .bool => boolBytes data
  | .byteVector length => if data.size ≠ length then .error Status.COUNT else .ok (.bytes data)
  | .byteList limit => if limit < data.size then .error Status.LIMIT else .ok (.bytes data)
  | .bitVector length =>
    if data.size ≠ (length + 7) / 8 then .error Status.TRUNCATED else bitVectorBytes length data
  | .bitList limit => bitListBytes limit data
  | _ =>
    match deser d data 0 data.size with
    | .error f => .error f
    | .ok (v, p) => if p ≠ data.size then .error Status.TRAILING_BYTES else .ok v

end Ssz.Reference.V010

namespace Ssz.Reference.V010

open EthLib.Serialization.Ssz

/-- A result whose refusal is never `BUFFER_TOO_SMALL`. -/
def NoTooSmall {α : Type} (r : Except Fault α) : Prop := ∀ f, r = .error f → f ≠ Status.BUFFER_TOO_SMALL

theorem noTooSmall_ok {α : Type} (v : α) : NoTooSmall (Except.ok v : Except Fault α) := by
  intro f h; cases h

theorem noTooSmall_code {α : Type} (c : Nat) (hc : c ≠ 1) : NoTooSmall (Except.error c : Except Fault α) := by
  intro f h; cases h; exact hc

theorem noTooSmall_map {α β : Type} (g : α → β) (r : Except Fault α) (h : NoTooSmall r) :
    NoTooSmall (r.map g) := by
  intro f hf
  cases r with
  | ok v => simp [Except.map] at hf
  | error e => simp only [Except.map, Except.error.injEq] at hf; subst hf; exact h e rfl

/-- Close a goal `NoTooSmall` of an accepted result or of a constant code. -/
macro "close_code" : tactic =>
  `(tactic| first | exact noTooSmall_ok _ | (apply noTooSmall_code; decide))

theorem spans_noTooSmall (offsets : List Nat) (scope : Nat) : NoTooSmall (spans offsets scope) := by
  unfold spans
  induction offsets with
  | nil => exact noTooSmall_ok _
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [spans.go]
      split
      · close_code
      · exact noTooSmall_ok _
    | cons b rest' =>
      simp only [spans.go]
      split
      · close_code
      · exact noTooSmall_map _ _ ih

theorem readOffsets_noTooSmall (data : ByteArray) (pos count : Nat) :
    NoTooSmall (readOffsets data pos count) := by
  unfold readOffsets; split
  · close_code
  · exact noTooSmall_ok _

theorem bitListBytes_noTooSmall (limit : Nat) (data : ByteArray) : NoTooSmall (bitListBytes limit data) := by
  unfold bitListBytes
  repeat' (first | split | dsimp only)
  all_goals close_code

theorem bitVectorBytes_noTooSmall (length : Nat) (data : ByteArray) :
    NoTooSmall (bitVectorBytes length data) := by
  unfold bitVectorBytes; split
  · close_code
  · exact noTooSmall_ok _

theorem boolBytes_noTooSmall (data : ByteArray) : NoTooSmall (boolBytes data) := by
  unfold boolBytes
  repeat' split
  all_goals close_code

/-- Matching on a result: both branches keep the property. -/
theorem noTooSmall_bind {α β : Type} (r : Except Fault α) (k : α → Except Fault β)
    (hr : NoTooSmall r) (hk : ∀ v, r = .ok v → NoTooSmall (k v)) :
    NoTooSmall (match r with | .error f => .error f | .ok v => k v) := by
  cases r with
  | error e => intro f hf; simp only [Except.error.injEq] at hf; subst hf; exact hr e rfl
  | ok v => exact hk v rfl

mutual

theorem deser_noTooSmall : ∀ (d : Desc) (data : ByteArray) (pos scope : Nat), NoTooSmall (deser d data pos scope)
  | .bool, data, pos, scope => by
    rw [deser]; split
    · close_code
    · exact noTooSmall_map _ _ (boolBytes_noTooSmall _)
  | .uint width, data, pos, scope => by
    rw [deser]; repeat' split
    all_goals close_code
  | .byteVector length, data, pos, scope => by
    rw [deser]; repeat' split
    all_goals close_code
  | .byteList limit, data, pos, scope => by
    rw [deser]; repeat' split
    all_goals close_code
  | .bitVector length, data, pos, scope => by
    rw [deser]; repeat' split
    all_goals first | close_code | exact noTooSmall_map _ _ (bitVectorBytes_noTooSmall _ _)
  | .bitList limit, data, pos, scope => by
    rw [deser]; split
    · close_code
    · exact noTooSmall_map _ _ (bitListBytes_noTooSmall _ _)
  | .vector element length, data, pos, scope => by
    rw [deser]
    split
    · split
      · close_code
      · exact noTooSmall_map _ _ (readElems_noTooSmall _ _ _ _)
    · split
      · close_code
      · split
        · rename_i f hf; exact noTooSmall_code _ (readOffsets_noTooSmall _ _ _ f hf)
        · split
          · close_code
          · split
            · rename_i f hf; exact noTooSmall_code _ (spans_noTooSmall _ _ f hf)
            · exact noTooSmall_map _ _ (readElems_noTooSmall _ _ _ _)
  | .list element limit, data, pos, scope => by
    rw [deser]
    split
    · exact noTooSmall_ok _
    · split
      · split
        · close_code
        · split
          · close_code
          · split
            · close_code
            · exact noTooSmall_map _ _ (readElems_noTooSmall _ _ _ _)
      · split
        · close_code
        · split
          · rename_i f hf; exact noTooSmall_code _ (readOffsets_noTooSmall _ _ _ f hf)
          · dsimp only
            split
            · close_code
            split
            · close_code
            split
            · close_code
            split
            · close_code
            split
            · rename_i f hf; exact noTooSmall_code _ (readOffsets_noTooSmall _ _ _ f hf)
            · split
              · rename_i f hf; exact noTooSmall_code _ (spans_noTooSmall _ _ f hf)
              · exact noTooSmall_map _ _ (readElems_noTooSmall _ _ _ _)
  | .container names fields, data, pos, scope => by
    rw [deser]
    split
    · rename_i f hf; exact noTooSmall_code _ (readFields_noTooSmall _ _ _ f hf)
    · split
      · split
        · close_code
        · exact noTooSmall_ok _
      · split
        · close_code
        · split
          · rename_i f hf; exact noTooSmall_code _ (spans_noTooSmall _ _ f hf)
          · split
            · rename_i f hf; exact noTooSmall_code _ (readBodies_noTooSmall _ _ _ _ _ f hf)
            · exact noTooSmall_ok _
  | .progressiveBitList _, data, pos, scope => by
    rw [deser]; split
    · close_code
    · exact noTooSmall_map _ _ (bitListBytes_noTooSmall _ _)
  | .progressiveList element _, data, pos, scope => by
    rw [deser]
    split
    · exact noTooSmall_ok _
    · split
      · split
        · close_code
        · split
          · close_code
          · split
            · close_code
            · exact noTooSmall_map _ _ (readElems_noTooSmall _ _ _ _)
      · split
        · close_code
        · split
          · rename_i f hf; exact noTooSmall_code _ (readOffsets_noTooSmall _ _ _ f hf)
          · dsimp only
            split
            · close_code
            split
            · close_code
            split
            · close_code
            split
            · close_code
            split
            · rename_i f hf; exact noTooSmall_code _ (readOffsets_noTooSmall _ _ _ f hf)
            · split
              · rename_i f hf; exact noTooSmall_code _ (spans_noTooSmall _ _ f hf)
              · exact noTooSmall_map _ _ (readElems_noTooSmall _ _ _ _)
  | .progressiveContainer _ _ fields, data, pos, scope => by
    rw [deser]
    split
    · rename_i f hf; exact noTooSmall_code _ (readFields_noTooSmall _ _ _ f hf)
    · split
      · split
        · close_code
        · exact noTooSmall_ok _
      · split
        · close_code
        · split
          · rename_i f hf; exact noTooSmall_code _ (spans_noTooSmall _ _ f hf)
          · split
            · rename_i f hf; exact noTooSmall_code _ (readBodies_noTooSmall _ _ _ _ _ f hf)
            · exact noTooSmall_ok _
  | .compatibleUnion _ _, data, pos, scope => by unfold deser; close_code
termination_by d => (sizeOf d, 0)

theorem readElems_noTooSmall (element : Desc) (data : ByteArray) (pos : Nat) :
    ∀ ss : List Nat, NoTooSmall (readElems element data pos ss)
  | [] => by rw [readElems]; exact noTooSmall_ok _
  | span :: rest => by
    rw [readElems]
    split
    · rename_i f hf; exact noTooSmall_code _ (deser_noTooSmall _ _ _ _ f hf)
    · exact noTooSmall_map _ _ (readElems_noTooSmall element data _ rest)
termination_by ss => (sizeOf element, ss.length + 1)

theorem readFields_noTooSmall : ∀ (fields : List Desc) (data : ByteArray) (pos : Nat),
    NoTooSmall (readFields fields data pos)
  | [], data, pos => by rw [readFields]; exact noTooSmall_ok _
  | field :: rest, data, pos => by
    rw [readFields]
    split
    · split
      · rename_i f hf; exact noTooSmall_code _ (deser_noTooSmall _ _ _ _ f hf)
      · exact noTooSmall_map _ _ (readFields_noTooSmall rest data _)
    · split
      · close_code
      · exact noTooSmall_map _ _ (readFields_noTooSmall rest data _)
termination_by fields => (sizeOf fields, 0)

theorem readBodies_noTooSmall : ∀ (fields : List Desc) (slots : List (Option Value)) (data : ByteArray)
    (pos : Nat) (ss : List Nat), NoTooSmall (readBodies fields slots data pos ss)
  | _ :: rest, some _ :: slots, data, pos, ss => by
    rw [readBodies]; exact readBodies_noTooSmall rest slots data pos ss
  | field :: rest, none :: slots, data, pos, span :: ss => by
    rw [readBodies]
    split
    · rename_i f hf; exact noTooSmall_code _ (deser_noTooSmall _ _ _ _ f hf)
    · exact noTooSmall_map _ _ (readBodies_noTooSmall rest slots data _ ss)
  | [], _, data, pos, ss => by unfold readBodies; exact noTooSmall_ok _
  | _ :: _, [], data, pos, ss => by unfold readBodies; exact noTooSmall_ok _
  | _ :: _, none :: _, data, pos, [] => by unfold readBodies; exact noTooSmall_ok _
termination_by fields => (sizeOf fields, 0)

end

theorem deser_error_ne (d : Desc) (data : ByteArray) (pos scope f : Nat)
    (h : deser d data pos scope = .error f) : f ≠ Status.BUFFER_TOO_SMALL :=
  deser_noTooSmall d data pos scope f h

theorem decodeBytes_error_ne (d : Desc) (data : ByteArray) (f : Nat)
    (h : decodeBytes d data = .error f) : f ≠ Status.BUFFER_TOO_SMALL := by
  unfold decodeBytes at h
  split at h
  all_goals first
    | (split at h <;> simp only [Except.error.injEq, reduceCtorEq] at h <;> (rw [← h]; decide))
    | exact boolBytes_noTooSmall _ f h
    | exact bitListBytes_noTooSmall _ _ f h
    | skip
  all_goals first
    | (split at h
       · simp only [Except.error.injEq] at h; rw [← h]; decide
       · exact bitVectorBytes_noTooSmall _ _ f h)
    | (split at h
       · rename_i f' hf'; simp only [Except.error.injEq] at h; subst h; exact deser_error_ne _ _ _ _ _ hf'
       · split at h <;> simp only [Except.error.injEq, reduceCtorEq] at h; rw [← h]; decide)

end Ssz.Reference.V010
