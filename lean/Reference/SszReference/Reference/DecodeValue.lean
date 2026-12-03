import SszReference.Reference.Decode
import SszReference.Contract.L0

/-!
Local reference of the L0 helper `ssz_decode_value`, written from its
requirements (serialization.md): it checks the `slot.scope` bytes at
`cursor.pos` as v0.1.0 `deserialize` checks a stream with that scope, the
stream ending at `ctx.end`; on acceptance it moves `cursor.pos` past the bytes
it read and `cursor.next` past each part it adds, rounded up to a multiple of
8, and, when `ctx.write` is 1, writes the value.

The result lists what memory holds after a call that writes: each entry is an
address and an `Image` whose written bytes are there. Padding is not written
by this helper; `ssz_deserialize` states the full image.
-/
namespace Ssz.Reference

open Crypto.Baseline Ssz.Layout EthLib.Serialization.Ssz

/-- The image of a caller's value at `SSZ_FORM_TOP`: its size header is the caller's. -/
def keepHeader (img : Image) : Image :=
  ⟨img.bytes, (List.range 8).foldl (fun w k => w.set! k false) img.written⟩

/-- On acceptance: the new `cursor.pos`, the new `cursor.next`, and the images written. -/
structure Decoded where
  value : Value
  pos : Nat
  next : Nat
  writes : List (Nat × Image)

/-- Reference of `ssz_decode_value` for node `i`, the slot, its scope, the cursor and
`ctx.end`. -/
def decodeValue (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) (scope pos next endAddr : Nat) :
    Except Nat Decoded :=
  match D.descOf i, D.node? i with
  | some d, some n =>
    match V010.deser d (bytesAt m pos (endAddr - pos)) 0 scope with
    | .error f => .error f
    | .ok (v, used) =>
      let pos' := pos + used
      if s.form = formPlace then
        if n.sszSize ≠ 0 then
          match fixedImage D (valueFuel D) i v with
          | some img => .ok ⟨v, pos', next, [(s.p, img)]⟩
          | none => .error noCode
        else if n.kind = kindContainer then
          match varImage D (valueFuel D) i v with
          | some img => .ok ⟨v, pos', next + img.size, [(next, img), (s.p, .data (partRefBytes (next - s.b) 1))]⟩
          | none => .error noCode
        else
          match partImage D (valueFuel D) i v with
          | some (part, count) =>
            .ok ⟨v, pos', next + roundUp8 part.size, [(next, part), (s.p, .data (partRefBytes (next - s.b) count))]⟩
          | none => .error noCode
      else
        match varImage D (valueFuel D) i v with
        | some img =>
          .ok ⟨v, pos', s.p + img.size, [(s.p, if s.form = formTop then keepHeader img else img)]⟩
        | none => .error noCode
  | _, _ => .error noCode

/-- At the root type and the caller's value, a decode of the whole input is the
`ssz_deserialize` reference's decode, once the v0.1.0 top-level rules agree:
the stream method and `decode_bytes` share one verdict for these types. -/
theorem decodeValue_value (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) (scope pos next e : Nat)
    (r : Decoded) (h : decodeValue D m i s scope pos next e = .ok r) :
    ∃ d used, D.descOf i = some d ∧ V010.deser d (bytesAt m pos (e - pos)) 0 scope = .ok (r.value, used) ∧
      r.pos = pos + used := by
  unfold decodeValue at h
  split at h
  · rename_i d n hd hn
    split at h
    · simp at h
    · rename_i v used hv
      refine ⟨d, used, hd, ?_⟩
      split at h
      · split at h
        · split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
          subst h; exact ⟨hv, rfl⟩
        · split at h
          · split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
            subst h; exact ⟨hv, rfl⟩
          · split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
            subst h; exact ⟨hv, rfl⟩
      · split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
        subst h; exact ⟨hv, rfl⟩
  · simp at h

end Ssz.Reference
