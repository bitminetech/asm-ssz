import SszReference.Reference.Adapter
import SszReference.Layout.Image
import SszReference.Reference.V010

/-!
Adapter of the L2 functions `ssz_deserialize` and `ssz_deserialize_size` onto
the unchanged EthLib `deserialize`.

The adapter gives EthLib's verdict with its refusal turned into a status
code, and on acceptance the EthLib value and the size of the value that
`ssz_deserialize` builds (`topImageSize`).
-/
namespace Ssz.Reference

open EthLib.Serialization.Ssz Ssz.Layout

/-- The decoded value and the size of its in-memory image, or the status. -/
def deserialize (D : Descriptor) (enc : ByteArray) : Except Nat (Value × Nat) :=
  match D.rootDesc with
  | none => .error noCode
  | some d =>
    match withCodes (EthLib.Serialization.Ssz.deserialize d enc) with
    | .error c => .error c
    | .ok v =>
      match topImageSize D D.root v with
      | some size => .ok (v, size)
      | none => .error noCode

theorem deserialize_error_ne (D : Descriptor) (enc : ByteArray) (c : Nat)
    (h : deserialize D enc = .error c) : c ≠ Status.BUFFER_TOO_SMALL := by
  unfold deserialize at h
  split at h
  · simp only [Except.error.injEq] at h; rw [← h]; decide
  · split at h
    · rename_i c' hc
      simp only [Except.error.injEq] at h
      subst h
      exact withCodes_error_ne_bufferTooSmall _ _ hc
    · split at h
      · simp at h
      · simp only [Except.error.injEq] at h; rw [← h]; decide

/-- On acceptance the adapter's value is EthLib's. -/
theorem deserialize_ok (D : Descriptor) (enc : ByteArray) (v : Value) (size : Nat)
    (h : deserialize D enc = .ok (v, size)) :
    ∃ d, D.rootDesc = some d ∧ EthLib.Serialization.Ssz.deserialize d enc = .ok v := by
  unfold deserialize at h
  split at h
  · simp at h
  · rename_i d hd
    refine ⟨d, hd, ?_⟩
    split at h
    · simp at h
    · rename_i v' hv
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        exact (withCodes_ok _ _).mp hv
      · simp at h

/-- The reference of `ssz_deserialize` and `ssz_deserialize_size`: v0.1.0
`decode_bytes` (`V010.decodeBytes`) for the verdict and the refusal code, and on
acceptance the value and the size of the value `ssz_deserialize` builds. -/
def decode (D : Descriptor) (enc : ByteArray) : Except Nat (Value × Nat) :=
  match D.rootDesc with
  | none => .error noCode
  | some d =>
    match V010.decodeBytes d enc with
    | .error c => .error c
    | .ok v =>
      match topImageSize D D.root v with
      | some size => .ok (v, size)
      | none => .error noCode

end Ssz.Reference
