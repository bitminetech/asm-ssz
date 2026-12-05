import SszProofs.X86_64.ssz_encode_value.FL
import SszProofs.X86_64.ssz_encode_value.Shrink

/-! `BodyOK` from `body_partial`, label 40 (`fields_run`) and label 70 (`var_run`); then the
machine code of `ssz_encode_value` equals its reference. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference

theorem body_ok : BodyOK := by
  intro e m a h ih
  have sb := h.sb_eq
  obtain ⟨tr0, u0, n0, p0, cs⟩ := h.body_partial ih
  rcases cs with ⟨d, b⟩ | ⟨R0, b0⟩
  · exact ⟨tr0, u0, n0, p0, d, b⟩
  · rcases R0 with ⟨v, F, hbd⟩ | ⟨ee, c, A, V, hbd, hs⟩
    · obtain ⟨tr1, t1, n1, p1, d1, b1⟩ := h.fields_run ih hbd F
      exact ⟨_, _, _, p0.append p1, d1, by omega⟩
    · obtain ⟨tr1, t1, n1, p1, d1, b1⟩ := h.var_run ih hbd hs V
      exact ⟨_, _, _, p0.append p1, d1, by omega⟩

/-- The x86-64 machine code of `ssz_encode_value` equals its reference. -/
theorem equal : spec.Equal .x86_64 stepB machine := equal_of_body body_ok

end Ssz.X86_64.ssz_encode_value
