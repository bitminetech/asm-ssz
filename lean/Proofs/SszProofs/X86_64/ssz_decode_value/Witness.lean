import SszProofs.X86_64.ssz_deserialize_size.Equal
import SszProofs.X86_64.ssz_deserialize_size.Witness
import SszProofs.X86_64.ssz_deserialize_size.CallD

/-! A concrete decoder entry from the measurement call on a one-field Boolean container. -/
namespace Ssz.X86_64.ssz_decode_value.Witness

open X86 Ssz.Layout Ssz.Reference Ssz.X86_64
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot_fixed)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem nonvacuous : ∃ e m a, Ssz.Contract.DecodeValue.spec.entry m a ∧ machine.admissible e m a := by
  let h := DeSer.setup_of DeSer.Witness.entry DeSer.Witness.admissible
  have hb : DeSer.Big DeSer.Witness.m DeSer.Witness.a0 := by decide +kernel
  obtain ⟨_, _, _, pre⟩ := h.head DeSer.hcode
  rw [ite_eq_right hb] at pre
  obtain ⟨_, _, _, ctx⟩ := h.ctx_part DeSer.dcode pre hb
  obtain ⟨_, _, _, zeros⟩ := h.zero_piece (by simp [routines]) DeSer.l_zero15_s ctx hb
  obtain ⟨_, _, _, fixed, _⟩ := h.top_piece DeSer.topSite zeros hb
  have hz : (rootNode DeSer.Witness.m DeSer.Witness.a0.type).sszSize ≠ 0 := by decide +kernel
  obtain ⟨_, _, _, _, _, yes, _, _⟩ := h.chk_piece DeSer.chkSite (fixed hz)
  have pass : DeSer.Setup.FixPass DeSer.Witness.m DeSer.Witness.a0 := Or.inl (by decide +kernel)
  obtain ⟨_, f, _, call⟩ := h.fix_pre DeSer.preSite (yes pass) hb hz
  have hz' : (nodeRec (descriptorAt DeSer.Witness.m DeSer.Witness.a0.type)
      (descriptorAt DeSer.Witness.m DeSer.Witness.a0.type).root).sszSize ≠ 0 := by
    rw [h.nodeRec_root]
    exact hz
  obtain ⟨B, bound, _, entry, admissible, _⟩ := h.measure_entry DeSer.decSiteF hb f call (by
    rw [(deSlot_fixed _ 0 0 hz').1]
    rfl)
  refine ⟨_, _, _, entry, admissible.1, ?_⟩
  exact bound.trans (Ssz.Proofs.Reference.CallSite.DecodeBounds.dv_stack_spec .x86_64 _ _).symm

end Ssz.X86_64.ssz_decode_value.Witness
