import SszProofs.Reference.CallSiteDecodeTop2
import SszProofs.Reference.CallSiteDecodeBounds

/-! Axioms of the decode call-site lemmas (expected: propext, Classical.choice, Quot.sound). -/

open Ssz.Proofs.Reference.CallSite

-- the relation and the extraction
#print axioms DecodeRel.step_hit
#print axioms DecodeRel.extract
#print axioms DecodeRel.call_ok
#print axioms DecodeRel.call_mok
#print axioms DecodeRel.call_acc
#print axioms DecodeRel.call_levels
#print axioms DecodeRel.call_var
-- the walk against the reference
#print axioms DecodeRef.walk_same
#print axioms DecodeRef.ref_walk
#print axioms DecodeRef.ref_region
-- decode_value -> decode_value
#print axioms DecodeChild.child_nums
#print axioms DecodeChild.child_entry_core
#print axioms DecodeChild.child_reference
#print axioms DecodeChild.child_result
#print axioms DecodeChild.child_readable
#print axioms DecodeChild.top_callOk
#print axioms DecodeChild.top_mok
#print axioms DecodeChild.measure_call
#print axioms DecodeChild.parent_region
#print axioms DecodeChild.child_vr
#print axioms DecodeChild.write_call
-- DE_TOP (deserialize_size, deserialize)
#print axioms DecodeTop.top_walk_eq
#print axioms DecodeTop.top_callOk'
#print axioms DecodeTop.top_entry_core
#print axioms DecodeTop.top_result
#print axioms DecodeTop.top_readable
#print axioms DecodeTop.top_measure
#print axioms DecodeTop.top_vr
#print axioms DecodeTop.top_write
-- bounds
#print axioms DecodeBounds.cont_levels
#print axioms DecodeBounds.call_frames
#print axioms DecodeBounds.stack_call
#print axioms DecodeBounds.dv_stack
#print axioms DecodeBounds.decodeStack_eq
#print axioms DecodeBounds.dv_stack_spec
#print axioms DecodeBounds.top_stack
#print axioms DecodeBounds.top_stack_exact
