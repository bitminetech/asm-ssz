import SszProofs.Reference.EncodeWalkLink
import SszProofs.Reference.DecodeWalkLink
import SszProofs.Reference.EncodeWalkCheck

/-!
Axioms of the codec walk theorems. Each must use only `propext`,
`Classical.choice` and `Quot.sound`.
-/

open Ssz.Proofs.Reference

#print axioms EncodeWalk.encWalk_succ
#print axioms EncodeWalk.step_top_container
#print axioms EncodeWalk.step_top_part
#print axioms EncodeWalk.step_place_part
#print axioms EncodeWalk.step_place_container
#print axioms EncodeWalk.step_place_vector
#print axioms EncodeWalk.step_place_bytes
#print axioms EncodeWalk.fields_passes
#print axioms EncodeWalk.slotValue_top
#print axioms EncodeWalk.scratchNeed_eq
#print axioms EncodeWalk.walk_top
#print axioms EncodeWalk.result_iff_walk_encodeValue
#print axioms EncodeWalk.result_iff_walk_serialize
#print axioms EncodeWalk.result_iff_walk_serializeSize
#print axioms DecodeWalk.decWalk_succ
#print axioms DecodeWalk.fixedEntries_succ
#print axioms DecodeWalk.fixedEntries_error
#print axioms DecodeWalk.finish_error
#print axioms DecodeWalk.finish_ok
#print axioms DecodeWalk.nodeIndex_lt
#print axioms DecodeWalk.result_of_walk_decodeValue
#print axioms DecodeWalk.fits_bytes
#print axioms DecodeWalk.result_iff_walk_deserializeSize
#print axioms DecodeWalk.deserializeWalk_small
#print axioms DecodeWalk.deserializeWalk_refuse
#print axioms DecodeWalk.deserializeWalk_room
#print axioms DecodeWalk.deserializeWalk_ok
#print axioms DecodeWalk.result_of_walk_deserialize
#print axioms EncodeWalk.encWalkC_succ
#print axioms EncodeWalk.typedValue_some
#print axioms EncodeWalk.foldlM_ok_eq
#print axioms EncodeWalk.foldlM_prefix
#print axioms EncodeWalk.foldlM_error
#print axioms EncodeWalk.stepC_ok
#print axioms EncodeWalk.stepC_error
#print axioms EncodeWalk.encWalkC_ok
#print axioms EncodeWalk.encWalkC_error
