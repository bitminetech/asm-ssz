import SszProofs.Reference.EncodeComposes

/-!
Axioms of the `EncodeComposes` proof. Each must use only `propext`,
`Classical.choice` and `Quot.sound`.
-/

open Ssz.Proofs.Reference

#print axioms EncodeComposes.encodeComposes
#print axioms EncodeComposes.encodeValue_iff_walk
#print axioms EncodeComposes.serialize_iff_walk
#print axioms EncodeComposes.serializeSize_iff_walk
#print axioms EncodeComposes.walk_top_serialize
#print axioms EncodeComposes.all_ok
#print axioms EncodeComposes.fixed_step
#print axioms EncodeComposes.part_step
#print axioms EncodeComposes.var_step
#print axioms EncodeComposes.nested_step
#print axioms EncodeComposes.seq_step
#print axioms EncodeComposes.fixedPass
#print axioms EncodeComposes.varPass
#print axioms EncodeComposes.assemble_eq
#print axioms EncodeComposes.markDelimiter_eq
#print axioms EncodeComposes.elems_var
#print axioms EncodeComposes.elems_composite
#print axioms EncodeComposes.fields_eq
#print axioms EncodeComposes.container_facts
#print axioms EncodeComposes.vector_facts
#print axioms EncodeComposes.encode_all
#print axioms EncodeComposes.desc_exists
#print axioms EncodeComposes.varPassC
#print axioms EncodeComposes.fixedPassC
#print axioms EncodeComposes.headFrom_eq
#print axioms EncodeComposes.layout_eq
#print axioms EncodeComposes.serializeEach_verdict
#print axioms EncodeComposes.serializeFields_verdict
#print axioms EncodeComposes.elemsC_var
#print axioms EncodeComposes.fieldsC_eq
#print axioms EncodeComposes.fieldsC_fixed
#print axioms EncodeComposes.enc_vector
#print axioms EncodeComposes.enc_list
#print axioms EncodeComposes.enc_container
#print axioms EncodeComposes.info_ssz_le
#print axioms EncodeComposes.node_ssz_le
#print axioms EncodeComposes.var_vf_low
#print axioms EncodeComposes.var_vf24
#print axioms EncodeComposes.caps_total
#print axioms EncodeComposes.caps_index
#print axioms EncodeComposes.filterMapM_rising
#print axioms EncodeComposes.rsum_caps
#print axioms EncodeComposes.container_size
#print axioms Ssz.Reference.V010Encode.serialize_error
#print axioms Ssz.Reference.V010Encode.serialize_error_ne
#print axioms Ssz.Contract.EncodeValue.capacity
#print axioms Ssz.Contract.Serialize.capacity
#print axioms Ssz.Contract.SerializeSize.capacity
