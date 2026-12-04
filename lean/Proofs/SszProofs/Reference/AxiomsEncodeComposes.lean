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
