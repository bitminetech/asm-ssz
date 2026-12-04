import SszProofs.Reference.DecodeEntry2Room
import SszProofs.Reference.DecodeEntry2Links
import SszProofs.Reference.DecodeEntry3

/-! Axioms of the decode entry bounds (W1 to W4), the child entry, the room of every call,
the measured size, and the agreement with EthLib. -/

-- repaired by the new entry conjuncts
#print axioms Ssz.Proofs.Reference.DecodeEntry.wentry_of_entry
#print axioms Ssz.Proofs.Reference.DecodeWalk.result_of_walk_decodeValue
#print axioms Ssz.Proofs.Reference.DecodeStores.decodeValue_link
#print axioms Ssz.Proofs.Reference.DecodeStores.deserialize_link

-- builder facts
#print axioms Ssz.Proofs.Reference.DecodeBounds2.info_mem8
#print axioms Ssz.Proofs.Reference.DecodeBounds2.node_mem8
#print axioms Ssz.Proofs.Reference.DecodeEntry2.info_memv
#print axioms Ssz.Proofs.Reference.DecodeEntry2.var_vf19
#print axioms Ssz.Proofs.Reference.DecodeEntry2.vector_mem

-- W1 to W4
#print axioms Ssz.Proofs.Reference.DecodeBounds2.cmp_left
#print axioms Ssz.Proofs.Reference.DecodeBounds2.label10_fits
#print axioms Ssz.Proofs.Reference.DecodeBounds2.label31_fits
#print axioms Ssz.Proofs.Reference.DecodeBounds2.label33_fits
#print axioms Ssz.Proofs.Reference.DecodeBounds2.offset4_nowrap
#print axioms Ssz.Proofs.Reference.DecodeBounds2.table4_cmp
#print axioms Ssz.Proofs.Reference.DecodeBounds2.table4_fits
#print axioms Ssz.Proofs.Reference.DecodeBounds2.mul_le
#print axioms Ssz.Proofs.Reference.DecodeBounds2.table_offset_nowrap
#print axioms Ssz.Proofs.Reference.DecodeBounds2.cmp_of_nowrap
#print axioms Ssz.Proofs.Reference.DecodeEntry2.call_nowrap

-- every call meets the bounds (child entry, no call outside the entry forms)
#print axioms Ssz.Proofs.Reference.DecodeEntry2.acc_pos
#print axioms Ssz.Proofs.Reference.DecodeEntry2.step_congr
#print axioms Ssz.Proofs.Reference.DecodeEntry2.oWalk_eq
#print axioms Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry
#print axioms Ssz.Proofs.Reference.DecodeEntry2.top_callOk
#print axioms Ssz.Proofs.Reference.DecodeEntry2.callOk_of_deserialize
#print axioms Ssz.Proofs.Reference.DecodeEntry2.callOk_of_deserializeSize
#print axioms Ssz.Proofs.Reference.DecodeEntry2.child_bounds

-- growth of cursor.next and the measured size
#print axioms Ssz.Proofs.Reference.DecodeEntry2.fixed_acc
#print axioms Ssz.Proofs.Reference.DecodeEntry2.grow_all
#print axioms Ssz.Proofs.Reference.DecodeEntry2.top_size
#print axioms Ssz.Proofs.Reference.DecodeEntry2.size_lt
#print axioms Ssz.Proofs.Reference.DecodeEntry2.measured_size_lt_deserializeSize
#print axioms Ssz.Proofs.Reference.DecodeEntry2.measured_size_lt_deserialize

-- room of every call inside an accepted call (write pass)
#print axioms Ssz.Proofs.Reference.DecodeEntry2.nonplace_next
#print axioms Ssz.Proofs.Reference.DecodeEntry2.acc_step
#print axioms Ssz.Proofs.Reference.DecodeEntry2.aWalk_eq
#print axioms Ssz.Proofs.Reference.DecodeEntry2.natural_region
#print axioms Ssz.Proofs.Reference.DecodeEntry2.room_clause
#print axioms Ssz.Proofs.Reference.DecodeEntry2.top_acc
#print axioms Ssz.Proofs.Reference.DecodeEntry2.write_pass_room

-- agreement with EthLib
#print axioms Ssz.Proofs.Reference.DecodeEntry2.topImageSize_of_decodeBytes
#print axioms Ssz.Proofs.Reference.DecodeEntry2.decode_agrees_ethlib
#print axioms Ssz.Proofs.Reference.DecodeEntry2.deserialize_agrees_ethlib
#print axioms Ssz.Proofs.Reference.DecodeEntry2.deserializeSize_agrees_ethlib

-- write mode with the acceptance condition (no side condition left)
#print axioms Ssz.Proofs.Reference.DecodeEntry2.placevar_step
#print axioms Ssz.Proofs.Reference.DecodeEntry2.write_inside
#print axioms Ssz.Proofs.Reference.DecodeEntry2.write_pass_c7
#print axioms Ssz.Proofs.Reference.DecodeEntry2.nested_vf_le

-- measure mode on every path
#print axioms Ssz.Proofs.Reference.DecodeEntry2.node_vf_fixed
#print axioms Ssz.Proofs.Reference.DecodeEntry2.mstep
#print axioms Ssz.Proofs.Reference.DecodeEntry2.mWalk_eq
#print axioms Ssz.Proofs.Reference.DecodeEntry2.measure_sums
#print axioms Ssz.Proofs.Reference.DecodeEntry2.measure_next_lt
#print axioms Ssz.Proofs.Reference.DecodeEntry2.measure_top
#print axioms Ssz.Proofs.Reference.DecodeEntry2.mb_of
#print axioms Ssz.Proofs.Reference.DecodeEntry2.measure_top_deserialize
#print axioms Ssz.Proofs.Reference.DecodeEntry2.measure_top_deserializeSize

-- the entry in named parts, and the link from the entry alone (both modes)
#print axioms Ssz.Contract.DecodeValue.writeRegion_iff
#print axioms Ssz.Contract.DecodeValue.writeOk_iff
#print axioms Ssz.Contract.DecodeValue.measureOk_iff
#print axioms Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq
#print axioms Ssz.Proofs.Reference.DecodeEntry3.nodeOf_eq
#print axioms Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry
#print axioms Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry
#print axioms Ssz.Proofs.Reference.DecodeEntry3.writeOk_of_entry
#print axioms Ssz.Proofs.Reference.DecodeEntry3.measureOk_of_entry
#print axioms Ssz.Proofs.Reference.DecodeEntry3.mb_of_entry
#print axioms Ssz.Proofs.Reference.DecodeEntry3.mok_of_entry
#print axioms Ssz.Proofs.Reference.DecodeEntry3.measure_next_entry
#print axioms Ssz.Proofs.Reference.DecodeEntry3.walk_of_write
#print axioms Ssz.Proofs.Reference.DecodeEntry3.write_inside_entry
#print axioms Ssz.Proofs.Reference.DecodeEntry3.walk_bounds_entry
#print axioms Ssz.Proofs.Reference.DecodeEntry3.decodeValue_link_entry
#print axioms Ssz.Proofs.Reference.DecodeEntry3.reference_next_lt
#print axioms Ssz.Proofs.Reference.DecodeEntry3.decodeValue_entry_projects
#print axioms Ssz.Proofs.Reference.DecodeEntry3.deserialize_entry_projects
#print axioms Ssz.Proofs.Reference.DecodeEntry3.deserializeSize_entry_projects
#print axioms Ssz.Proofs.Reference.DecodeEntry2.ssz_lt
#print axioms Ssz.Proofs.Reference.DecodeEntry2.measure_vf24
#print axioms Ssz.Proofs.Reference.DecodeEntry2.pass1_vf
#print axioms Ssz.Proofs.Reference.DecodeEntry2.call_nowrap
#print axioms Ssz.Proofs.Reference.DecodeEntry2.child_bounds
#print axioms Ssz.Contract.DecodeValue.capacity
#print axioms Ssz.Contract.Deserialize.capacity
#print axioms Ssz.Contract.DeserializeSize.capacity
