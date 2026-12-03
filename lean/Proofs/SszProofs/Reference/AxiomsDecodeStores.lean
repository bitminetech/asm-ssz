import SszProofs.Reference.DecodeBounds

/-! Axioms of the decode stores (Phase B), entry-side and no-wrap theorems. -/

-- Phase B: stores
#print axioms Ssz.Proofs.Reference.DecodeStores.sOk_all
#print axioms Ssz.Proofs.Reference.DecodeStores.stores_container
#print axioms Ssz.Proofs.Reference.DecodeStores.stores_bitList
#print axioms Ssz.Proofs.Reference.DecodeStores.top_stores
#print axioms Ssz.Proofs.Reference.DecodeStores.decodeComposes
#print axioms Ssz.Proofs.Reference.DecodeStores.topComposes
#print axioms Ssz.Proofs.Reference.DecodeStores.decodeValue_link
#print axioms Ssz.Proofs.Reference.DecodeStores.deserialize_link
#print axioms Ssz.Proofs.Reference.DecodeStores.deserializeSize_link'
-- Entry side
#print axioms Ssz.Proofs.Reference.DecodeEntry.wentry_of_entry
#print axioms Ssz.Proofs.Reference.DecodeEntry.top_entry
#print axioms Ssz.Proofs.Reference.DecodeEntry.top_room
#print axioms Ssz.Proofs.Reference.DecodeEntry.entry_elem_fixed
#print axioms Ssz.Proofs.Reference.DecodeEntry.entry_elem_nested
#print axioms Ssz.Proofs.Reference.DecodeEntry.entry_cont_part
#print axioms Ssz.Proofs.Reference.DecodeEntry.entry_field_fixed
#print axioms Ssz.Proofs.Reference.DecodeEntry.entry_field_var
#print axioms Ssz.Proofs.Reference.DecodeEntry.pos_le_of_walk
#print axioms Ssz.Proofs.Reference.DecodeEntry.next_ge_of_walk
-- No-wrap facts and wrap places
#print axioms Ssz.Proofs.Reference.DecodeBounds.cmp_nowrap
#print axioms Ssz.Proofs.Reference.DecodeBounds.sub_form
#print axioms Ssz.Proofs.Reference.DecodeBounds.pos_lt
#print axioms Ssz.Proofs.Reference.DecodeBounds.bits_bytes_nowrap
#print axioms Ssz.Proofs.Reference.DecodeBounds.offsets_nowrap
#print axioms Ssz.Proofs.Reference.DecodeBounds.partref_nowrap
#print axioms Ssz.Proofs.Reference.DecodeBounds.round8_nowrap
#print axioms Ssz.Proofs.Reference.DecodeBounds.stores_in_image
#print axioms Ssz.Proofs.Reference.DecodeBounds.label10_wrap_example
#print axioms Ssz.Proofs.Reference.DecodeBounds.offset4_wrap_example
#print axioms Ssz.Proofs.Reference.DecodeBounds.table4_wrap_example
#print axioms Ssz.Proofs.Reference.DecodeBounds.mul_wrap_example
