# Handoff: encode child call edge (hcb, hroom, hjl of EncodeCall.encode_call)
Build: sh scratchpad/b.sh <Module>. Files: lean/Proofs/SszProofs/Reference/CallSiteEncodeChild*.lean, AxiomsCallSiteEncode.lean.
Namespace Ssz.Proofs.Reference.CallSite.EncodeChild. ALL DONE, all build, no build running.

- DONE CallSiteEncodeChildRel: Body/partBody/encBody, step_elems/step_fields, slots elemSlot/nestSlot/fieldSlot,
  step fns elemStep/nestStep/fixedStep/varStep, pre states elemPre/nestBefore/nestPre/fixedPre/varBefore/varPre,
  relation EncCall (elemFixed/elemVar/fieldFixed/fieldVar, index k), walk_size, call_after.
- DONE CallSiteEncodeChildKids: fuelC (= valueFuel - 1), ChildOk, desc_up/descOf_lift (copy of DecodeEntry's), encode_of,
  fixed_kid/part_kid/nest_kid, seq_get.
- DONE CallSiteEncodeChildRead: fixed_vector_kids, fixed_container_kids, part_elem_kids, var_field_kids.
- DONE CallSiteEncodeChildMain: parent_parts, elems_ok, fields_ok, call_levels, call_ok (hcb, walk = pre ++ cb, hroom, levels).
- DONE CallSiteEncodeChildSlot: body_elems_level/body_fields_level (encBody = valueLevel branches), call_slot (hcv, hsub via child_of_slot).
- DONE CallSiteEncodeChildCall: ParentCall, CallFacts, child_walk, child_slot, encode_call_child (only he, hs, hc),
  encode_call_elem_fixed/_elem_var/_field_fixed/_field_var.
- DONE AxiomsCallSiteEncode: 26 prints, all within [propext, Classical.choice, Quot.sound]; output scratchpad/axioms-callsite-encode.txt.
Traps: `rw [hrec] at hk ⊢` with getElem proofs -> whnf timeout; use List.getElem_of_eq or generalize.
`have h : encStep .. = bytes := hw` (defeq through valueFuel) -> timeout; rw [valueFuel_eq, encWalk_succ] at hw.
`split at hr` on readFixed_succ may resolve the kind ifs itself; follow with `try (rw ...)`.
- DONE (coordinator request) CallSiteEncodeChildLen: fixed_size, nest_pre_size, var_pre_size, call_pos,
  call_pre_cb_pos (0 < pre.size + cb.size), call_len_pos (0 < encodedLength m a). No extra entry condition needed:
  ssz_size = 0 nodes take the elemVar/fieldVar branch (pre has the 4-byte hole). Axioms file now 32 prints, all allowed.
- DONE (coordinator request, reads) CallSiteEncodeChildReads (generic over D, InSpan, PartAt): ref_top, ref_place, packed_in,
  part_level, part_byteList, part_bitList, elems_kind, elem_node, field_node, place_fixed_in, place_var_in,
  elems_basic_in, elems_comp_in, elems_var_in, fields_in.
  CallSiteEncodeChildReads2 (from entry, InReads = fits + EncodeValue.readable): reads_of_span (54 s, maxHeartbeats 1e6),
  entry_parts, ref_top_reads, ref_place_reads, part_byteList_reads, part_bitList_reads, elems_basic_reads,
  elems_comp_reads, elems_var_reads, fields_reads. No case false.
- DONE (coordinator request, label 40) CallSiteEncodeChildFields: fold_sizes, fieldRecs_length, fields_count, fixedStep_size,
  offset_sum, pass1_offset, pass1_hole (151 s, maxHeartbeats 2e6), fields_count_entry, pass1_offset_entry, pass1_hole_entry.
- AxiomsCallSiteEncode: 66 prints, all allowed. No build running.
