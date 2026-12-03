# Handoff: decode entry bounds (W1-W4), child entry, room, EthLib agreement — DONE
Build: scratchpad/de/b.sh <full module name> ; log scratchpad/de/last.log. Backups of the
original contracts: scratchpad/orig_*.lean, orig_CHANGES.md. Axioms list: scratchpad/de/axioms-decode-entry.txt.

## Contracts (built; CHANGES.md row added, newest first)
- ssz_deserialize / ssz_deserialize_size entry, last conjuncts: `byteListCount < 2^32`,
  `serialized + offset + count ≤ 2^63`, `∀ j k, node? j = some k → k.sszSize < 2^62`,
  `∀ j k, node? j = some k → k.kind = kindVector → k.length < 2^62`.
- ssz_decode_value entry, last conjuncts: `endAddr − pos < 2^32`, `endAddr ≤ 2^63`, the two node
  bounds, and `scope < 2^32 ∨ scope = n.sszSize` (5th; docs line missing in serialization.md).
- Repairs: DecodeEntry.wentry_of_entry, DecodeWalkLink.result_of_walk_decodeValue (`hwf, _⟩`).
  All six axioms modules build; FrameContractCodec (frame agent) still builds.

## New files (all built, no sorry; axioms propext/Classical.choice/Quot.sound only)
- DecodeBounds2: DescBounds, Al8, cf_mem8, info_mem8 (mem ≤ 8 ssz), node_mem8, label10/31/33_nowrap,
  offset4_nowrap, table4_nowrap, table_offset_nowrap, mul_nowrap, cmp_of_nowrap.
- DecodeBounds2Wrap: vf_wrap_example (p + value_fixed at label 473, refused path).
- DecodeEntry2: WEntry2, CallOk, Agree, acc_pos, foldlM_congr, *_congr loops, step_congr, oWalk, oWalk_eq.
- DecodeEntry2Top: callOk_of_entry, top_callOk, callOk_of_deserialize(Size), child_bounds, call_nowrap,
  topImageSize_of_decodeBytes, decode_agrees_ethlib, deserialize_agrees_ethlib, deserializeSize_agrees_ethlib.
- DecodeBounds2Grow: info_memv, cf_vf, wsum_*, var_vf19 (vf ≤ 19 Σfw), foldlM_grow/exact, fixed_acc, Grow,
  GrowAt, finish_inv, part_grow, fields_grow. DecodeBounds2Size: grow_step, grow_all, top_size, size_lt,
  measured_size_lt_deserialize(Size).
- DecodeEntry2Acc/Acc2: inPlaceOf, AccOk, AgreeA, nonplace_next, vector_mem, foldlM_acc, *_acc loops,
  field_room, bodies_acc, fields_acc. DecodeEntry2Room: acc_step, aWalk, aWalk_eq, natural_region,
  room_clause, top_acc, top_size_fixed, write_pass_room.
- AxiomsDecodeEntry (built).

## Findings / open
- p + value_fixed (label 473) can wrap on a refused path (vf_wrap_example); missing condition to bound it:
  every node has value_fixed below 2^62. Harmless argument (pass 1 refuses first) is informal.
- next sums in a refused measure run (other than 473) not formally bounded; accepted runs are (AccOk, N = size).
- Write mode, refused call: accepted children can write past its room (room clause only for accepted
  calls) -> decode_value frame needs e.g. "when ctx.write is 1 the reference accepts" (write pass meets it).
- decode_value measure mode standalone: result's HoldsU64 needs r.next < 2^64; entry has no condition.

## Round 2 (coordinator decisions) — DONE except contract-level bridge of c7/c8
- Contracts: +value_fixed < 2^62 (all three); decode_value +c7 (write: accepted, r.next < 2^64, r.next ≤ next+room / p+room)
  +c8 (measure: fixed slot.p+mem < 2^63; var base+24+32(end−pos) < 2^62, as two implications). CHANGES row added.
- AccOk changed: r.next ≤ N and v ≤ next only for variable-size calls (fixed parents now covered).
- New: DecodeEntry2Write (aChild, placevar_step, write_inside, write_pass_c7), DecodeEntry2Measure (VfB, MB, MOk,
  info_vf_fixed, node_vf_fixed, foldlM_range'_congr, *_m loops, mstep, mWalk, mWalk_eq, measure_sums, measure_next_lt,
  measure_top, nested_vf_le), DecodeEntry2Links (mb_of, measure_top_deserialize(Size)). fields_grow now also gives
  v + vf ≤ st''.next. DecodeBounds2Wrap deleted.
- All 6 reference axioms modules + AxiomsDecodeEntry + AxiomsFrame build; no sorry.
- OPEN: a lemma that applies the c8 (or c7) conjunct of DecodeValue.entry (measure_entry) times out in whnf
  (even `have h := he.2...2`); mb_of takes the two implications. Bridge left as plumbing.
