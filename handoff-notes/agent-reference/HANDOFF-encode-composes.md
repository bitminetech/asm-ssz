# Handoff: EncodeComposes
Build: cd repo; export PATH=$HOME/.cache/asm-lean/lean-4.29.1/bin:$PATH; lake build SszProofs.Reference.<Module> (2>&1 | grep -A20 error)
`lake env lean` on scratch files does not work (EthLib split). Probe with lean/Proofs/SszProofs/Reference/EncodeComposesScratch.lean (delete at end).
Files allowed: lean/Proofs/SszProofs/Reference/EncodeComposes*.lean, AxiomsEncodeComposes.lean.

## Plan
- EncodeComposesBytes: headZ (head with holes for var slots >= j), patchAt lemmas, varPass/fixedPass generic folds,
  headOfFrom = headZ len, markDelimiter = packBitsDelimited.
- EncodeComposesNodes: builder facts (flags, sszOffset prefix sums, vector sizes).
- EncodeComposesSteps: induction on reader fuel (FixedE/PartE/VarE/NestedE/SeqE), conclusions carry d.isFixed.
- EncodeComposes: main theorem + encodeValue_iff_walk etc.

## Status
- starting Bytes file.
- M1 BUILT: EncodeComposesBytes.lean (patchAt, headZ, fixedPass, varPass, assemble_eq, holeBytes_add, u32Bytes_eq). Build script: scratchpad/ec/b.sh <Module>.
- M2 BUILT: EncodeComposesBits (markDelimiter_eq), EncodeComposesNodes (container_facts, vector_facts, fieldRecs_eq, nodeRec_of, fw, headOf).
- M3 BUILT: EncodeComposesPasses (serializeEach_inv, serializeFields_inv, seqLayout, assembleSequence_eq, seqLayout_true,
  elems_basic/elems_composite/elems_var, fields_eq). Next: Steps (FixedE/PartE/VarE/NestedE/SeqE, all_ok) then main.
- M4 BUILT: EncodeComposesSer (ser_* inversions, isFixed lemmas, hw_sum, bw_inline, foldl_concat_size),
  EncodeComposesFixed (defs FixedE/PartE/VarE/NestedE/SeqE, walk_bytes/vector/container, basic_of_le, fixed_step).
  Next: EncodeComposesPart (part_step), EncodeComposesVar (var_step, nested_step, seq_step, all_ok), EncodeComposes (main).
- M5 BUILT: EncodeComposesPart (part_unfold, seqLayout_nil, elems_fixed_ok, part_step). Trap: `subst ha` with ha : a = b + partOffset m ref times out (whnf); rewrite instead.
- M6 BUILT: EncodeComposesVar (var_step, nested_step, seq_step, all_ok D m hN hne : ∀ r, FixedE ∧ PartE ∧ VarE ∧ NestedE ∧ SeqE).
  Next: EncodeComposes.lean main (encodeComposes : EncodeWalk.EncodeComposes, links), AxiomsEncodeComposes.lean.
- M7 DONE: EncodeComposes.lean (encodeComposes : EncodeWalk.EncodeComposes; encodeValue_iff_walk, serialize_iff_walk,
  serializeSize_iff_walk, walk_top_serialize), AxiomsEncodeComposes.lean: all propext/Classical.choice/Quot.sound only.
  Scratch file removed. No build running. Not done: wiring new modules into any root import file (not allowed to edit).
