# Handoff: call-site lemmas (asm-ssz reference layer)

Files: lean/Proofs/SszProofs/Reference/CallSite*.lean (namespace Ssz.Proofs.Reference.CallSite.*).
Tricks:
- put `set_option linter.constructorNameAsVariable false` at the top (the linter times out on big entry goals, error shows as "invalid MessageData.lazy").
- never let defeq compare `slotSpan`/`Within` of `(xArgs ..).field` against another form in `exact`/`:= hp`; use `have hX : (args).f = v := rfl` and `rw [hX] at hp`, or ascribe `have hp' : Within (..) n p := hp` with the args already in head form.
- direct check without lake: scratchpad/leanchk.sh <Module> (after one lake build made the setup json).

Edges:
- DONE CallSiteBase.lean: within_mono, apart_mono, apart_comm, apart_mono2, notWithin_of_apart, levelAt_of_holds, apartFromShared_mk/_mono, apartFromValue_mono.
- DONE CallSiteHashTreeRoot.lean: HashTreeRootCall.{Setup, vlArgs, lrArgs, Facts, facts, layout, shared_in, valueLevel_call}.
- DONE CallSiteHashTreeRoot2.lean: HashTreeRootCall.levelRoot_call (result gives HashTreeRoot.result m a OK m'').
- DONE CallSiteLevelRoot.lean: LevelRootCall.{stArgs, RangeSetup, subtreeRoot_call, levelRoot_of_noMixin}.
- DONE CallSiteLevelRoot2.lean: shaList_head; LevelRootCall.{hpArgs, MixSetup, hashPair_call}. GAP: hash_pair entry `Apart ctx 64 sha 88` not in L0 entries (MixSetup.ctxApart).
- DONE CallSiteShared.lean: L0Agree (desc, ctx 64, sha header 24, zero roots), context_agree, sharedReads_agree, shaInput_agree, apartFromShared_agree, walkOf_after.
- DONE CallSiteSubtree.lean: levelAt_walk, subtreeLeaves_lt; SubtreeCall.{leafArgs, LeafSetup, levelLeaf_call}.
- DONE CallSiteSubtree2.lean: SubtreeCall.{hashArgs, Node, HashSetup, node_facts, zero_root, hashPair_call}. GAPS: ctxApart, zero8 (zero roots 8-aligned for RootBuffer), zeroSha (zero roots apart from sha).
- NEXT: level_leaf -> child_level, level_root (CallSiteLeaf.lean).
- DONE CallSiteLeaf.lean: LeafCall.{clArgs, childOf, lrArgs a cn cs, work_facts, childEntry, childLevel_call, RootSetup, levelRoot_call}.
  Trick: pass ghost child (cn, cs) as explicit args and `generalize` (childOf m a).1/.2; else defeq unfolds childSlot and times out.
- NEXT: build_proof edges (CallSiteBuildProof*.lean), then measure/bounds, encode, decode.
- DONE CallSiteBuildProof.lean: BuildProofCall.{Setup, LevelState (lv, w = lv+96, i, s), Facts, facts, slotAgree, scratch_apart, size_ge, shared_in}.
- DONE CallSiteBuildProof2.lean: BuildProofCall.{vlArgs, top_sub, top_valid, valueLevel_call, initState}.
- DONE CallSiteBuildProof3.lean: subtreeRoot_walkOf; BuildProofCall.{stArgs, RangeOut, subtreeRoot_call} (result = subtreeRoot of valueLevel of (i,s): the `sib` of treeLoop).
- DONE CallSiteBuildProof4.lean: BuildProofCall.{clArgs, work_child, childLevel_call, nextState}.
  Trick: applying a function hypothesis (`top_sub he p hp`) to a rewritten hyp timed out; rewrite with an equation to the target set instead. `generalize` the childSlot term before using child_slot facts.
- NEXT: task 6 measure + bounds (CallSiteMeasure.lean), then encode (task 7), decode (task 8), AxiomsCallSite.
- DONE CallSiteMeasure.lean: Measure.{levelsOf, levelsOf_of, levels_lt, child_levels_lt, child_workNeed_lt, Fn, rank, measure (3*workNeed+rank), measure_root_sub, measure_sub_leaf, measure_leaf_root}.
- DONE CallSiteBounds.lean: Bounds.{frameRoot/Sub/Leaf, hpStack(_eq), clStack(_eq), cycle_eq, deepest_eq, rootStack/subStack/leafStack, stack_root_sub, stack_root_hash, stack_sub_leaf, stack_sub_hash, stack_leaf_child, stack_leaf_root, stack_leaf_own, *_le_contract (l <= 12), levelsOf_root_le, StepConsts, rootSteps/leafSteps/subSteps, steps_root_sub, steps_leaf_root, steps_leaf_packed, rootSteps_mono, leafSteps_mono, steps_sub_leaf}.
  GAP: L0 Merkle entries do not bound levelsOf of `node` (only root levels <= 12 in DescriptorValid); an unreachable deeper node would exceed recursiveStack.
- NEXT: encode (task 7).
- DONE CallSiteEncodeTop.lean: EncodeTop.{TopCall, encArgs, top_bytes, topSlot_eq, encodeTop_call}.
- DONE CallSiteEncodeTop2.lean: EncodeTop.{StackSetup, topCall_of, write_apart, SerSetup, serialize_measure, serialize_write, serializeSize_call}.
- DONE CallSiteEncode.lean: EncodeCall.{afv_sub, childArgs, ChildSetup, encode_call} (walk position as hypotheses hcb, hroom; NOT derived from the walk yet).
  Lesson: many "timeouts" are the per-declaration heartbeat budget running out; `set_option maxHeartbeats 1000000 in` before the docstring fixes it.
- NEXT: decode (task 8), AxiomsCallSite (task 9).
- DONE AxiomsCallSite.lean: 89 #print axioms; 49 [propext, Classical.choice, Quot.sound], 34 [propext, Quot.sound], 6 none. Output: scratchpad/axioms-callsite.txt.
- NOT DONE: decode edges (task 8: decode->decode, deserialize->decode, deserialize_size->decode); encode piece fact (derive EncodeCall.encode_call's hcb/hroom from the walk position).
  For decode: DecodeEntry2* (other agent) gives walk-level CallOk/AccOk/room_clause/child_bounds; the call-site lemma must assemble the ~20 conjuncts of DecodeValue.entry at m' from them plus frame (DecodeValueFrame.entry_frame needs only readable agreement).

## Run 2 (gap closure)
- DONE task 1: entries of level_root, subtree_root, level_leaf get 4 last conjuncts (Apart ctx 64 sha 88; zero % 8 = 0; Apart zero 2080 sha 88; levels(node) <= 12, inline Builder.info form); encode_value gets the levels one (nodeIndex). CHANGES.md row added. Frame.MerkleExtra + merkleExtra_frame (FrameContractRoot), EncodeValueFrame.entry_frame repaired.
- DONE task 2: ctxApart/zero8/zeroSha removed (MixSetup, HashSetup); CallSite.merkleExtra_agree (CallSiteShared), root_levels_le (CallSiteBase), SubtreeCall.extraOf. Top edges: HashTreeRootCall.levelRoot_call and BuildProofCall.subtreeRoot_call take `zeroAligned`; zeroApart already = Setup.zeroScratch. BuildProofCall.LevelState has new field `lev`.
- EncodeCall.encode_call temporarily takes `hjl` (child levels <= parent) -- task 4 removes with hcb/hroom.
- AxiomsCallSite builds.
- DONE task 3: CallSiteBounds: info_levels_pos, levelsOf_pos, root/sub/leaf_extra, root_stack/sub_stack/leaf_stack (1 <= l and stack <= stackBound for every entry); joint induction statement in the section comment.
- DONE coordinator request: callees transitive (level_root, subtree_root, level_leaf, hash_tree_root, build_proof); Callees.lean proves each of 16 lists = closure (decide +kernel). CHANGES row added.
- AxiomsCallSite: 119 prints, all within allowed axioms (scratchpad/axioms-callsite.txt).
- DecodeEntry3.lean (other agent) currently fails (whnf timeout line 201) -> task 5 blocked until it builds.
- NEXT: task 4 (encode child edge from walk).
- DONE (part of 4): CallSiteEncodeLevels.lean: elem_levels_lt, field_levels_lt (discharge EncodeCall.encode_call's `hjl`), encMeasure, encStack, encStack_call, enc_stack; decMeasure, dec_levels.
- DONE: decode_value entry gets levels conjunct (last, after MeasureOk); FrameContractCodec + DecodeEntry3.measureOk_of_entry repaired; CHANGES row.
- OPEN task 4: hcb/hroom of encode_call still hypotheses (needs a ChildCall relation over encStep + per-call facts from all_ok internals).
- OPEN task 5: decode edges decode->decode, deserialize->decode, deserialize_size->decode not written.
- Decode edges plan (not started; context ran out): entry now 22 conjuncts (22 = levels). Per conjunct source at a child call (j, t, scope, st):
  1 Context: context_frame; 2 IsNodeAddr: child node from the walk (elem/field); 3-6 slot/cursor alignment: caller's stack slot + same cursor;
  7-8, 12, 16, 17: child_bounds (CallOk) + caller's Fits/Apart of [pos,end); 9 form: walk passes place/nested; 10-11 cursor apart: caller entry;
  13 PartRef below next: walk (field PartRef in fixed part); 14 WriteRegion: room_clause (AccOk via aWalk_eq) + caller WriteRegion apartness;
  15 well formed: child of a well-formed type; 18 NodeBounds: same descriptor (nodeBounds_iff + hS.node); 19 scope: child_bounds;
  20 WriteOk: room_clause's ∃ st' accepted + r.next bound; 21 MeasureOk: mok_of_entry + mWalk_eq at depth; 22 levels: EncodeLevels.elem/field_levels_lt.
  Missing piece (same as encode hcb/hroom): a relation naming the child calls inside decStep with their (j, t, scope, st); CallOk/AccOk already quantify over such calls via Agree/AgreeA.
