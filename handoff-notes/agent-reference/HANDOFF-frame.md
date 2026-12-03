# Handoff: reference frame lemmas (asm-ssz)

Files (all new, under lean/Proofs/SszProofs/Reference/):
- FrameDescriptor.lean : AgreeOn, SameBytes helpers, DescSame, D-swap of pure descriptor functions,
  DescriptorValid / CtxFor / sharedReads frame.
- FrameValue.lean : reader footprint (readFixed/readPart/readNested/readNestedSeq/readVar), slotValue,
  slotSpan, SlotFits, SlotAligned, SlotValid, ApartFromValue frame.
- FrameMerkle.lean : valueLevel, childLevel, WalkOf, LevelOf, levelRoot/leafRoot/subtreeRoot (via Corr).
- FrameContract*.lean : ValueLevel / ChildLevel entry+result transport, CalleeFrame proof.
- FrameCodec.lean, AxiomsFrame.lean : later.

Plan of proof:
- D-swap via `DescSame D D'` (scalars equal, node?/field? equal).
- Value memory frame: one-direction "some preservation" (read at m = some x, agree on footprint -> read at m' = some x).
- levelRoot frame through Corr (MerkleBase) + root_of_corr: both memories give Corr with same desc and value.

Status: (update below)
- DONE (builds): FrameDescriptor.lean (AgreeOn, sameBytes_of_agree, sb_sub, u64At_same, bytesAt_same,
  DescSame, descSame_of_agree, *_same for desc/info/NodeValid/..., descriptorValid_frame, ctxFor_frame,
  sharedReads_frame, apartFromShared_frame, context_frame, context_descSame).
- DONE (builds): FrameBuild.lean (mapM_frame, mapM_some_mem, filterMapM_congr, var_vf, bitVector_mem).
- DONE (builds): FrameRead.lean (ReadFrame, readFrame_all : DescSame D D' -> AllValid D -> NoEmptyVector D -> ReadFrame D D' m m' r).
- NEXT: FrameValue.lean (slot_frame for slotValue/slotSpan/SlotFits/SlotAligned/SlotValid; readTop/ValueValid).
- DONE (builds): FrameValue.lean (SlotSame, slot_frame, slotValid_frame, apartFromValue_frame, slot_frame_at, slotValid_frame_at).
- DONE (builds): FrameMerkle.lean (view swap *_same for Level builders/valueLevel/childSlot/childLevel/levelRoot/leafRoot/subtreeRoot/workNeed;
  SlotAgree structure; valueLevel_mem, valueLevel_frame, walk_frame, walk_frame_level, levelOf_frame, childSlot_frame, childLevel_frame).
- NEXT: FrameContractLevel.lean (ValueLevel/ChildLevel entry+result transport, calleeFrame proof), then FrameRoot.lean (Corr-based levelRoot/leafRoot/subtreeRoot).
- DONE (builds): FrameContractLevel.lean (levelAt_same, slotAt_same, apart_of_disjoint, ValueLevelFrame.{slotAgree,args_frame,entry_frame,readable_frame,ref_frame,result_frame}, ChildLevelFrame.{same}, CalleeFrameStmt, calleeFrame; checked calleeFrame : Ssz.RISCV64.ssz_child_level.CalleeFrame via temp file, deleted).
- DONE (builds): FrameRoot.lean (corr_at, corr_cases, corr_leaf_eq, corr_pair, leafRoot_frame, subtreeRoot_frame, levelRoot_frame, valueFuel_ge).
- DONE (builds): FrameContractRoot.lean (LevelLeafFrame/SubtreeRootFrame/LevelRootFrame entry_frame need SameBytes m m' a.work 8 too [finding: WorkFor reads work.size, which is writable not readable]; result_frame; HashPairFrame entry/result).
- NEXT: walk references (valueLevelWalk etc.), codec (encode/decode), readTop/ValueValid, AxiomsFrame.
- DONE (builds): FrameCodec.lean (images_same, fixed/part/var/topImage_same, decodeValue_frame, encodeValue_frame, encodeValue_frame_at).
- DONE (builds): FrameContractCodec.lean (EncodeValueFrame / DecodeValueFrame: entry_frame, result_frame : result m' -> result m).
- NEXT: walk versions (FrameWalk.lean), readTop/ValueValid, AxiomsFrame.lean.
- DONE (builds): FrameWalk.lean (walk refs, readTop/ValueValid/valueOf/hashTreeRootWalk frames), AxiomsFrame.lean (all 48 lemmas: only propext/Classical.choice/Quot.sound). NEXT: buildProofWalk frame (optional), encodeWalk/decWalk (not started).
- DONE: FrameProof.lean (proofLevels/checkLevels/buildProofWalk/buildProofPasses frames); AxiomsFrame has 52 #print axioms, all within propext/Classical.choice/Quot.sound. NOT DONE: encodeWalk/encWalk and decWalk/deTopWalk/decode stores memory frames.
## Round 2 (coordinator: codec walks + call-site edges)
- DONE (builds): FrameCodecWalk.lean: nodeRec_same, encodeWalk_frame, encTop_eq, encodeWalk_top_frame, serializeSizeWalk_frame, serializeWalk_frame (equal results, via EncodeComposes.encodeComposes);
  decode_same, SameRun, decWalk_frame, deTopWalk_frame, deserializeSizeWalk_frame (equal), deserializeWalk_frame (same verdict/size/zero fill; stores list not shown equal: links fix stores only via images).
- AxiomsFrame: 62 lemmas, all within propext/Classical.choice/Quot.sound.
- NOT DONE (context): item 2 (encode->encode, decode->decode call-site transport lemmas) and item 3 (11 Merkle call edges).
  Note for item 2 decode: DecodeValueFrame.entry_frame/result_frame need agreement only on readable (shared reads, slot 32, cursor 16, [pos,end)); written value bytes and size headers are not read.
