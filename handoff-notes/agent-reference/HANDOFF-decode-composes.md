# Handoff: DecodeComposes / TopComposes
Build: scratchpad/dc/b.sh <Module> (e.g. DecodeComposesLeaf); log in scratchpad/dc/last.log.
Files allowed: lean/Proofs/SszProofs/Reference/{DecodeComposes,TopComposes,AxiomsDecodeComposes}*.lean (new only).
Imports EncodeComposesNodes (other agent's, M2 built: container_facts, vector_facts, nodeRec_of, fw, headOf).

## Findings
- F3 DecodeComposes (DecodeWalkLink) is FALSE as stated: (a) no form hypothesis: a fixed-size node with
  form NESTED/TOP gives decodeValue noCode while the walk runs decPart. The contract entry excludes it, so add FormOk.
  (b) unreachable nodes: a ByteVector[0] / BitVector[0] node (builder gives ssz 0) is allowed by DescriptorValid
  (wellFormed checks only root-reachable types; NoEmptyVector only kindVector). decodeValue: partImage none -> noCode;
  walk: decPart -> decElems -> accepts with scope 0 (en.sszSize != 0). Contract ssz_decode_value entry allows any
  node -> contract unmeetable there. Fix proposal: DescriptorValid require every node's desc wellFormed (or
  no zero-length byte/bit vector node), or decode_value entry require descOf node wellFormed. My theorems take
  `d.wellFormed = .ok ()` for the node's desc.

## Plan (Phase A = verdict, pos, next, image existence+size; Phase B = stores)
- Defs: FormOk, needW, ImgF/ImgP/ImgV (image at all fuel >= 2(N-i)+k), After, Res, WalkOk F (induction on walk fuel).
- Files: Base (stream reads, desc_fixed), Defs, Leaf (4 leaf kinds DONE), next: Bytes (byteList, bitList parts),
  FixedSeq (fixed vector in place, list of fixed elems), VarSeq (offset table), Container, Step (assemble decStep),
  Main (DecodeComposes' with FormOk + wellFormed), Top (TopComposes), Links, Entry, AxiomsDecodeComposes.

## Status
- M1 BUILT: DecodeComposesBase, DecodeComposesDefs, DecodeComposesLeaf (leaf_uint/bool/byteVector/bitVector).
- M2 BUILT: DecodeComposesBytes (PRes, part_byteList, part_bitList, highestBit_log2), DecodeComposesFixedSeq
  (LRes, fixedEntries_cons, fixed_loop, mapM_imgs, concat_size, place_fixedVector, list_fixed).
- M3 BUILT: DecodeComposesOffsets (offs, spanList, chk, checkOffsets_succ, spans_eq, nestedEntries_cons, sizeV,
  nested_loop, mapM_varImgs), DecodeComposesVarSeq (readOffsets_eq, var_tail, vector_var, list_var).
- Base no longer imports DecodeScope (DescriptorValid changed 20:08 by someone: + BitLengthFits; DecodeScope broke).
- M4 BUILT: Consume (consumes: fixed decode reads exactly its size), Fields (All2, varOffs, FieldOk, SlotOk,
  fixed_pass), Bodies (varOffs_eq, spans_fields, pickVar, readVar, readBodies_eq, pick_fieldOk, psz, bodiesNext,
  bodies_loop).
- M5 BUILT: ContImage (size lemmas, varContainer_vf, FieldPlace, varStep, var_fold), ContFacts (var_kinds,
  fieldOk_all, all2_varSpans, varSpans_fst, all2_of_spans, bodiesNext_mod8, imgV_container, fixStep, imgF_container),
  Container (CRes, fields_case: decFields vs V010 container; takes NoEmptyVector).
- M6 BUILT: StepFacts, StepConv, Step: step_ok, walkOk_all (WalkOk at every fuel; needs pos0<=e, AllValid,
  NoEmptyVector). Lemma fuel hyps are `2*(N-i) <= F+1`.
- M7 BUILT: DecodeComposesMain.decode_composes (verdict+code+pos+next vs decodeValue; hyps FormOk + node desc
  wellFormed), TopComposesBytes/Main/Thm/Final: TopComposes.top_composes (Agree: verdict+code+size vs Reference.decode,
  every valid descriptor, no extra hyp). AxiomsDecodeComposes.lean exists.
- M8 BUILT: DecodeComposesLinks: deserializeSize_link (iff, no hyp), decodeValue_link_measure (iff, write=0,
  + node desc wellFormed). AxiomsDecodeComposes: 7 theorems, all propext/Classical.choice/Quot.sound.
## NOT DONE (next agent)
- Phase B: stores. Prove that the walk's stores give the images: for each Res/PRes/LRes/CRes add
  `writes' = writes ++ ws` and `Realizes ws a img` (lastStore of ws covers every written byte of img) plus
  `ws` stays inside the value region. Needs: uintBytes_readLE (MerklePacked), packBits/unpackBits round trip for
  bit vector (padding 0) and bit list (delimiter cleared), placeImage/append/pad8 byte lemmas, lastStore_append.
  Then: DecodeComposes stores clause, TopComposes bytes clause, decode_value write=1 link, deserialize link.
- Entry side of DE_TOP -> ssz_decode_value (both passes): not started.
- Report F3 to orchestrator (see Findings).
- Phase B (stores realize images) NOT started.
