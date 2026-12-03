# Handoff: codec walks (encode / decode loop references)
Build: cd repo; export PATH=$HOME/.cache/asm-lean/lean-4.29.1/bin:$PATH; lake build SszReference.Reference.EncodeWalk (by module).
Files allowed: lean/Reference/SszReference/Reference/{EncodeWalk,DecodeWalk,CodecWalk}*.lean, lean/Proofs/SszProofs/Reference/{EncodeWalk,DecodeWalk,CodecWalk,AxiomsCodecWalk}*.lean

## Findings so far
- F1 ssz_deserialize contract HoldsValue (variable type) asks bytes [img.size, value.size) = 0. All 3 ISAs zero only
  [value+8, value+measured size) (arm64 ssz.s 936-953). Bytes past the image up to size keep old contents. Contract over-asks
  (docs only say "fills every padding byte with 0"). Needs orchestrator decision: contract k < img.size, or asm zero to size.

## Status
- starting EncodeWalk.lean definitions.
- F2 ssz_decode_value entry does not make the PartRef slot [slot.p, +16) (SSZ_FORM_PLACE, variable type) apart from the part
  room at cursor.next; if they overlap the copy overwrites the PartRef and `result` is unmeetable. Link theorem takes it as hpart.

## Milestone 1 (built)
- Reference/EncodeWalk.lean: encStep/encWalk/encodeWalk, encElems, encFields(encFixedPass,encVarPass), encPart, markDelimiter,
  patchOffset, holeBytes, topSlot, serializeWalk, serializeSizeWalk.
- Reference/DecodeWalk.lean: DState, decStep/decWalk, decLeaf, decPart, decBitList, decElems, decVarEntries, checkOffsets,
  decNestedEntries, decFields (decFixedPass, varSpans, checkSpans, decBodies), decFinish, deTopWalk, deserializeSizeWalk,
  deserializeWalk (DeserializeRun).
- Proofs/.../EncodeWalkLink.lean (Ssz.Proofs.Reference.EncodeWalk): encWalk_succ, step_* lemmas, fields_passes,
  EncodeComposes (Prop), slotValue_top, walk_top, result_iff_walk_encodeValue/_serialize/_serializeSize (given EncodeComposes).
- Proofs/.../DecodeWalkLink.lean (Ssz.Proofs.Reference.DecodeWalk): decWalk_succ, fixedEntries_succ/_error, finish_*,
  lastStore/HoldsStores, DecodeComposes, TopComposes (Props), result_of_walk_decodeValue (hpart = F2),
  result_iff_walk_deserializeSize (given TopComposes), DeserializeHolds, deserializeWalk_* eqns,
  result_of_walk_deserialize (hrest = F1 gap).
Next: prove EncodeComposes (FixedOk-style induction), AxiomsCodecWalk.lean.
## Milestone 2 (built): AxiomsCodecWalk.lean, all 28 theorems propext/Classical.choice/Quot.sound only.
- Refusal order rechecked by hand vs V010.deser/decodeBytes for every kind (leaf, vectors, lists, container, bitlist, top):
  no divergence found.
## NOT DONE (next agent)
- Prove EncodeComposes: induction on reader fuel like MerkleSeq (FixedOk/PartOk/VarOk/NestedOk/SeqOk) with conclusion
  `∀ f ≥ r, ∀ out, encWalk D m f i s out = out ++ bytes` where serialize d v = ok bytes; FixedOk must also give bytes.size = sszSize.
  Needed pure lemmas: two-pass holes+patch = EthLib assemble (headOfFrom/bodiesOfFrom), sszOffset = prefix headWidth
  (ChildBuild.cf_fold), bitlist markDelimiter = packBitsDelimited (MerkleBits), uintBytes_readLE (MerklePacked).
- Prove DecodeComposes and TopComposes (walk vs decodeValue / Reference.decode, stores vs images).
- Entry side of the edges deserialize -> decode_value and deserialize_size -> decode_value (DE_TOP's call meets
  DecodeValue.entry, measure pass room vacuous, write pass room = measured size <= extent).
- No build running.
## Round 2 (coordinator decisions)
- F1 DONE: ssz_deserialize.lean: HoldsValue variable case = header kept + bytes 8..img.size (img.bytes[k]!); new writtenExtent
  (fixed: memSize; variable: min decodedSize size-field, 0 on refusal); writable uses it. reference moved above writable. CHANGES row.
- F2 DONE: ssz_decode_value.lean entry adds `(slotRef).form = formPlace → n.sszSize = 0 → slot.p + 16 ≤ next` (13th conjunct,
  before the writes clause). CHANGES row.
- DecodeWalkLink: hpart and hrest dropped; builds; AxiomsCodecWalk builds, axioms ok.
- Items 1-3 (EncodeComposes, DecodeComposes/TopComposes, entry edges) NOT started: context ran out. Plan above still holds.
- No reference definition the vector runner uses was changed (only new walk files + two contracts).
