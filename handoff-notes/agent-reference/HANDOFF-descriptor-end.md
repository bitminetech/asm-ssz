# Handoff: descriptor end conjunct (2026-12-04)

## Done
- Six L2 entries add a last conjunct `a.type + (descriptorAt m a.type).size < 2 ^ 64`
  (`(D m a).size` in ssz_deserialize, ssz_deserialize_size). Caller must line added.
- New lean/Proofs/SszProofs/Reference/DescriptorEnd.lean, namespace
  `Ssz.Proofs.Reference.DescriptorEnd`: `offsets_nowrap`, and `<C>.nodes_nowrap`,
  `<C>.fields_nowrap` for C in Serialize, SerializeSize, Deserialize, DeserializeSize,
  HashTreeRoot, BuildProof. Audit AxiomsDescriptorEnd.lean builds (3 axioms only).
- Last-conjunct projection index: Serialize .2^9, SerializeSize .2^8, Deserialize .2^17,
  DeserializeSize .2^16, HashTreeRoot .2^7, BuildProof .2^10.
- DecodeEntry3 `*_entry_projects` restated to 18 and 17 conjuncts.
- DecodeEntry2Links `measure_top_deserialize`, `measure_top_deserializeSize`: obtain
  patterns end in `hvf, _` (hvf took the pair).
- ISA repairs: X86_64/ssz_hash_tree_root/Entry.lean `scratch_fits` (.1 added);
  RISCV64/ssz_serialize_size/Ctx.lean:42 and Setup.lean:168 obtain patterns (`, -` added).
- CHANGES.md row added.

## Not done / open
- lean/Proofs/SszProofs.lean and tests/runner/lean/Modules/Shared.lean are generated
  (tests/runner/generate_proof_files.py); they do not import the two new files yet.

## Build status
All build, axioms within propext, Classical.choice, Quot.sound:
AxiomsDescriptorEnd, AxiomsFrame, AxiomsCallSite, AxiomsCallSiteDecode, AxiomsCallSiteEncode,
AxiomsCodecWalk, AxiomsDecodeComposes, AxiomsDecodeEntry, AxiomsDecodeStores,
AxiomsEncodeComposes, AxiomsMerkleWalk, AxiomsZeroTable, Axioms.
ISA: RISCV64.ssz_serialize_size.Main, .Static, X86_64.ssz_hash_tree_root.Equal build.
No L2 entry frame lemmas exist in Frame*.lean, so none needed repair.
