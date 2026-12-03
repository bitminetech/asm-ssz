# Handoff: Merkle entry gaps C and D, work size result (2026-12-04)

Contract rows: lean/Reference/SszReference/Contract/CHANGES.md (two rows of 2026-12-04, top).

## New conjuncts (last, after the levels conjunct `... ≤ Builder.maxLevels`)
- ssz_level_root entry (22 conjuncts now; 20, 21, 22):
  `Apart a.desc (D m a).size (ctxSha m a.ctx) 88 ∧ ApartFromValue (D m a) m a.node a.slot (ctxSha m a.ctx) 88 ∧
   a.work + workSize m a.work < 2 ^ 64`
- ssz_subtree_root entry (28 conjuncts; 26, 27, 28): the same three.
- ssz_level_leaf entry (22 conjuncts; 20, 21, 22): the first two, then
  `((L m a).mode ≠ modePacked → a.work + workSize m a.work < 2 ^ 64)`.
- ssz_hash_tree_root entry: last `a.scratch + scratchSize m a.scratch < 2 ^ 64` (7 conjuncts).
- ssz_build_proof entry: last `a.scratch + scratchSize m a.scratch < 2 ^ 64` (10 conjuncts).
- Accessors: CallSite.Bounds.root_shaWork / sub_shaWork / leaf_shaWork (gives `Frame.ShaApart m ctx desc node slot ∧ wend`);
  root_extra / sub_extra / leaf_extra still give `Frame.MerkleExtra`.
- `Frame.ShaApart m c d i s := Apart d (descriptorAt m d).size (ctxSha m c) 88 ∧ ApartFromValue (descriptorAt m d) m i s (ctxSha m c) 88`.

## LeafKeep decision: result form
- ssz_subtree_root result: new last conjunct `workSize m' a.work = workSize m a.work`.
- ssz_level_leaf result: new last conjunct `(L₀.mode ≠ modePacked → workSize m' a.work = workSize m a.work)`.
- Footprints (readable, writable) unchanged; ssz_level_root unchanged (no caller needs it; its x86 step stays valid).
- Restated: LevelLeafFrame.result_frame, SubtreeRootFrame.result_frame (extra conjunct, m'' vs m'),
  LevelWalk.LevelLeaf.result_iff_walk, SubtreeContract.SubtreeRoot.result_iff_walk (extra conjunct on the right).

## Setups
- SubtreeCall.Kept m m' a := ∀ p, SubtreeRoot.readable m a p → ¬SubtreeRoot.writable m a p → m' p = m p.
- SubtreeCall.LeafSetup m m' a x k: fields `keep : Kept m m' a`, walk, x8, xFits, xWork, idx, hk, lwSize
  (agree and span removed; `kept_agree he hs.keep : L0Agree ∧ AgreeOn slotSpan`).
- levelLeaf_call (b) adds `(SL m a).mode ≠ modePacked → workSize m'' lw = workSize m' lw`.
- SubtreeCall.HashSetup unchanged; `HashSetup.of_kept he hk`.
- LevelRootCall.Kept (same shape over LevelRoot.readable/writable), LevelRootCall.kept_agree, mix_kept (ctxSame, shaHead of MixSetup).
- Generic: CallSite.Written, not_written, afs_not, l0agree_of_kept, span_of_kept, shaApart_agree (CallSiteShared).
- RootSetup, RangeSetup, HashTreeRootCall.Setup, BuildProofCall.Setup unchanged (no hash between entry and call, or already agree on readable only).
- BuildProofCall.subtreeRoot_call (b) adds `workSize m'' w = workSize m' w` (for LevelState.wEnd after a call).

## Build
- AxiomsCallSite: 130 prints, all within propext/Classical.choice/Quot.sound (scratchpad agent-reference/axioms-callsite-merkle.txt).
- Other axioms modules (Axioms, AxiomsMerkleWalk, AxiomsFrame, AxiomsCallSiteEncode, AxiomsZeroTable, AxiomsCodecWalk,
  AxiomsEncodeComposes, AxiomsDecodeComposes, AxiomsDecodeStores, AxiomsDecodeEntry, AxiomsCallSiteDecode): all build,
  only propext/Classical.choice/Quot.sound (axioms-merkle-entries.txt). DONE.
- ISA files will break where they destructure the subtree/leaf result (extra conjunct) or LeafSetup (agree/span fields).
