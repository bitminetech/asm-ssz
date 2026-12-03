# Handoff (agent-reference, run 2)
Tasks: 1 MerkleComposes, 2 build_proof ref, 3 InScope from DescriptorValid, 4 composition links, 5 Axioms + vectors.
Build: export PATH=$HOME/.cache/asm-lean/lean-4.29.1/bin:$PATH; lake build SszProofs.Reference.<Mod> (one at a time; ISA agents build too).
Plan files: SszProofs/Reference/MerkleBase.lean (generic lemmas), MerklePacked.lean, MerkleNested.lean, MerkleComposes.lean.
Status: starting.
## Milestone 1 (built): MerkleBase, MerkleBits, MerkleNodes, MerklePacked, MerkleLevels (all in lean/Proofs/SszProofs/Reference/)
- Base: hashTreeRootAt_succ, layoutChunksAt_packed/nested, levelRoot_bounded, levelRoot_packed, ba_ext, bytesAt lemmas, option_mapM_spec
- Bits: packBits_unpack (decide +kernel byte table)
- Nodes: info_succ, node_<kind>, basic_ssz, desc_succ, desc_isBasic
- Packed: uintBytes_readLE, serialize_uint/bool, root_packed
- Levels: root_nested, childLevel_fixed/variable/fields, layout_vector/list, sequenceLayout_nested, root_seq_packed
Next: MerkleMain.lean = induction on reader fuel: FixedOk/PartOk/VarOk/NestedOk/SeqOk.
Trap: `serialize` ambiguous (Reference.serialize vs EthLib) -> write EthLib.Serialization.Ssz.serialize.
- MerkleSeq (predicates FixedOk/PartOk/VarOk/NestedOk/SeqOk, root_seq_fixed), MerkleFixed (fixed_step DONE). Next MerklePart (part_step), then var/nested/seq steps.
- MerklePart (part_step), MerkleVar (var/nested/seq steps, all_ok) DONE. Next: MerkleComposes final (nesting<=valueFuel, desc fuel, slot form).
- TASK 1 DONE: MerkleComposes.merkleComposes proved (axioms ok). Next task 2 build_proof.
- TASK 3 DONE: DecodeScope.lean (desc_inScope, rootDesc_inScope, accepts/same_value/refuses _valid). BuildProof ref written: Reference/BuildProof.lean (walkLevel/walkTree/buildProofL0), equivalence proof NOT yet. Next task 4: fuel stability + top slot validity + hashTreeRoot adapter form.
- CONTRACT CHANGE made: L0.lean SlotValid alignment -> SlotAligned (fixed in-place slots unaligned); CHANGES.md row added.
- REFACTOR in progress: predicates FixedOk..SeqOk now conclude `Corr D m L d v` (inductive in MerkleBase) instead of root equality;
  corr_root (MerkleLevels) derives root equality. Reason: need stability (level_root fuel link) + build_proof walk from Corr.
- Corr refactor DONE, all Merkle* build, merkleComposes via root_of_corr. Next: MerkleLinks.lean (corr_stable, corr_walk, desc_exists, levelRoot_contract, slotValid_root, hashTreeRoot_composes).
- MerkleLinks DONE: corr_leaf_stable, corr_subtree_stable, desc_exists, corr_walk, corr_of_levelOf, levelRoot_contract, slotValid_root, hashTreeRoot_composes (topSlot).
- Axioms.lean updated (not yet built); Composition.lean doc updated; runner adds buildProofL0 check (kinds 2,6); vector run in background.
- Task2 in progress: ProofNode.lean (nodeLevel/nodeTree, nodeTree_inside/below), ProofEth.lean (depthFor_two_pow, subtreeAt_extract, layoutChunksAt ranges) build. Next ProofCorr: withCodes(nodeRootAt) = nodeLevel by Corr induction; then walk vs siblings (B).
- ProofCorr.lean DONE: node_corr (withCodes nodeRootAt = nodeLevel on Corr). Next ProofWalk: walk vs sibling nodeLevels (B) and final buildProofL0_eq.
- ProofWalk.lean DONE (walk_ok: walk siblings = nodeLevel at sib k l; error = sib k 0 error). Next ProofBuild.lean: final buildProofL0_eq.
- TASK 2 DONE: ProofBuild.buildProof_composes, walk_eq_buildProof. Next: Axioms additions for Proof*, build Axioms, vectors result.
- Axioms.lean builds; all new theorems [propext, Classical.choice, Quot.sound] or fewer. Results in scratchpad axioms.txt.
- Vector run (with L0 walk checks) running in background; output buffered by tail until end.
Remaining gaps to report: child-slot SlotValid link (level_leaf -> level_root entry for child levels) NOT proved; decode composition left as previous agent had it.
- FINAL: vector run total failures 0 (24 min, includes buildProofL0 checks). All tasks done; no build running.
- ROUND 4: item 2 DONE (NoEmptyVector in DescriptorValid, desc_inScope_all, descOf_inScope, CHANGES row). Next item 1 child slot lemma (file ChildSlot*.lean), then item 3 table.
## Round 4 state (context low, stopped here)
DONE: item 2 (NoEmptyVector, desc_inScope_all, descOf_inScope); SlotAligned now takes memory and asks PartRef.offset%8 for place-variable slots (CHANGES row); ReadMono.lean (mono_all, part_mono, fixed_mono, var_mono). Axioms.lean updated and builds. No reference function changed -> no vector rerun needed.
OPEN item 1 (child slot lemma). Plan:
 a) childNodeSlot L k: fixed mode (nodeIndex L.a, <L.b+k*L.c, same, place>); variable (nodeIndex L.a, <walkFrom k L.b, same, nested>); fields (f.node, <L.b+f.memOffset, L.b, place>), f = field(n.element+k). Equation with childLevel via MerkleLevels.childLevel_fixed/_fields, MerkleLinks.childLevel_var (+WalkOf).
 b) child read: from parent slotValue (readFixed vf / readPart vf a (2^64-a) / readVar vf) unfold ONE level (copy case split of MerkleFixed.fixed_step, MerklePart.part_step, MerkleVar.var_step incl. parts/caps lemmas filterMapM_mem, partCapacities_mem) to get child read at fuel < vf; lift with ReadMono; caps: need a+cap <= 2^64 (partCapacities gives off+cap <= s; parent SlotFits gives v+s <= 2^64). Nested elements: readNestedSeq element k at walkFrom k a, needs a lemma extracting readNested at element k.
 c) SlotAligned child: fixed place -> True; variable field: v%8 (parent aligned + PartRef offset%8) and memOffset%8 (builder: variable field align 8 => roundUp; needs containerFields fold lemma); nested element: walkFrom k a %8 from size headers %8 (readNested) and a%8 (readVar checks off%8).
 d) SlotFits child + span containment (for ApartFromValue transfer): needs builder sizes (vector memSize = len*e.mem, field memOffset+mem <= container mem via containerFields fold, Builder.info fuel monotonicity nodesCount vs nodesCount+1).
## Round 5 (child slot, edges)
- ChildBuild.lean DONE (builds): roundUp_ge/mod, info_mono, info_le, cfStep/cf_fold, align_pos, child_info,
  container_field (field inside fixed part, memOffset % align), var_node (var node in a part: mem 16, align 8), vector_fixed.
- Next: ChildRead.lean (nested_facts, seq_facts, part_used, lifts, slotValid helpers), ChildSlot.lean (childSlot, ChildOk, G-fixed/G-part/G-var, main).
- Build helper: scratchpad/b.sh <Module> (filters output).
- ChildRead, ChildSlot (childSlot, ChildOk, fixed_child, partCapacities_bound), ChildFields (part_kind, fields_child, elems_child, walk_ge) DONE.
- Next for child slot: ChildMain.lean: part_child (container via nested_facts+fields_child; list/vector via elems_child, partUsed=elemsUsed), var_child (valueLevel_top), main child_slot from LevelOf (WalkOf, childLevel_var), ApartFromValue transfer.
- PRIORITY INSERT from coordinator (doing now): GindexWalk reference (Reference/GindexWalk.lean) + proof; then VerifyWalk check.
- GINDEX DONE: Reference/GindexWalk.lean (gindexStep/gindexRun/gindexWalk, nodeRec/fieldRec/treeDepth/GState/GOut);
  proofs GindexArith, GindexEth, GindexStep, GindexKinds, GindexTurn, GindexRel, GindexWalk (gindexWalk_eq, result_iff_walk). Axioms ok.
- Next: VerifyWalk check (coordinator item 3), then ChildMain.
- VERIFY DONE: Reference/VerifyWalk.lean (verifyStep/verifyClimb/verifyWalk) + Proofs VerifyWalk.lean (climb_eq, verifyWalk_eq, result_iff_walk). Builds.
- Now: ChildMain.lean.
- CHILD SLOT DONE: ChildMain.lean (part_child, var_child, childLevel_slot, child_slot, child_levelOf, child_apart). Next: work-need edge lemma, build_proof range (task 2), edge table.
- Axioms updated (all ok). verification-scope.json: loop_references + call_edges. Task 3 result links NOT done; work-need lemma for level_leaf->level_root NOT done.
- ROUND 6: items 1 (child_isNodeAddr) and 2 (level_shape, child_work) DONE in ChildShape.lean; Axioms updated. Items 3-6 NOT started (context low).
