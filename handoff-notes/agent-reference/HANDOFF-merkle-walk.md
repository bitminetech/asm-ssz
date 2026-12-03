# Handoff: Merkle loop-level references (agent merkle-walk)
Build: sh scratchpad/b.sh <ProofModule>  (or lake build SszReference.Reference.<M>). One build at a time.
Files (all NEW): Reference/{ValueLevelWalk,SubtreeWalk,LevelWalk,HashTreeRootWalk,BuildProofWalk}.lean,
Proofs/SszProofs/Reference/{ValueLevelWalk,SubtreeWalk,LevelWalk,...,AxiomsMerkleWalk}.lean
## Findings so far (assembly read, arm64)
- value_level: branch-level same as valueLevel. Differences: depth = bitLength(chunks-1) (needs = depthFor);
  basic element test is kind <= BOOLEAN (needs no kind-0 node; DescriptorValid gives it).
- level_root / build_proof test mixin != 0; reference tests mixin = 1 (same since mixin <= 1 on LevelOf).
- subtree_root: ignores leaf status (always OK). Caps m = min(count-lo, 2^depth) only when depth < 63.
- FINDING: subtree_root writes the leaf work size only when mode != packed; level_leaf entry asks
  WorkFor (max 8 leafWorkNeed) always -> entry not met for packed levels (garbage size). Contract issue.
## Status
- starting ValueLevelWalk
- DONE (build ok): Reference/ValueLevelWalk.lean + Proofs ValueLevelWalk.lean (levelDepth_eq, kind_ne_zero, valueLevelWalk_eq,
  walkScan_eq, childLevelWalk_eq, ValueLevel.result_iff_walk, ChildLevel.result_iff_walk).
- DONE: Reference/SubtreeWalk.lean (mergeRun, leafTurn, leafLoop, closeRun, subtreeLeaves, subtreeWalk, work layout defs);
  Proofs SubtreeArith.lean, SubtreeWalk.lean (subtreeWalk_eq with hcap: 63<=depth -> count <= lo+2^depth).
- FINDING 2: depth>=63 no cap: wrong only if count > lo + 2^depth (needs level depth 64, >2^63 leaves).
- NEXT: SubtreeContract.lean (work split lemmas, result_iff_walk, cap from Corr when depth = L.depth).
- DONE: Proofs SubtreeContract.lean (info_work_ge, own_le_need, valueLevel_depth, walkOf_same, corr_count, leafRoot_walkOf,
  SubtreeRoot.level_depth/subtree_work/cap_of_entry/result_iff_walk).
- DONE: Reference/LevelWalk.lean (packedCopyCount, packedLeafWalk, leafWalk, leafWalkFields, leafChild*At/Size, mixinBytes,
  levelRootWalk) + Proofs LevelWalk.lean (packedLeafWalk_eq, mixinBytes_eq, leafWalk_eq, levelRootWalk_eq, level_mixin,
  LevelLeaf.leaf_work/result_iff_walk, LevelRoot.result_iff_walk).
- NEXT: HashTreeRootWalk (ref+proof), BuildProofWalk (ref+proof), AxiomsMerkleWalk.
- DONE: Reference/HashTreeRootWalk.lean + Proofs HashTreeRootWalk.lean (typedValue_some, scratchNeed_eq, scratch_work,
  HashTreeRoot.result_iff_walk). AxiomsMerkleWalk.lean written and builds; all axioms ok.
- NOW: BuildProofWalk (treeLoop q-accumulation, proofLevels; claim proofLevels = walkLevel.map reverse).
- DONE: Reference/BuildProofWalk.lean (idxBit, treeLoop, proofLevels, buildProofWalk) + Proofs BuildProofWalkTree.lean
  (idxBit_one, xor_even/odd, map_map, map_congr, leafPart, tree_eq). NEXT: Proofs BuildProofWalk.lean (treePart, levels_eq,
  buildProofWalk_eq, BuildProof.result_iff_walk), then add to AxiomsMerkleWalk.
- DONE: Proofs BuildProofWalk.lean (treePart, proofLevels_unfold, childLevel_mixin, treePart_eq, level_step, levels_eq,
  buildProofWalk_eq, walk_length, BuildProof.result_iff_walk). AxiomsMerkleWalk updated: 38 theorems, all within
  propext/Classical.choice/Quot.sound (scratchpad agent-reference/axioms-merkle-walk.txt). No build running.
- x86-64 and RISC-V subtree_root have the same cap at 63 and the same packed skip of the leaf work size.
FINAL. Open: packed leaf-work entry finding; depth>=63 cap finding (hcap hypothesis; cap_of_entry covers L.depth<=63 or whole tree).
## Round 2 (coordinator decisions) DONE
- subtreeLeaves caps when depth < 64 (asm fixed). subtreeWalk_eq hyp now 64<=depth; subtreeWalk_eq_u64 (count<2^64, no side condition);
  SubtreeRoot.result_iff_walk has no cap hypothesis (cap_of_entry removed). SubtreeRoot.status_ok, levelAt_count_lt.
- Contract ssz_level_leaf.lean: Work conditions and work footprint only when mode != packed; CHANGES.md row. leaf_work updated.
  LevelLeaf.status_ok. ChildMain still builds. RISC-V ssz_level_leaf/Static (uses only callees) not rebuilt.
- Pass 0: Reference BuildProofWalk.lean qLoop, checkLevels, buildProofPasses; Proofs BuildProofWalkPasses.lean
  (qLoop_eq, treeCheck, checkLevels_unfold, check_eq, write_pass_ok, passes_eq).
- No-wrap: Proofs MerkleWalkBounds.lean (levelAt_lt, node_chunks_lt, bitLength_spec/le, levelDepth_le, subtreeLeaves_lt,
  subtree_index_lt, merge_j_lt, merge_k_lt, subtree_work_fits, packed_index_lt, packed_copy_le, gindex_bits_lt, q_step_lt,
  sib_lo_lt, branch_slot_fits). Open (need SlotFits): count*ssz_size and len+31 (value_level), a+32*index+t (level_leaf),
  b+index*c and v+size (child_level).
- AxiomsMerkleWalk: 61 theorems, all within allowed axioms. No build running.
## Round 3 DONE: Proofs MerkleWalkBounds2.lean
- builder: info_mem_pos (fixed type mem >= 1), info_vf_ge (var type value_fixed >= 8), flat_ssz_le_mem, node_* wrappers.
- slot_p_lt (valid slot p < 2^64), apart_bound (bytes apart from a value: n + k <= 2^64), elements_packed, part_packed,
  packed_cover (packed data inside value span, fits, count = ceil(b/32)), child_p_lt.
- ValueLevel.packed_nowrap (a+b <= 2^64, b+96 <= 2^64, b+31 < 2^64), LevelLeaf.copy_nowrap, ChildLevel.child_nowrap.
- OPEN (missing entry condition): BitList `count + 7` in ssz_value_level wraps if count >= 2^64-7; needs BitList limit <= 2^64-8.
- Trap: obtain from spec.entry then applying hypotheses with `D m a`/`a.level` timed out in whnf; generalize them first.
- AxiomsMerkleWalk: 73 theorems ok. No build running.
## Round 4 DONE: BitLengthFits
- Descriptor.lean: new Descriptor.BitLengthFits (BitVector/BitList length <= 2^64-8) as last conjunct of DescriptorValid; CHANGES row.
- Fixed: DecodeScope.lean:145 (.1 added), ChildMain.lean:138 (pattern + `_`), EncodeComposes.lean:24 (.1 added).
- New Proofs MerkleWalkBits.lean: bitLengthFits_of_valid, bits_nowrap, bitList_count_le, bitList_ssz_zero, bitList_level_le,
  ValueLevel.bitList_nowrap. All 4 Axioms* modules build; no sorryAx.
- ISA files that BUILD a DescriptorValid with explicit last component (will break): ARM64/ssz_get_generalized_index/Example.lean:138
  (entry_holds refine ⟨..., ?_, ?_, ?_, ?_⟩, last bullet proves NoEmptyVector), RISCV64/ssz_get_generalized_index/Example.lean:57
  (valid refine ⟨..., ?_⟩ last proves NoEmptyVector). Safe: X86_64 .../Entry.lean:126,130,174; ARM64 .../Sim.lean:96,130,324.
