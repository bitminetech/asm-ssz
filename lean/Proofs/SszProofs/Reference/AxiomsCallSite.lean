import SszProofs.Reference.CallSiteBase
import SszProofs.Reference.Callees
import SszProofs.Reference.CallSiteEncodeLevels
import SszProofs.Reference.CallSiteBounds
import SszProofs.Reference.CallSiteBuildProof
import SszProofs.Reference.CallSiteBuildProof2
import SszProofs.Reference.CallSiteBuildProof3
import SszProofs.Reference.CallSiteBuildProof4
import SszProofs.Reference.CallSiteEncode
import SszProofs.Reference.CallSiteEncodeTop
import SszProofs.Reference.CallSiteEncodeTop2
import SszProofs.Reference.CallSiteHashTreeRoot
import SszProofs.Reference.CallSiteHashTreeRoot2
import SszProofs.Reference.CallSiteLeaf
import SszProofs.Reference.CallSiteLevelRoot
import SszProofs.Reference.CallSiteLevelRoot2
import SszProofs.Reference.CallSiteMeasure
import SszProofs.Reference.CallSiteShared
import SszProofs.Reference.CallSiteSubtree
import SszProofs.Reference.CallSiteSubtree2

/-!
The axioms of every call-site lemma (CallSite*.lean). Each must use only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms Ssz.Proofs.Reference.CallSite.within_mono
#print axioms Ssz.Proofs.Reference.CallSite.apart_mono
#print axioms Ssz.Proofs.Reference.CallSite.apart_comm
#print axioms Ssz.Proofs.Reference.CallSite.apart_mono2
#print axioms Ssz.Proofs.Reference.CallSite.notWithin_of_apart
#print axioms Ssz.Proofs.Reference.CallSite.levelAt_of_holds
#print axioms Ssz.Proofs.Reference.CallSite.apartFromShared_mk
#print axioms Ssz.Proofs.Reference.CallSite.apartFromShared_mono
#print axioms Ssz.Proofs.Reference.CallSite.apartFromValue_mono
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.hpStack_eq
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.clStack_eq
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.cycle_eq
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.deepest_eq
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.stack_root_sub
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.stack_root_hash
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.stack_sub_leaf
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.stack_sub_hash
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.stack_leaf_child
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.stack_leaf_root
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.stack_leaf_own
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.rootStack_le_contract
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.subStack_le_contract
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.leafStack_le_contract
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.levelsOf_root_le
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.steps_root_sub
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.steps_leaf_root
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.steps_leaf_packed
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.rootSteps_mono
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.leafSteps_mono
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.steps_sub_leaf
#print axioms Ssz.Proofs.Reference.CallSite.BuildProofCall.facts
#print axioms Ssz.Proofs.Reference.CallSite.BuildProofCall.slotAgree
#print axioms Ssz.Proofs.Reference.CallSite.BuildProofCall.scratch_apart
#print axioms Ssz.Proofs.Reference.CallSite.BuildProofCall.size_ge
#print axioms Ssz.Proofs.Reference.CallSite.BuildProofCall.shared_in
#print axioms Ssz.Proofs.Reference.CallSite.BuildProofCall.top_sub
#print axioms Ssz.Proofs.Reference.CallSite.BuildProofCall.top_valid
#print axioms Ssz.Proofs.Reference.CallSite.BuildProofCall.valueLevel_call
#print axioms Ssz.Proofs.Reference.CallSite.BuildProofCall.initState
#print axioms Ssz.Proofs.Reference.CallSite.subtreeRoot_walkOf
#print axioms Ssz.Proofs.Reference.CallSite.BuildProofCall.subtreeRoot_call
#print axioms Ssz.Proofs.Reference.CallSite.BuildProofCall.work_child
#print axioms Ssz.Proofs.Reference.CallSite.BuildProofCall.childLevel_call
#print axioms Ssz.Proofs.Reference.CallSite.BuildProofCall.nextState
#print axioms Ssz.Proofs.Reference.CallSite.EncodeCall.afv_sub
#print axioms Ssz.Proofs.Reference.CallSite.EncodeCall.encode_call
#print axioms Ssz.Proofs.Reference.CallSite.EncodeTop.top_enc
#print axioms Ssz.Proofs.Reference.CallSite.EncodeTop.topSlot_eq
#print axioms Ssz.Proofs.Reference.CallSite.EncodeTop.encodeTop_call
#print axioms Ssz.Proofs.Reference.CallSite.EncodeTop.topCall_of
#print axioms Ssz.Proofs.Reference.CallSite.EncodeTop.write_apart
#print axioms Ssz.Proofs.Reference.CallSite.EncodeTop.serialize_measure
#print axioms Ssz.Proofs.Reference.CallSite.EncodeTop.serialize_write
#print axioms Ssz.Proofs.Reference.CallSite.EncodeTop.serializeSize_call
#print axioms Ssz.Proofs.Reference.CallSite.EncodeTop.top_len
#print axioms Ssz.Proofs.Reference.CallSite.HashTreeRootCall.facts
#print axioms Ssz.Proofs.Reference.CallSite.HashTreeRootCall.layout
#print axioms Ssz.Proofs.Reference.CallSite.HashTreeRootCall.shared_in
#print axioms Ssz.Proofs.Reference.CallSite.HashTreeRootCall.valueLevel_call
#print axioms Ssz.Proofs.Reference.CallSite.HashTreeRootCall.levelRoot_call
#print axioms Ssz.Proofs.Reference.CallSite.LeafCall.work_facts
#print axioms Ssz.Proofs.Reference.CallSite.LeafCall.childEntry
#print axioms Ssz.Proofs.Reference.CallSite.LeafCall.childLevel_call
#print axioms Ssz.Proofs.Reference.CallSite.LeafCall.levelRoot_call
#print axioms Ssz.Proofs.Reference.CallSite.LevelRootCall.slotAgree
#print axioms Ssz.Proofs.Reference.CallSite.LevelRootCall.levelRoot_of_noMixin
#print axioms Ssz.Proofs.Reference.CallSite.LevelRootCall.subtreeRoot_call
#print axioms Ssz.Proofs.Reference.CallSite.shaList_head
#print axioms Ssz.Proofs.Reference.CallSite.LevelRootCall.hashPair_call
#print axioms Ssz.Proofs.Reference.CallSite.Measure.levelsOf_of
#print axioms Ssz.Proofs.Reference.CallSite.Measure.levels_lt
#print axioms Ssz.Proofs.Reference.CallSite.Measure.child_levels_lt
#print axioms Ssz.Proofs.Reference.CallSite.Measure.child_workNeed_lt
#print axioms Ssz.Proofs.Reference.CallSite.Measure.measure_root_sub
#print axioms Ssz.Proofs.Reference.CallSite.Measure.measure_sub_leaf
#print axioms Ssz.Proofs.Reference.CallSite.Measure.measure_leaf_root
#print axioms Ssz.Proofs.Reference.CallSite.L0Agree.of_shared
#print axioms Ssz.Proofs.Reference.CallSite.L0Agree.shaEq
#print axioms Ssz.Proofs.Reference.CallSite.L0Agree.zeroEq
#print axioms Ssz.Proofs.Reference.CallSite.context_agree
#print axioms Ssz.Proofs.Reference.CallSite.sharedReads_agree
#print axioms Ssz.Proofs.Reference.CallSite.shaInput_agree
#print axioms Ssz.Proofs.Reference.CallSite.apartFromShared_agree
#print axioms Ssz.Proofs.Reference.CallSite.walkOf_after
#print axioms Ssz.Proofs.Reference.CallSite.levelAt_walk
#print axioms Ssz.Proofs.Reference.CallSite.subtreeLeaves_lt
#print axioms Ssz.Proofs.Reference.CallSite.SubtreeCall.levelLeaf_call
#print axioms Ssz.Proofs.Reference.CallSite.SubtreeCall.node_facts
#print axioms Ssz.Proofs.Reference.CallSite.SubtreeCall.zero_root
#print axioms Ssz.Proofs.Reference.CallSite.SubtreeCall.hashPair_call

-- Run 2: gap closure, stack bounds, transitive callees.
#print axioms Ssz.Proofs.Reference.Frame.merkleExtra_frame
#print axioms Ssz.Proofs.Reference.CallSite.root_levels_le
#print axioms Ssz.Proofs.Reference.CallSite.merkleExtra_agree
-- Gap C, gap D and the work size result (2026-12-04).
#print axioms Ssz.Proofs.Reference.Frame.shaApart_frame
#print axioms Ssz.Proofs.Reference.CallSite.not_written
#print axioms Ssz.Proofs.Reference.CallSite.afs_not
#print axioms Ssz.Proofs.Reference.CallSite.l0agree_of_kept
#print axioms Ssz.Proofs.Reference.CallSite.span_of_kept
#print axioms Ssz.Proofs.Reference.CallSite.shaApart_agree
#print axioms Ssz.Proofs.Reference.CallSite.SubtreeCall.kept_agree
#print axioms Ssz.Proofs.Reference.CallSite.SubtreeCall.HashSetup.of_kept
#print axioms Ssz.Proofs.Reference.CallSite.LevelRootCall.kept_agree
#print axioms Ssz.Proofs.Reference.CallSite.LevelRootCall.mix_kept
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.root_shaWork
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.sub_shaWork
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.leaf_shaWork
#print axioms Ssz.Proofs.Reference.CallSite.SubtreeCall.extraOf
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.info_levels_pos
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.levelsOf_pos
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.root_extra
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.sub_extra
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.leaf_extra
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.root_stack
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.sub_stack
#print axioms Ssz.Proofs.Reference.CallSite.Bounds.leaf_stack
#print axioms Ssz.Proofs.Reference.Callees.sameSet_iff
#print axioms Ssz.Proofs.Reference.Callees.reach_closed
#print axioms Ssz.Proofs.Reference.Callees.serialize_callees
#print axioms Ssz.Proofs.Reference.Callees.serializeSize_callees
#print axioms Ssz.Proofs.Reference.Callees.deserialize_callees
#print axioms Ssz.Proofs.Reference.Callees.deserializeSize_callees
#print axioms Ssz.Proofs.Reference.Callees.hashTreeRoot_callees
#print axioms Ssz.Proofs.Reference.Callees.getGeneralizedIndex_callees
#print axioms Ssz.Proofs.Reference.Callees.buildProof_callees
#print axioms Ssz.Proofs.Reference.Callees.verifyMerkleProof_callees
#print axioms Ssz.Proofs.Reference.Callees.encodeValue_callees
#print axioms Ssz.Proofs.Reference.Callees.decodeValue_callees
#print axioms Ssz.Proofs.Reference.Callees.valueLevel_callees
#print axioms Ssz.Proofs.Reference.Callees.childLevel_callees
#print axioms Ssz.Proofs.Reference.Callees.levelLeaf_callees
#print axioms Ssz.Proofs.Reference.Callees.levelRoot_callees
#print axioms Ssz.Proofs.Reference.Callees.subtreeRoot_callees
#print axioms Ssz.Proofs.Reference.Callees.hashPair_callees
#print axioms Ssz.Proofs.Reference.CallSite.EncodeLevels.elem_levels_lt
#print axioms Ssz.Proofs.Reference.CallSite.EncodeLevels.field_levels_lt
#print axioms Ssz.Proofs.Reference.CallSite.EncodeLevels.encStack_call
#print axioms Ssz.Proofs.Reference.CallSite.EncodeLevels.enc_stack
#print axioms Ssz.Proofs.Reference.CallSite.EncodeLevels.dec_levels
