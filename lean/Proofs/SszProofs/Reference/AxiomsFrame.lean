import SszProofs.Reference.FrameContractCodec
import SszProofs.Reference.FrameWalk
import SszProofs.Reference.FrameProof
import SszProofs.Reference.FrameCodecWalk

/-! The axioms of the main frame lemmas: only `propext`, `Classical.choice` and `Quot.sound`. -/

open Ssz.Proofs.Reference.Frame

#print axioms descSame_of_agree
#print axioms descriptorValid_frame
#print axioms ctxFor_frame
#print axioms sharedReads_frame
#print axioms context_frame
#print axioms readFrame_all
#print axioms slot_frame
#print axioms slotValid_frame_at
#print axioms apartFromValue_frame
#print axioms valueLevel_frame
#print axioms walk_frame
#print axioms levelOf_frame
#print axioms childSlot_frame
#print axioms childLevel_frame
#print axioms leafRoot_frame
#print axioms subtreeRoot_frame
#print axioms levelRoot_frame
#print axioms images_same
#print axioms decodeValue_frame
#print axioms encodeValue_frame_at
#print axioms valueLevelWalk_frame
#print axioms childLevelWalk_frame
#print axioms walkScan_congr
#print axioms packedLeafWalk_frame
#print axioms leafWalk_frame
#print axioms leafWalkFields_frame
#print axioms subtreeWalk_frame
#print axioms levelRootWalk_frame
#print axioms readTop_frame
#print axioms valueValid_frame
#print axioms hashTreeRootWalk_frame
#print axioms ValueLevelFrame.entry_frame
#print axioms ValueLevelFrame.result_frame
#print axioms ChildLevelFrame.entry_frame
#print axioms ChildLevelFrame.result_frame
#print axioms LevelLeafFrame.entry_frame
#print axioms LevelLeafFrame.result_frame
#print axioms SubtreeRootFrame.entry_frame
#print axioms SubtreeRootFrame.result_frame
#print axioms LevelRootFrame.entry_frame
#print axioms LevelRootFrame.result_frame
#print axioms HashPairFrame.entry_frame
#print axioms HashPairFrame.result_frame
#print axioms EncodeValueFrame.entry_frame
#print axioms EncodeValueFrame.result_frame
#print axioms DecodeValueFrame.entry_frame
#print axioms DecodeValueFrame.result_frame
#print axioms proofLevels_frame
#print axioms checkLevels_frame
#print axioms buildProofWalk_frame
#print axioms buildProofPasses_frame
#print axioms nodeRec_same
#print axioms encodeWalk_frame
#print axioms encodeWalkC_frame
#print axioms encodeWalkC_top_frame
#print axioms encodeWalk_top_frame
#print axioms serializeSizeWalk_frame
#print axioms serializeWalk_frame
#print axioms decode_same
#print axioms decWalk_frame
#print axioms deTopWalk_frame
#print axioms deserializeSizeWalk_frame
#print axioms deserializeWalk_frame
#print axioms calleeFrame
