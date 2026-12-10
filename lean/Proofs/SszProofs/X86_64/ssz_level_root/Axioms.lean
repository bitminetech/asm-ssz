import SszProofs.X86_64.ssz_level_root.Step
import SszProofs.X86_64.ssz_level_root.Pub
import SszProofs.X86_64.ssz_level_root.Witness

/-! Axiom audit of the `ssz_level_root` step and of the shared recursion files. -/
#print axioms Ssz.X86_64.ssz_level_root.step
#print axioms Ssz.X86_64.MerkleRec.equalAt_mono
#print axioms Ssz.X86_64.MerkleRec.root_pub
#print axioms Ssz.X86_64.ssz_level_root.Witness.nonvacuous
