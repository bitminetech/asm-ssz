import SszProofs.X86_64.ssz_hash_tree_root.Witness
import SszProofs.X86_64.ssz_hash_tree_root.PubFinal

/-! Axiom audit of `ssz_hash_tree_root` on x86-64 and of the tight-bound joint induction. -/
#print axioms Ssz.X86_64.ssz_hash_tree_root.equal
#print axioms Ssz.X86_64.ssz_hash_tree_root.equal_of_edge
#print axioms Ssz.X86_64.ssz_hash_tree_root.Witness.nonvacuous
#print axioms Ssz.X86_64.MerkleRec.root_tight
#print axioms Ssz.X86_64.ssz_hash_tree_root.publicTrace
