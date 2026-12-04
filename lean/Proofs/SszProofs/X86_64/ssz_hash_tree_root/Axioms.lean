import SszProofs.X86_64.ssz_hash_tree_root.Witness

/-! Axiom audit of `ssz_hash_tree_root` on x86-64 and of the tight-bound joint induction. -/
#print axioms Ssz.X86_64.ssz_hash_tree_root.equal
#print axioms Ssz.X86_64.ssz_hash_tree_root.equal_of_edge
#print axioms Ssz.X86_64.ssz_hash_tree_root.Witness.nonvacuous
#print axioms Ssz.X86_64.MerkleTight.joint
#print axioms Ssz.X86_64.MerkleTight.root
#print axioms Ssz.X86_64.MerkleTight.sub
