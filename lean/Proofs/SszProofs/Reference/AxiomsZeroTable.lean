import SszProofs.Reference.ZeroTable

/-! Axiom audit of the zero hash table theorems. Each must use only `propext`,
`Classical.choice` and `Quot.sound`. -/

#print axioms Ssz.Proofs.Reference.ZeroTable.zeroSubtree_zero
#print axioms Ssz.Proofs.Reference.ZeroTable.zeroSubtree_succ
#print axioms Ssz.Proofs.Reference.ZeroTable.zeroSubtree_eq_Z
#print axioms Ssz.Proofs.Reference.ZeroTable.step0
#print axioms Ssz.Proofs.Reference.ZeroTable.step63
#print axioms Ssz.Proofs.Reference.ZeroTable.entries_chain
#print axioms Ssz.Proofs.Reference.ZeroTable.entries_get
#print axioms Ssz.Proofs.Reference.ZeroTable.bits_getElem?
#print axioms Ssz.Proofs.Reference.ZeroTable.zeroTable_of_bits
#print axioms Ssz.Proofs.Reference.ZeroTable.zeroTable_of_list
#print axioms Ssz.Proofs.Reference.ZeroTable.zeroTable_of_bytes
#print axioms Ssz.Proofs.Reference.ZeroTable.zeroTable_withTable
