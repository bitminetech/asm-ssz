import SszProofs.X86_64.ssz_serialize.Witness
import SszProofs.X86_64.ssz_serialize.Final2
import SszProofs.X86_64.ssz_serialize.PubMain

/-! Axiom audit of `ssz_serialize` on x86-64. -/
#print axioms Ssz.X86_64.ssz_serialize.equal
#print axioms Ssz.X86_64.ssz_serialize.Witness.nonvacuous
#print axioms Ssz.X86_64.ssz_serialize.public_trace_of_callee
