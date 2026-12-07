import SszProofs.X86_64.ssz_serialize_size.Witness
import SszProofs.X86_64.ssz_serialize_size.Final2
import SszProofs.X86_64.ssz_serialize_size.PubMain

/-! Axiom audit of `ssz_serialize_size` on x86-64. -/
#print axioms Ssz.X86_64.ssz_serialize_size.equal
#print axioms Ssz.X86_64.ssz_serialize_size.Witness.nonvacuous
#print axioms Ssz.X86_64.SerTop.Setup.call_run
#print axioms Ssz.X86_64.ssz_serialize_size.public_trace_of_callee
