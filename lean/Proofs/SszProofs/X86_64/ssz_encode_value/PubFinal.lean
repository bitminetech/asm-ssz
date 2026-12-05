import SszProofs.X86_64.ssz_encode_value.PubTwoMain
import SszProofs.X86_64.ssz_encode_value.PubDispatch
import SszProofs.X86_64.ssz_encode_value.PubTwoLeaf
import SszProofs.X86_64.ssz_encode_value.PubTwoVec
import SszProofs.X86_64.ssz_encode_value.PubBits
import SszProofs.X86_64.ssz_encode_value.PubAt60
import SszProofs.X86_64.ssz_encode_value.PubTwoBasic
import SszProofs.X86_64.ssz_encode_value.PubTwoExit
import SszProofs.X86_64.ssz_encode_value.PubK4
import SszProofs.X86_64.ssz_encode_value.PubFields
import SszProofs.X86_64.ssz_encode_value.PubVF
import SszProofs.X86_64.ssz_encode_value.PubTwoCall

/-! Public trace of the x86-64 encoder and the narrower entry used by its callers. -/
namespace Ssz.X86_64.ssz_encode_value

theorem publicTraceN : TraceN :=
  traceN_of_step (pubStepN_of_pieces {
    disp := two_dispatch
    leaf := two_leaf
    vec := two_vec
    partHead := two_part_head
    partKinds := two_part_kinds
    bits := two_bits
    at60 := two_at60
    basic := two_basic
    elemExit := two_elem_exit
    elemLoop := two_elem_loop two_call two_elem_exit
    fields := two_fields two_call
    varRun := two_var_run two_call })

theorem publicTrace : Ssz.Contract.EncodeValue.spec.PublicTrace machine :=
  publicTrace_of_traceN publicTraceN

end Ssz.X86_64.ssz_encode_value
