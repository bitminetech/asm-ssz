import SszProofs.X86_64.ssz_serialize.Equal
import SszProofs.X86_64.ssz_encode_value.Body

/-! `ssz_serialize` meets its contract on x86-64: `equal_of_callee` with the proved `ssz_encode_value.equal`. -/
namespace Ssz.X86_64.ssz_serialize

/-- **`ssz_serialize` meets its contract on x86-64.** -/
theorem equal : Ssz.Contract.Serialize.spec.Equal .x86_64 stepBound machine := equal_of_callee Ssz.X86_64.ssz_encode_value.equal

end Ssz.X86_64.ssz_serialize
