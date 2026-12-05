import SszProofs.X86_64.ssz_serialize_size.Equal
import SszProofs.X86_64.ssz_encode_value.Body

/-! `ssz_serialize_size` meets its contract on x86-64: `equal_of_callee` with the proved `ssz_encode_value.equal`. -/
namespace Ssz.X86_64.ssz_serialize_size

/-- **`ssz_serialize_size` meets its contract on x86-64.** -/
theorem equal : Ssz.Contract.SerializeSize.spec.Equal .x86_64 stepBound machine := equal_of_callee Ssz.X86_64.ssz_encode_value.equal

end Ssz.X86_64.ssz_serialize_size
