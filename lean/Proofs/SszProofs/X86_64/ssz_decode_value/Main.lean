import SszProofs.X86_64.ssz_decode_value.Done
import SszProofs.X86_64.ssz_decode_value.PathA8
import SszProofs.X86_64.ssz_decode_value.PathB17
import SszProofs.X86_64.ssz_decode_value.PathC6
import SszProofs.X86_64.ssz_decode_value.PathEN5
import SszProofs.X86_64.ssz_decode_value.PathF16

/-! Baseline equivalence of the complete x86-64 decoder. -/
namespace Ssz.X86_64.ssz_decode_value

open Ssz.Contract.DecodeValue

theorem paths : Paths stepBound :=
  ⟨path_pro, path_a, path_b, path_c, path_d, path_e j67 (fun _ _ _ h => h.regionOffStack), path_f, path_g⟩

theorem equal : spec.Equal .x86_64 stepBound machine :=
  equal_of_paths paths

end Ssz.X86_64.ssz_decode_value
