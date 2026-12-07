import SszProofs.RISCV64.ssz_decode_value.PubGA6
import SszProofs.RISCV64.ssz_decode_value.PubGB9
import SszProofs.RISCV64.ssz_decode_value.PubGC4
import SszProofs.RISCV64.ssz_decode_value.PubGD3
import SszProofs.RISCV64.ssz_decode_value.PubGE7
import SszProofs.RISCV64.ssz_decode_value.PubGF16

namespace Ssz.RISCV64.ssz_decode_value

open Ssz.Contract.DecodeValue

/-- The two-run trace for every admissible stack bound, including recursive calls. -/
theorem Pub.decTraceAll : Pub.DecTraceAll :=
  Pub.decTraceAll_of_steps
    (Pub.decTraceStep_of_pairs
      (Pub.bodyPair_of_groups Pub.groupAT Pub.groupBT Pub.groupCT Pub.groupDT Pub.groupET Pub.groupFT))
    Pub.decTraceMono

/-- The initial next word can differ when the slot is not in place. Recursive calls still
use the exact full-cursor agreement proved by `decTraceAll`. -/
theorem Pub.decTraceTop (B : Nat) (m : Ssz.RISCV64.Machine.Bytes) (a : Args)
    (he : entry m a) (hB : frameBytes * rank m a ≤ B) : Pub.DecTraceTopAt B m a :=
  Pub.decTraceAtOn_mono hB
    (Pub.decTraceTop_step_of_pairs
      (Pub.bodyPair_of_groups Pub.groupAT Pub.groupBT Pub.groupCT Pub.groupDT Pub.groupET Pub.groupFT)
      _ m a he rfl (fun B' mc ca _ ent fit bound => Pub.decTraceAll B' mc ca ent fit bound))

/-- RISC-V decode has the same architectural trace for calls with equal public inputs. -/
theorem publicTrace : spec.PublicTrace machine :=
  Pub.publicTrace_of_traceAll Pub.decTraceAll

end Ssz.RISCV64.ssz_decode_value
