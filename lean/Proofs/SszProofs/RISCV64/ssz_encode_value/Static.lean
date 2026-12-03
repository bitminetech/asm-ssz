import SszModels.RISCV64.Decode
import SszProofs.RISCV64.Layout
import SszProofs.RISCV64.Frame

/-! Static facts of the linked RISC-V `ssz_encode_value` that do not need the run-level proof.

Each fact is checked by the kernel on the Sail-certified listing. They are parts of
section 8 guarantees, not the complete `equal` theorem: see docs/models/riscv64.md. -/

namespace Ssz.RISCV64.ssz_encode_value

open Ssz.RISCV64

/-- Built code: the listed instructions are the instruction starts of the linked
bytes and the pinned Sail decoder decodes every one of them to its listed instruction. -/
theorem decodes : Decode.Decodes Image.ssz_encode_value Program.ssz_encode_value := Decode.ssz_encode_value_full

/-- Calls and control flow: every branch, jump and fall-through stays inside the
function, every call targets its recorded callee, and the only return is `c.jr ra`. -/
theorem closed : Layout.Closed Image.ssz_encode_value Program.ssz_encode_value := Layout.encode_value

/-- Stack and registers (static): a frame of 144 bytes, saved and restored registers,
in-frame stack accesses, and no write to s0, s11, gp or tp. -/
theorem frame : Frame.Disciplined Program.ssz_encode_value 144 = true := Frame.encode_value

end Ssz.RISCV64.ssz_encode_value
