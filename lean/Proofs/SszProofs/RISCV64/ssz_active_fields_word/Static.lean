import SszModels.RISCV64.Decode
import SszProofs.RISCV64.Layout
import SszProofs.RISCV64.Frame

/-! Static facts of the linked RISC-V `ssz_active_fields_word` that do not need the run-level proof.

Each fact is checked by the kernel on the Sail-certified listing. They are parts of
section 8 guarantees, not the complete `equal` theorem: see docs/models/riscv64.md. -/

namespace Ssz.RISCV64.ssz_active_fields_word

open Ssz.RISCV64

set_option maxRecDepth 100000

/-- Built code: the listed instructions are the instruction starts of the linked
bytes and the pinned Sail decoder decodes every one of them to its listed instruction. -/
theorem decodes : Decode.Decodes Image.ssz_active_fields_word Program.ssz_active_fields_word :=
  Decode.ssz_active_fields_word_full

/-- Calls and control flow: every branch, jump and fall-through stays inside the
function, every call targets its recorded callee, and the only return is `c.jr ra`. -/
theorem closed : Layout.Closed Image.ssz_active_fields_word Program.ssz_active_fields_word := by
  decide +kernel

/-- Stack and registers (static): a leaf without a frame, no write to s0, s11, gp or tp. -/
theorem frame : Frame.Disciplined Program.ssz_active_fields_word 0 = true := by decide +kernel

end Ssz.RISCV64.ssz_active_fields_word
