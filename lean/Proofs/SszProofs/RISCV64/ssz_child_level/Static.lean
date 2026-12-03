import SszModels.RISCV64.Decode
import SszProofs.RISCV64.Layout
import SszProofs.RISCV64.Frame
import SszReference.Contract.ssz_child_level

/-! Static facts of the linked RISC-V `ssz_child_level` that do not need the run-level proof.

Each fact is checked by the kernel on the Sail-certified listing. They are parts of
section 8 guarantees, not the complete `equal` theorem: see docs/models/riscv64.md. -/

namespace Ssz.RISCV64.ssz_child_level

open Ssz.RISCV64

/-- Built code: the listed instructions are the instruction starts of the linked
bytes and the pinned Sail decoder decodes every one of them to its listed instruction. -/
theorem decodes : Decode.Decodes Image.ssz_child_level Program.ssz_child_level := Decode.ssz_child_level_full

/-- Calls and control flow: every branch, jump and fall-through stays inside the
function, every call targets its recorded callee, and the only return is `c.jr ra`. -/
theorem closed : Layout.Closed Image.ssz_child_level Program.ssz_child_level := Layout.child_level

/-- Stack and registers (static): a frame of 128 bytes, saved and restored registers,
in-frame stack accesses, and no write to s0, s11, gp or tp. -/
theorem frame : Frame.Disciplined Program.ssz_child_level 128 = true := Frame.child_level

/-- Calls: every call site of the function names a callee that the contract declares. -/
theorem callees_declared :
    ∀ c ∈ (Layout.callsOf Image.ssz_child_level).map Prod.snd, c ∈ Ssz.Contract.ChildLevel.spec.callees := by
  decide +kernel

/-- Stack (static budget): the own frame plus the deepest callee frame
(no callee or a callee with no frame)
fits the contract's RISC-V stack bound. -/
theorem stack_budget (m : Crypto.Baseline.Memory) (a : Ssz.Contract.ChildLevel.Args) :
    128 + 0 ≤ Ssz.Contract.ChildLevel.spec.stackBound .riscv64 m a := by
  simp [Ssz.Contract.ChildLevel.spec]

end Ssz.RISCV64.ssz_child_level
