import SszModels.RISCV64.Decode
import SszProofs.RISCV64.Layout
import SszProofs.RISCV64.Frame
import SszReference.Contract.ssz_hash_tree_root

/-! Static facts of the linked RISC-V `ssz_hash_tree_root` that do not need the run-level proof.

Each fact is checked by the kernel on the Sail-certified listing. They are parts of
section 8 guarantees, not the complete `equal` theorem: see docs/models/riscv64.md. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Ssz.RISCV64

/-- Built code: the listed instructions are the instruction starts of the linked
bytes and the pinned Sail decoder decodes every one of them to its listed instruction. -/
theorem decodes : Decode.Decodes Image.ssz_hash_tree_root Program.ssz_hash_tree_root := Decode.ssz_hash_tree_root_full

/-- Calls and control flow: every branch, jump and fall-through stays inside the
function, every call targets its recorded callee, and the only return is `c.jr ra`. -/
theorem closed : Layout.Closed Image.ssz_hash_tree_root Program.ssz_hash_tree_root := Layout.hash_tree_root

/-- Stack and registers (static): a frame of 128 bytes, saved and restored registers,
in-frame stack accesses, and no write to s0, s11, gp or tp. -/
theorem frame : Frame.Disciplined Program.ssz_hash_tree_root 128 = true := Frame.hash_tree_root

/-- Calls: every call site of the function names a callee that the contract declares. -/
theorem callees_declared :
    ∀ c ∈ (Layout.callsOf Image.ssz_hash_tree_root).map Prod.snd, c ∈ Ssz.Contract.HashTreeRoot.spec.callees := by
  decide +kernel

end Ssz.RISCV64.ssz_hash_tree_root
