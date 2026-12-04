import SszProofs.RISCV64.ssz_child_level.Shape

/-! The memory frame that `ssz_child_level` needs at its call of `ssz_value_level`: the statement
is `Shape.CalleeFrameC` (child slot `csOf`, no gap), and it holds (`Shape.calleeFrameC`). -/

namespace Ssz.RISCV64.ssz_child_level

theorem calleeFrame_holds : CalleeFrameC := calleeFrameC

end Ssz.RISCV64.ssz_child_level
