import SszProofs.RISCV64.ssz_decode_value.PathB9
import SszProofs.RISCV64.ssz_decode_value.PathsP

/-! Group B closed: the hypotheses `AlignP` (entry conjunct `WriteAligned`) and `BaseNext`
(`DecodeRequests.part_base_le`, from entry conjuncts 13 and 24) are proved, which gives
**`groupB : GroupB`** and the P form **`groupBP : GroupBP`** that `PathsP` takes. -/

namespace Ssz.RISCV64.ssz_decode_value

open Ssz.Contract.DecodeValue
open Ssz.Reference

/-- `AlignP` from the entry conjunct `WriteAligned`. -/
theorem alignP : AlignP := fun m a he hw hpl hs => by
  have hi := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a he
  have h := ((writeAligned_iff m a).mp (Ssz.Proofs.Reference.DecodeEntry3.writeAligned_of_entry m a he) hw).2 hpl
    (by rw [Ssz.Proofs.Reference.DecodeEntry3.nodeOf_eq m a hi]; exact hs)
  exact h.1

/-- `BaseNext` from `part_base_le` (entry conjuncts 13 and 24). -/
theorem baseNext : BaseNext := fun m a he _ hpl hs =>
  (Ssz.Proofs.Reference.DecodeRequests.part_base_le m a he hpl hs).2.2

/-- **Group B** (`ByteList` and `BitList` at label 30). -/
theorem groupB : GroupB := groupB_of alignW alignP baseNext

/-- **Group B** in the P form of `PathsP`. -/
theorem groupBP : GroupBP := groupBP_ofC groupB

end Ssz.RISCV64.ssz_decode_value
