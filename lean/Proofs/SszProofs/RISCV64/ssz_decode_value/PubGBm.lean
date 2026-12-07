import SszProofs.RISCV64.ssz_decode_value.PathB10
import SszProofs.RISCV64.ssz_decode_value.PubA4

/-! Group B for two calls: the unfolded run statement `RunCU`. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)

/-- `RunC` written out (the tool `extract_lists` does not unfold a definition). -/
macro "RunCU " C:term:max N:term:max R:term:max M:term:max N':term:max R':term:max M':term:max k:term:max :
    term =>
  `(∃ A n cs, n ≤ $k ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q $C x) ∧
    Run ($C).e.base ($C).e.cpu.mem $N $R $M $N' $R' $M' A n cs)

end Ssz.RISCV64.ssz_decode_value
