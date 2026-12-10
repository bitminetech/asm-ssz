import SszProofs.RISCV64.ssz_decode_value.PubA2
import SszProofs.RISCV64.ssz_subtree_root.PubExtract
import SszProofs.RISCV64.ssz_decode_value.Fin2
import SszProofs.RISCV64.ssz_decode_value.Step

/-! The head and the two tails with exact access lists (P0). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)

set_option maxRecDepth 100000

section
variable {C : Call}

theorem headC_u (g : Good C) : ∃ A n cs, n ≤ 26 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
    Run C.e.base C.e.cpu.mem 0x1540 (viewIn C) (fun mem => mem = C.e.cpu.mem) 0x1582 (view0 C)
      (fun mem => Frm C mem ∧ Cur C (st0 C) mem) A n cs := headC g

theorem tail280_u (g : Good C) (c : Nat) : ∃ A n cs, n ≤ 4 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
    Run C.e.base C.e.cpu.mem 0x1cbe (viewErr C c) (Frm C) 0x1cca (viewEnd C c) (Rst C) A n cs := tail280 g c

end

extract_lists headC_u as headC_acc
extract_lists tail280_u as tail280_acc


end Ssz.RISCV64.ssz_decode_value
