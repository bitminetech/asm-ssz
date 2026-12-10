import SszProofs.RISCV64.ssz_decode_value.PathB10
import SszProofs.RISCV64.ssz_decode_value.PubA4
import SszProofs.RISCV64.ssz_decode_value.PubGBm

/-! Group B for two calls (public trace): the straight pieces of the `ByteList` path with explicit access lists. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

attribute [local irreducible] Ssz.Layout.readLE Ssz.Layout.u64At nxA

section
variable {C : Call}

theorem bHead_u (g : Good C) (hk : (nd C).kind ≠ kindContainer) :
    RunCU C 0x1668 (V30 C) (MA C) 0x16a6 (U2 C) (MA C) 3 :=
    bHead g hk

theorem blK_u (g : Good C) (hk : (nd C).kind = kindByteList) :
    RunCU C 0x16a6 (U2 C) (MA C) 0x16aa (U2 C) (MA C) 1 :=
    blK g hk

theorem blLimit_u (g : Good C) (hL : (nd C).length < scope C.m C.a) :
    RunCU C 0x16aa (U2 C) (MA C) 0x1cbe (viewErr C 17) (Frm C) 4 :=
    blLimit g hL

theorem blPre_u (g : Good C) (hL : ¬(nd C).length < scope C.m C.a) :
    RunCU C 0x16aa (U2 C) (MA C) 0x16be (B6 C) (MA C) 5 :=
    blPre g hL

theorem blTrunc_u (g : Good C) (h2 : endAddr C.m C.a < (sB C).pos + scope C.m C.a) :
    RunCU C 0x16be (B6 C) (MA C) 0x1cbe (viewErr C 5) (Frm C) 3 :=
    blTrunc g h2

theorem blMidA_u (g : Good C) (h2 : ¬endAddr C.m C.a < (sB C).pos + scope C.m C.a) :
    RunCU C 0x16be (B6 C) (MA C) 0x16d2 (B7 C) (fun mem => Frm C mem ∧ Cur C (blP C) mem) 5 :=
    blMidA g h2

theorem blMidM_u (g : Good C) (hw : writes C.m C.a = false) :
    RunCU C 0x16d2 (B7 C) (fun mem => Frm C mem ∧ Cur C (blP C) mem) 0x16e2 (VB C) (fun mem => Frm C mem ∧ Cur C (bl1 C) mem) 1 :=
    blMidM g hw

theorem blMidW_u (g : Good C) (hw : writes C.m C.a = true) (hal : rA C % 8 = 0) (hbc : bA C ≤ (sB C).next) (hc : (sB C).next < 2 ^ 64) (hr : rA C + 16 ≤ 2 ^ 64) (hX : ∀ i < 16, VR C (ofN (rA C + i))) :
    RunCU C 0x16d2 (B7 C) (fun mem => Frm C mem ∧ Cur C (blP C) mem) 0x16e2 (VB C) (fun mem => Frm C mem ∧ Cur C (bl1 C) mem) 4 :=
    blMidW g hw hal hbc hc hr hX

theorem blTail_u (g : Good C) (hS : scope C.m C.a < 2 ^ 57) (hws : writes C.m C.a = true → ∀ x b, lastStore ((bl1 C).store ((sB C).next, bytesAt C.m (sB C).pos (scope C.m C.a))).writes x = some b → x < 2 ^ 64 ∧ ¬Within C.a.cursor 16 (ofN x)) :
    RunCU C 0x1704 (VB C) (cpM C (bl1 C) (sB C).next (sB C).pos (scope C.m C.a)) 0x1c62 (viewOk C) (fun mem => Frm C mem ∧ Cur C (blF C) mem) 6 :=
    blTail g hS hws
end

extract_lists bHead_u as bHead_acc
extract_lists blK_u as blK_acc
extract_lists blLimit_u as blLimit_acc
extract_lists blPre_u as blPre_acc
extract_lists blTrunc_u as blTrunc_acc
extract_lists blMidA_u as blMidA_acc
extract_lists blMidM_u as blMidM_acc
extract_lists blMidW_u as blMidW_acc
extract_lists blTail_u as blTail_acc

end Ssz.RISCV64.ssz_decode_value
