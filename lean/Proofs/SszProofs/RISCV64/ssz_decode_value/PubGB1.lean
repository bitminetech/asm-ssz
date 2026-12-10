import SszProofs.RISCV64.ssz_decode_value.PathB10
import SszProofs.RISCV64.ssz_decode_value.PubA4
import SszProofs.RISCV64.ssz_decode_value.PubGBm

/-! Group B for two calls (public trace): the straight pieces of the `BitList` path with explicit access lists. -/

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

theorem blsHead_u (g : Good C) (hk : (nd C).kind = kindBitList) :
    RunCU C 0x16a6 (U2 C) (MA C) 0x1726 (bX0 C) (MA C) 6 :=
    blsHead g hk

theorem blsTrunc_u (g : Good C) (h2 : endAddr C.m C.a < (sB C).pos + scope C.m C.a) :
    RunCU C 0x1726 (bX0 C) (MA C) 0x1cbe (viewErr C 5) (Frm C) 3 :=
    blsTrunc g h2

theorem blsNT_u (g : Good C) (h2 : ¬endAddr C.m C.a < (sB C).pos + scope C.m C.a) :
    RunCU C 0x1726 (bX0 C) (MA C) 0x172e (bX1 C) (MA C) 2 :=
    blsNT g h2

theorem blsEmpty_u (g : Good C) (h0 : scope C.m C.a = 0) :
    RunCU C 0x172e (bX1 C) (MA C) 0x1cbe (viewErr C 12) (Frm C) 3 :=
    blsEmpty g h0

theorem blsLast_u (g : Good C) (h30 : Is30 C) (hPS : (sB C).pos + scope C.m C.a ≤ endAddr C.m C.a) (h0 : scope C.m C.a ≠ 0) :
    RunCU C 0x172e (bX1 C) (MA C) 0x1736 (bX2 C) (MA C) 2 :=
    blsLast g h30 hPS h0

theorem blsZ_u (g : Good C) (hl : (lastB C).toNat = 0) :
    RunCU C 0x1736 (bX2 C) (MA C) 0x173c (bY C 0) (MA C) 2 :=
    blsZ g hl

theorem blsNZ_u (g : Good C) (hl : (lastB C).toNat ≠ 0) :
    RunCU C 0x1736 (bX2 C) (MA C) 0x174e (bZ C 0) (MA C) 2 :=
    blsNZ g hl

theorem blsBits_u (g : Good C) (h0 : scope C.m C.a ≠ 0) (hS : scope C.m C.a < 2 ^ 57) :
    RunCU C 0x175a (bZE C) (MA C) 0x1768 (bW8 C) (MA C) 4 :=
    blsBits g h0 hS

theorem blsLimit_u (g : Good C) (hS : scope C.m C.a < 2 ^ 57) (hL : (nd C).length < bitsB C) :
    RunCU C 0x1768 (bW8 C) (MA C) 0x1cbe (viewErr C 17) (Frm C) 3 :=
    blsLimit g hS hL

theorem blsMidA_u (g : Good C) (hS : scope C.m C.a < 2 ^ 57) (hL : ¬(nd C).length < bitsB C) :
    RunCU C 0x1768 (bW8 C) (MA C) 0x1780 (bV1 C) (fun mem => Frm C mem ∧ Cur C (bsP C) mem) 6 :=
    blsMidA g hS hL

theorem blsMidM_u (g : Good C) (hw : writes C.m C.a = false) :
    RunCU C 0x1780 (bV1 C) (fun mem => Frm C mem ∧ Cur C (bsP C) mem) 0x1790 (VB2 C) (fun mem => Frm C mem ∧ Cur C (bs1 C) mem) 1 :=
    blsMidM g hw

theorem blsMidW_u (g : Good C) (hS : scope C.m C.a < 2 ^ 57) (hw : writes C.m C.a = true) (hal : rA C % 8 = 0) (hbc : bA C ≤ (sB C).next) (hc : (sB C).next < 2 ^ 64) (hr : rA C + 16 ≤ 2 ^ 64) (hX : ∀ i < 16, VR C (ofN (rA C + i))) :
    RunCU C 0x1780 (bV1 C) (fun mem => Frm C mem ∧ Cur C (bsP C) mem) 0x1790 (VB2 C) (fun mem => Frm C mem ∧ Cur C (bs1 C) mem) 4 :=
    blsMidW g hS hw hal hbc hc hr hX

theorem blsD0_u (g : Good C) (hd : dB C = 0) :
    RunCU C 0x17b2 (VB2 C) (cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) 0x17d8 (VB2 C) (fun mem => Frm C mem ∧ Cur C (bsT C) mem) 1 :=
    blsD0 g hd

theorem blsClrA_u (g : Good C) (hd : dB C ≠ 0) :
    RunCU C 0x17b2 (VB2 C) (cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) 0x17ba (Function.update (VB2 C) 16 (some (ofN (ctxWrite C.m C.a.ctx)))) (cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) 2 :=
    blsClrA g hd

theorem blsClrM_u (g : Good C) (hd : dB C ≠ 0) (hw : writes C.m C.a = false) :
    RunCU C 0x17ba (Function.update (VB2 C) 16 (some (ofN (ctxWrite C.m C.a.ctx)))) (cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) 0x17d8 (VB2 C) (fun mem => Frm C mem ∧ Cur C (bsT C) mem) 1 :=
    blsClrM g hd hw

theorem blsClrW_u (g : Good C) (hd : dB C ≠ 0) (hw : writes C.m C.a = true) (hc : (sB C).next + dataB C < 2 ^ 64) (hX : VR C (ofN ((sB C).next + dataB C - 1))) :
    RunCU C 0x17ba (Function.update (VB2 C) 16 (some (ofN (ctxWrite C.m C.a.ctx)))) (cpM C (bs1 C) (sB C).next (sB C).pos (dataB C)) 0x17d8 (VB2 C) (fun mem => Frm C mem ∧ Cur C (bsT C) mem) 8 :=
    blsClrW g hd hw hc hX

theorem blsTail_u (g : Good C) (hS : dataB C < 2 ^ 57) (hws : writes C.m C.a = true → ∀ x b, lastStore (bsT C).writes x = some b → x < 2 ^ 64 ∧ ¬Within C.a.cursor 16 (ofN x)) :
    RunCU C 0x17d8 (VB2 C) (fun mem => Frm C mem ∧ Cur C (bsT C) mem) 0x1c62 (viewOk C) (fun mem => Frm C mem ∧ Cur C (bsF C) mem) 6 :=
    blsTail g hS hws
end

extract_lists blsHead_u as blsHead_acc
extract_lists blsTrunc_u as blsTrunc_acc
extract_lists blsNT_u as blsNT_acc
extract_lists blsEmpty_u as blsEmpty_acc
extract_lists blsLast_u as blsLast_acc
extract_lists blsZ_u as blsZ_acc
extract_lists blsNZ_u as blsNZ_acc
extract_lists blsBits_u as blsBits_acc
extract_lists blsLimit_u as blsLimit_acc
extract_lists blsMidA_u as blsMidA_acc
extract_lists blsMidM_u as blsMidM_acc
extract_lists blsMidW_u as blsMidW_acc
extract_lists blsD0_u as blsD0_acc
extract_lists blsClrA_u as blsClrA_acc
extract_lists blsClrM_u as blsClrM_acc
extract_lists blsClrW_u as blsClrW_acc
extract_lists blsTail_u as blsTail_acc

end Ssz.RISCV64.ssz_decode_value
