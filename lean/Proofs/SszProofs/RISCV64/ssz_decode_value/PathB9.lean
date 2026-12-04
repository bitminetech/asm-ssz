import SszProofs.RISCV64.ssz_decode_value.PathB8
import SszProofs.RISCV64.ssz_decode_value.PathB3

/-! Group B: the `BitList` outcome at label 30 (`outBS`) and **`groupB_of`**. -/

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

/- Memory reads stay folded: a failing definitional check must not evaluate them. -/
attribute [local irreducible] Ssz.Layout.readLE Ssz.Layout.u64At nxA

theorem bsC_writes (C : Call) : (bsC C).writes = (sB C).writes ++
    [partRefWrite (rA C) (sB C).next (bA C) (bitsB C)] ++
    [((sB C).next, bytesAt C.m (sB C).pos (dataB C))] := by
  unfold bsC bs1 DState.store; rfl

theorem bsF_writes (C : Call) : (bsF C).writes = (bsT C).writes := by unfold bsF; rfl

theorem bsF_next (C : Call) : (bsF C).next = (sB C).next + roundUp8 (dataB C) := by unfold bsF; rfl

theorem bsC_sub (C : Call) : ∀ w ∈ (bsC C).writes, w ∈ (bsF C).writes := fun w hw => by
  rw [bsF_writes]
  by_cases hd : dB C = 0
  · have e : bsT C = bsC C := by unfold bsT; rw [if_pos hd]
    rw [e]; exact hw
  · rw [bsT_ne hd]; exact List.mem_append_left _ hw

/-- The verdict of `decBitList` at label 30. -/
def vBS (C : Call) : Except Nat DState :=
  decBitList C.m (nd C) (rA C) (bA C) (scope C.m C.a) (endAddr C.m C.a) (sB C)

theorem vBS_trunc {C : Call} (h2 : endAddr C.m C.a < (sB C).pos + scope C.m C.a) : vBS C = .error 5 := by
  unfold vBS decBitList; rw [if_pos h2]; rfl

theorem vBS_empty {C : Call} (h2 : ¬endAddr C.m C.a < (sB C).pos + scope C.m C.a) (h0 : scope C.m C.a = 0) :
    vBS C = .error 12 := by
  unfold vBS decBitList; rw [if_neg h2, if_pos h0]; rfl

theorem vBS_scan {C : Call} (h2 : ¬endAddr C.m C.a < (sB C).pos + scope C.m C.a) (h0 : ¬scope C.m C.a = 0)
    (hl : (lastB C).toNat = 0) : vBS C = .error (scanCode C) := by
  have hl' : (byteAt C.m ((sB C).pos + scope C.m C.a - 1)).toNat = 0 := hl
  unfold vBS decBitList scanCode; dsimp only
  rw [if_neg h2, if_neg h0, if_pos hl']
  by_cases ha : (List.range (scope C.m C.a)).all (fun k => (byteAt C.m ((sB C).pos + k)).toNat = 0) = true
  · rw [if_pos ha, if_pos ha]; rfl
  · rw [if_neg ha, if_neg ha]; rfl

theorem vBS_limit {C : Call} (h2 : ¬endAddr C.m C.a < (sB C).pos + scope C.m C.a) (h0 : ¬scope C.m C.a = 0)
    (hl : ¬(lastB C).toNat = 0) (hL : (nd C).length < bitsB C) : vBS C = .error 17 := by
  have hl' : ¬(byteAt C.m ((sB C).pos + scope C.m C.a - 1)).toNat = 0 := hl
  have hL' : (nd C).length < Nat.log2 (byteAt C.m ((sB C).pos + scope C.m C.a - 1)).toNat +
      8 * (scope C.m C.a - 1) := hL
  unfold vBS decBitList; dsimp only
  rw [if_neg h2, if_neg h0, if_neg hl', if_pos hL']; rfl

theorem vBS_ok {C : Call} (h2 : ¬endAddr C.m C.a < (sB C).pos + scope C.m C.a) (h0 : ¬scope C.m C.a = 0)
    (hl : ¬(lastB C).toNat = 0) (hL : ¬(nd C).length < bitsB C) : vBS C = .ok (bsF C) := by
  have hl' : ¬(byteAt C.m ((sB C).pos + scope C.m C.a - 1)).toNat = 0 := hl
  have hL' : ¬(nd C).length < Nat.log2 (byteAt C.m ((sB C).pos + scope C.m C.a - 1)).toNat +
      8 * (scope C.m C.a - 1) := hL
  unfold vBS decBitList; dsimp only
  rw [if_neg h2, if_neg h0, if_neg hl', if_neg hL']; rfl

section
variable {C : Call} (g : Good C)
include g

theorem outBS (hAl : AlignW) (hP : AlignP) (hB : BaseNext) (h30 : Is30 C) (hk : (nd C).kind = kindBitList) :
    Out30 C (kL C) := by
  have hk9 : (nd C).kind ≠ kindContainer := by rw [hk]; decide
  have hk4 : (nd C).kind ≠ kindByteList := by rw [hk]; decide
  have hin : inner C = v30 C := inner_30 h30 hk9
  have hv0 : v30 C = vBS C := by
    unfold v30 vBS decPart; rw [if_neg hk9, if_neg hk4, if_pos hk]
  unfold Out30; rw [stA_eq]
  show Outcome C 0x12a8 (V30 C) (MA C) (v30 C) (kL C)
  rw [hv0]
  have hb := bodyBudget_ge C
  have head : RunC C 0x12a8 (V30 C) (MA C) 0x6de/*UNMAPPED*/ (bX1 C) (MA C) 9 := (bHead g hk9).trans (blsHead g hk)
  obtain ⟨hPE, hlt, hE⟩ := g.encFacts
  have hPp := sB_pos C
  have hS32 : scope C.m C.a < 2 ^ 32 := g.scope32 h30
  have hPL := g.posLtB h30
  by_cases h2 : endAddr C.m C.a < (sB C).pos + scope C.m C.a
  · exact (Outcome.err (vBS_trunc h2) (by decide) (head.trans (blsTrunc g h30 h2))).le (by unfold kL; omega)
  have hPS : (sB C).pos + scope C.m C.a ≤ endAddr C.m C.a := by omega
  have P0 := head.trans (blsNT g h30 h2)
  by_cases h0 : scope C.m C.a = 0
  · exact (Outcome.err (vBS_empty h2 h0) (by decide) (P0.trans (blsEmpty g h0))).le (by unfold kL; omega)
  have P1 := P0.trans (blsLast g h30 hPS h0)
  by_cases hl : (lastB C).toNat = 0
  · have hc : scanCode C < 2 ^ 64 := by unfold scanCode; split <;> decide
    exact (Outcome.err (vBS_scan h2 h0 hl) hc ((P1.trans (blsZ g hl)).trans (scanLoop g h30 hPS (scope C.m C.a) 0
      (by omega) (by omega) (fun i hi => absurd hi (by omega))))).le (by unfold kL; omega)
  have hd8 := dLt C
  have P2 := ((P1.trans (blsNZ g hl)).trans (logLoop g hl (dB C) 0 (by omega) (by omega))).trans
    (blsBits g h0 hS32)
  by_cases hL : (nd C).length < bitsB C
  · exact (Outcome.err (vBS_limit h2 h0 hl hL) (by decide) (P2.trans (blsLimit g hS32 hL))).le
      (by unfold kL; omega)
  have hv := vBS_ok h2 h0 hl hL
  have hin' : inner C = .ok (bsF C) := (hin.trans hv0).trans hv
  have hnx : (sB C).next + roundUp8 (dataB C) < 2 ^ 64 := by rw [← bsF_next]; exact g.okNext hin'
  have hdS : dataB C ≤ scope C.m C.a := by unfold dataB bitsB; omega
  have hle := le_rnd8 (dataB C)
  have hm0 : partRefWrite (rA C) (sB C).next (bA C) (bitsB C) ∈ (bsC C).writes := by
    rw [bsC_writes]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hm1 := bsC_sub C _ hm0
  have hpr : writes C.m C.a = true → rA C % 8 = 0 ∧ bA C ≤ (sB C).next ∧ (sB C).next < 2 ^ 64 ∧
      rA C + 16 ≤ 2 ^ 64 ∧ ∀ i < 16, VR C (ofN (rA C + i)) := fun hw =>
    g.prFacts hAl hP hB h30 hin' hm1 (by omega) hw
  have hcm0 : ((sB C).next, bytesAt C.m (sB C).pos (dataB C)) ∈ (bsC C).writes := by
    rw [bsC_writes]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hcm := bsC_sub C _ hcm0
  have hcp : writes C.m C.a = true → (sB C).next + dataB C ≤ 2 ^ 64 ∧
      (∀ j < dataB C, VR C (ofN ((sB C).next + j))) ∧
      ∀ j < dataB C, pos C.m C.a ≤ (sB C).pos + j ∧ (sB C).pos + j < endAddr C.m C.a := fun hw => by
    have hst := g.okStores hin' hw _ hcm
    refine ⟨by omega, fun j hj => (hst ((sB C).next + j) (by show (sB C).next ≤ _; omega)
      (by show _ < (sB C).next + (bytesAt C.m (sB C).pos (dataB C)).size; rw [bytesAt_size]; omega)).2,
      fun j hj => ⟨by omega, by omega⟩⟩
  have hws : writes C.m C.a = true → ∀ x b, lastStore (bsT C).writes x = some b →
      x < 2 ^ 64 ∧ ¬Within C.a.cursor 16 (ofN x) := fun hw =>
    g.storeCur hin' hw (fun w h => by rw [bsF_writes]; exact h)
  have P3 := (P2.trans (blsMid g hS32 hL hpr)).trans (blsCopy g (by omega) hcp)
  by_cases hd : dB C = 0
  · have run := (P3.trans (blsD0 g hd)).trans (blsTail g (by omega) hws)
    exact (Outcome.ok hv run).le (by unfold kL; omega)
  · have hda : 1 ≤ dataB C := by unfold dataB bitsB; omega
    have hcl : writes C.m C.a = true → (sB C).next + dataB C < 2 ^ 64 ∧
        VR C (ofN ((sB C).next + dataB C - 1)) := fun hw => by
      refine ⟨by omega, ?_⟩
      exact (g.okStores hin' hw _ hcm ((sB C).next + dataB C - 1) (by show (sB C).next ≤ _; omega)
        (by show _ < (sB C).next + (bytesAt C.m (sB C).pos (dataB C)).size; rw [bytesAt_size]; omega)).2
    have run := (P3.trans (blsClr g hd hcl)).trans (blsTail g (by omega) hws)
    exact (Outcome.ok hv run).le (by unfold kL; omega)

end

/-- **Group B**, from the alignment and base hypotheses. -/
theorem groupB_of (hAl : AlignW) (hP : AlignP) (hB : BaseNext) : GroupB := by
  intro C g h30 _ hk
  rcases hk with hk | hk
  · exact outBL g hAl hP hB h30 hk
  · exact outBS g hAl hP hB h30 hk

end Ssz.RISCV64.ssz_decode_value
