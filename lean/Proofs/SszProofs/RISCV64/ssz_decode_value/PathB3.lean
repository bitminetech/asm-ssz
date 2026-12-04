import SszProofs.RISCV64.ssz_decode_value.PathB2

/-! Group B, `ByteList`: the outcome at label 30 (`outBL`). -/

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

/-- The verdict at label 30. -/
def v30 (C : Call) : Except Nat DState :=
  decPart (D C.m C.a) C.m (childOf C) (nodeIndex C.m C.a) (nd C) (rA C) (bA C) (scope C.m C.a)
    (endAddr C.m C.a) (sB C)

theorem inner_30 {C : Call} (h : Is30 C) (hk : (nd C).kind ≠ kindContainer) : inner C = v30 C := by
  rcases h with ⟨hp, hs⟩ | ⟨hp, _⟩
  · rw [inner_30p hp hs, stA_eq]; rfl
  · rw [inner_30n hp hk, stA_eq]; rfl

theorem blF_writes (C : Call) : (blF C).writes = (sB C).writes ++
    [partRefWrite (rA C) (sB C).next (bA C) (scope C.m C.a)] ++
    [((sB C).next, bytesAt C.m (sB C).pos (scope C.m C.a))] := by
  unfold blF bl1 DState.store; rfl

theorem blF_next (C : Call) : (blF C).next = (sB C).next + roundUp8 (scope C.m C.a) := by
  unfold blF; rfl

theorem prSize (r c b n : Nat) : (partRefWrite r c b n).2.size = 16 := by
  simp only [partRefWrite, ByteArray.size_append, u64size]

theorem prFst (r c b n : Nat) : (partRefWrite r c b n).1 = r := rfl

section
variable {C : Call} (g : Good C)
include g

/-- The `PartRef` store of an accepted part: aligned, below 2^64, in the value region. -/
theorem Good.prFacts (hAl : AlignW) (hP : AlignP) (hB : BaseNext) (h30 : Is30 C) {st : DState} {n : Nat}
    (hin : inner C = .ok st) (hm : partRefWrite (rA C) (sB C).next (bA C) n ∈ st.writes)
    (hc : (sB C).next < 2 ^ 64) (hw : writes C.m C.a = true) :
    rA C % 8 = 0 ∧ bA C ≤ (sB C).next ∧ (sB C).next < 2 ^ 64 ∧
      rA C + 16 ≤ 2 ^ 64 ∧ ∀ i < 16, VR C (ofN (rA C + i)) := by
  have hst := g.okStores hin hw _ hm
  have hle : bA C ≤ (sB C).next := by rw [sB_next]; exact g.bAle hB h30 hw
  refine ⟨g.rAal hAl hP h30 hw, hle, hc, ?_, fun i hi =>
    (hst (rA C + i) (by rw [prFst]; omega) (by rw [prFst, prSize]; omega)).2⟩
  have := (hst (rA C + 15) (by rw [prFst]; omega) (by rw [prFst, prSize]; omega)).1
  omega

theorem outBL (hAl : AlignW) (hP : AlignP) (hB : BaseNext) (h30 : Is30 C) (hk : (nd C).kind = kindByteList) :
    Out30 C (kL C) := by
  have hk9 : (nd C).kind ≠ kindContainer := by rw [hk]; decide
  have hin : inner C = v30 C := inner_30 h30 hk9
  unfold Out30; rw [stA_eq]
  show Outcome C 0x12a8 (V30 C) (MA C) (v30 C) (kL C)
  have hb := bodyBudget_ge C
  have head : RunC C 0x12a8 (V30 C) (MA C) 0x12ea (U2 C) (MA C) 4 := (bHead g hk9).trans (blK g hk)
  by_cases hL : (nd C).length < scope C.m C.a
  · exact (Outcome.err (c := 17) (by unfold v30 decPart; rw [if_neg hk9, if_pos hk, if_pos hL]; rfl) (by decide)
      (head.trans (blLimit g hL))).le (by unfold kL; omega)
  have P1 := head.trans (blPre g hL)
  by_cases h2 : endAddr C.m C.a < (sB C).pos + scope C.m C.a
  · exact (Outcome.err (c := 5) (by unfold v30 decPart; rw [if_neg hk9, if_pos hk, if_neg hL, if_pos h2]; rfl)
      (by decide) (P1.trans (blTrunc g h30 h2))).le (by unfold kL; omega)
  have hv : v30 C = .ok (blF C) := by
    unfold v30 decPart; rw [if_neg hk9, if_pos hk, if_neg hL, if_neg h2]; rfl
  have hin' : inner C = .ok (blF C) := hin.trans hv
  have hnx : (sB C).next + roundUp8 (scope C.m C.a) < 2 ^ 64 := by rw [← blF_next]; exact g.okNext hin'
  obtain ⟨hPE, hlt, hE⟩ := g.encFacts
  have hPp := sB_pos C
  have hS32 : scope C.m C.a < 2 ^ 32 := g.scope32 h30
  have hle := le_rnd8 (scope C.m C.a)
  have hm1 : partRefWrite (rA C) (sB C).next (bA C) (scope C.m C.a) ∈ (blF C).writes := by
    rw [blF_writes]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hpr : writes C.m C.a = true → rA C % 8 = 0 ∧ bA C ≤ (sB C).next ∧ (sB C).next < 2 ^ 64 ∧
      rA C + 16 ≤ 2 ^ 64 ∧ ∀ i < 16, VR C (ofN (rA C + i)) := fun hw =>
    g.prFacts hAl hP hB h30 hin' hm1 (by omega) hw
  have hcp : writes C.m C.a = true → (sB C).next + scope C.m C.a ≤ 2 ^ 64 ∧
      (∀ j < scope C.m C.a, VR C (ofN ((sB C).next + j))) ∧
      ∀ j < scope C.m C.a, pos C.m C.a ≤ (sB C).pos + j ∧ (sB C).pos + j < endAddr C.m C.a := fun hw => by
    have hm : ((sB C).next, bytesAt C.m (sB C).pos (scope C.m C.a)) ∈ (blF C).writes := by
      rw [blF_writes]; exact List.mem_append_right _ (List.mem_singleton_self _)
    have hst := g.okStores hin' hw _ hm
    refine ⟨by omega, fun j hj => (hst ((sB C).next + j) (by show (sB C).next ≤ _; omega)
      (by show _ < (sB C).next + (bytesAt C.m (sB C).pos (scope C.m C.a)).size; rw [bytesAt_size]; omega)).2,
      fun j hj => ⟨by omega, by omega⟩⟩
  have hws : writes C.m C.a = true → ∀ x b, lastStore ((bl1 C).store ((sB C).next,
      bytesAt C.m (sB C).pos (scope C.m C.a))).writes x = some b → x < 2 ^ 64 ∧ ¬Within C.a.cursor 16 (ofN x) :=
    fun hw => g.storeCur hin' hw (fun w h => h)
  have run := ((P1.trans (blMid g h30 h2 hpr)).trans (blCopy g (by omega) hcp)).trans (blTail g hS32 hws)
  exact (Outcome.ok hv run).le (by unfold kL; omega)

end

end Ssz.RISCV64.ssz_decode_value
