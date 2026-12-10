import SszProofs.RISCV64.ssz_build_proof.Ld
import SszProofs.Reference.CallSiteBuildProof3

/-! `ssz_build_proof`: a call of `ssz_subtree_root` in pass 1 (`callS`), at either call site
(the right turn at a mixin level, 0xc6a, and a turn down the tree, 0xcee). The callee runs at
the tight bound `Tight.subT 12 = 6480 = 6688 − 208`. The node of turn `k` gets the subtree root
of the range at `sp + 0x20`, the level state and the other nodes are kept. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt routineBase Routine)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeName)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (Setup ctxOf LevelState stArgs RangeOut subtreeRoot_call)
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds (subStepsP progStepsP leafStepsP StepConstsP subBody subBody_mono leafStepsP_mono)

local notation "ofN" => BitVec.ofNat 64

/-- The step bound of one callee call (`ssz_subtree_root`, `ssz_progressive_root` or
`ssz_active_fields_word`) at nesting at most 12. -/
def sub12 : Nat := subStepsP cst KK 12 + progStepsP cst KK 12 + afBound

theorem leafStepsP_le (c : StepConstsP) (K : Nat) : ∀ d l, l + d = 12 → leafStepsP c K l ≤ leafStepsP c K 12
  | 0, l, h => by rw [show l = 12 by omega]
  | d + 1, l, h => (leafStepsP_mono c K l).trans (leafStepsP_le c K d (l + 1) (by omega))

theorem sbSub_le {mc : Bytes} {ac : Ssz.Contract.SubtreeRoot.Args} (h : lvS mc ac ≤ 12) : sbSub mc ac ≤ sub12 := by
  unfold sbSub sub12 subStepsP
  have := leafStepsP_le cst KK (12 - lvS mc ac) (lvS mc ac) (by omega)
  have := subBody_mono cst KK this
  omega

theorem name_sub (base : Addr) :
    calleeName base (routineBase base Image.ssz_subtree_root) = "ssz_subtree_root" :=
  calleeName_of base _ (by decide) (by decide) (by decide) (by decide) (by decide)

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} {k : Nat}
  {acc : List ByteArray} {v : CPU}

/-- The node of turn `k` lies in the branch. -/
theorem node_fits (ent : entry m a) (hk : k < dD m a) (hb : 24 + 32 * dD m a ≤ branchSize m a.branch) :
    a.branch + 24 ≤ nodeAt m a k ∧ nodeAt m a k + 32 ≤ a.branch + branchSize m a.branch ∧ nodeAt m a k % 8 = 0 := by
  have b8 := ent.2.2.2.1.1
  unfold nodeAt
  refine ⟨by omega, ?_, ?_⟩
  · have : 32 * (dD m a - 1 - k) + 32 ≤ 32 * dD m a := by omega
    omega
  · omega

/-- The bytes `ssz_subtree_root` writes, at a call memory with `Setup`. -/
theorem sub_wr (ent : entry m a) (hbig : ¬scr m a < nScr m a) {mc : Bytes} (hSet : Setup m mc a)
    (st : LevelState m mc a lv w i s) {r o : Nat} (ho1 : a.branch + 24 ≤ o)
    (ho2 : o + 32 ≤ a.branch + branchSize m a.branch) {p : Address}
    (hp : Ssz.Contract.SubtreeRoot.writable mc (stArgs a lv w r o i s) p) :
    CallW m a p ∧ (Within o 32 p ∨ Within a.scratch (scratchSize m a.scratch) p) := by
  have hs := big_scr ent.1.1 hbig
  obtain ⟨f1, f2, f3⟩ := st_fits ent st
  have hwE := st.wEnd
  rcases hp with hp | hp | hp | hp
  · exact ⟨callW_br ent (by omega) ho1 ho2 hp, Or.inl hp⟩
  · have hp' : Within w (workSize mc w) p := hp
    refine ⟨callW_scr ent (by omega) (by omega) hp', Or.inr ?_⟩
    unfold Within at hp' ⊢; omega
  · have hp' : Within (lv + 64) 16 p := hp
    refine ⟨callW_scr ent (by omega) (by omega) hp', Or.inr ?_⟩
    unfold Within at hp' ⊢; omega
  · have hp' : Within (ctxSha mc (ctxOf a) + 24) 64 p := hp
    rw [hSet.sha] at hp'
    unfold scrSha at hp'
    rw [show a.scratch + 8 + 24 = a.scratch + 32 by omega] at hp'
    refine ⟨callW_sha ent (by omega) hp', Or.inr ?_⟩
    unfold Within at hp' ⊢; unfold scr at hs; unfold scratchSize; omega

end

end Ssz.RISCV64.ssz_build_proof
