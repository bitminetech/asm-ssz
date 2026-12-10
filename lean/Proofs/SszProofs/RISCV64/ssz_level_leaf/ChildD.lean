import SszProofs.RISCV64.ssz_level_leaf.ChildC

/-! `ssz_level_leaf`, not packed: the call of `ssz_level_root` at 0x3ea on the child level,
through the induction hypothesis, to the state at 0x3ee. -/

namespace Ssz.RISCV64.ssz_level_leaf

set_option maxHeartbeats 1600000

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (leafChildLevelAt leafChildWorkAt leafChildWorkSize)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_leaf.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite (L0Agree)
open Ssz.Proofs.Reference.CallSite.LeafCall (clArgs lrArgs childOf childLevel_call levelRoot_call RootSetup work_facts)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

/-- The arguments of the second call. -/
abbrev rootArgs (m : Bytes) (a : Args) : Ssz.Contract.LevelRoot.Args := lrArgs a (childOf m a).1 (childOf m a).2

theorem rd_one (M : Memory) (A V : Addr) : (writes M ([] ++ [(A, V)])).read64 A = V :=
  Ssz.RISCV64.Mem.writes_read64_at M [] [] A V (fun w hw => absurd hw List.not_mem_nil)

/-- The second call memory: bytes outside the child work's size field are as after the first call. -/
theorem keepS {s2 : CPU} (ent : entry m a) (hm : (L m a).mode ≠ Ssz.Layout.modePacked) (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = false)
    (hs : s2.mem = writes out.mem ([] ++ [(cwA a, cwV (workSize m a.work))])) {p : Address}
    (hp : ¬Within (a.work + 104) 8 p) : s2.mem.read8 p = out.mem.read8 p := by
  obtain ⟨w8, hsz, wF⟩ := work_ge ent hm hg
  rw [hs]
  apply writes_read8_keep
  intro w hw i hi he
  simp only [List.nil_append, List.mem_singleton] at hw
  subst hw
  apply hp
  rw [he, cwA_eq a (by omega)]
  unfold Within
  rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega

/-- The call memory of the second call is a `RootSetup`. -/
theorem rootSetup (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 96 ≤ b) (hm : (L m a).mode ≠ Ssz.Layout.modePacked) (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = false)
    (h : AfterC b e m a s out) {s2 : CPU} (hs : s2.mem = writes out.mem ([] ++ [(cwA a, cwV (workSize m a.work))])) :
    RootSetup m (mcOf s2) a := by
  obtain ⟨w8, hsz, wF⟩ := work_ge ent hm hg
  obtain ⟨hx, _, _, _, _, _, _, hWk, _, _, _, _, lS, _, lV, _⟩ := id ent
  obtain ⟨_, _, wL, _, wS, wV⟩ := hWk hm
  -- a byte apart from the work area and from `level` is as at entry
  have keepAW : ∀ p, ¬Within a.work (workSize m a.work) p → ¬Within a.level 96 p → ¬Machine.stack b e p →
      mcOf s2 p = m p := by
    intro p h1 h2 h3
    show s2.mem.read8 p = m p
    rw [keepS ent hm hg hs (fun hw => h1 (by unfold Within at hw ⊢; omega))]
    refine keepC adm hb h h3 ?_
    rintro (hw | hw)
    · exact h1 (by unfold Within at hw ⊢; omega)
    · exact h2 (by unfold Ssz.Contract.L0.walkBytes Within at hw; unfold Within; omega)
  have hag : AgreeOn (readable m a) m (mcOf s) := fun p hp => keepR adm (by omega) h.st.mem hp
  obtain ⟨_, hres, _, _⟩ := childLevel_call ent hm hag
  have R1 := (hres _ _ h.post.res).2 hg
  refine ⟨L0Agree.of_shared hx (fun p hp => keepAW p (shared_notIn wS hp) (shared_notIn lS hp)
      (fun hst => (adm.stackApart p hst).2.1 (Or.inl hp))),
    fun p hp => keepAW p (fun hw => wV p hp hw) (fun hw => lV p hp hw)
      (fun hst => (adm.stackApart p hst).2.1 (Or.inr (Or.inr (Or.inr hp)))), ?_, ?_⟩
  · refine holdsLevel_same R1.2.1 (fun i hi => ?_)
    show s2.mem.read8 _ = out.mem.read8 _
    exact keepS ent hm hg hs (by
      unfold Within addr leafChildLevelAt
      rw [toNat_of (by omega)]; omega)
  · have hd : workSize m a.work - 104 < 2 ^ 64 := by omega
    refine ⟨hd, ?_⟩
    rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ s2.mem (fun _ => rfl), hs]
    have e1 : ofN (leafChildWorkAt a.work) = cwA a := (cwA_eq a (by omega)).symm
    have hwl : workSize m a.work < 2 ^ 64 := u64_lt m _
    rw [e1, rd_one, cwV_eq (by omega) hwl, toNat_of hd]
    rfl

end

end Ssz.RISCV64.ssz_level_leaf
