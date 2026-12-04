import SszProofs.ARM64.ssz_hash_tree_root.CallV
import SszProofs.ARM64.ssz_hash_tree_root.Mid
import SszProofs.ARM64.ssz_hash_tree_root.CallSetup3
import SszProofs.ARM64.ssz_level_leaf.ChildB

/-!
`ssz_hash_tree_root` at the BL to `ssz_level_root` (6652): the call memory `m2` meets
`HashTreeRootCall.Setup` (`setup_r`), holds the caller's `Level` at scratch + 160
(`hlev_r`), the work's size field (`hwork_r`), and the zero table at a multiple of 8
(`zero8_r`, from the load address).
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000


/-- The scratch holds at least the 328 bytes up to the subtree work of the root. -/
theorem big328 {m : Bytes} {a : Args} (he : entry m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) : 328 ≤ scratchSize m a.scratch := by
  have hneed := (Ssz.Proofs.Reference.CallSite.HashTreeRootCall.layout he big).2.2.2.2.2.2.1
  have own := Ssz.Proofs.Reference.SubtreeContract.own_le_need m a.type (descriptorAt m a.type).root he.1.1
    (dfacts he).2.2.1
  unfold Ssz.Reference.subtreeOwnBytes at own
  omega

/-- The facts of the run up to the second BL. -/
structure AtR (e : Env) (m : Bytes) (a : Args) (t f u : State) (evs : List Event) : Prop where
  so : SetOut e.base e.state t
  vo : VOut e m a t f evs
  mo : MidOut e.base e.state f u

section
variable {e : Env} {m : Bytes} {a : Args} {t f u : State} {evs : List Event}
variable (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
  (R : AtR e m a t f u evs)
include he A big R

theorem wA_eq : wA e.state + 0#64 = BitVec.ofNat 64 (a.scratch + 256) := by
  rw [BitVec.add_zero, wA, reg2 A, show ((0x100#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 256 from rfl, ofNat_add64]

theorem keep2 {p : BitVec 64} (hs : ¬stack e p) (hn : ¬Ssz.Layout.Within (a.scratch + 160) 104 p) :
    u.mem.read8 p = mB e p := by
  have hf := (scr_fit he).1
  have b := big328 he big
  rw [R.mo.mem, read8_write64_out, R.vo.kept p, R.so.mem, memB_eq]
  · intro h; exact hn (by unfold Ssz.Reference.scrLevelAt scrLevel levelSize Ssz.Layout.Within at *; omega)
  · exact hs
  · rw [wA_eq he A big R]
    intro h
    rw [within_nat_iff (by omega)] at h
    exact hn (by unfold Ssz.Layout.Within at *; omega)

theorem agree_r : AgreeOn (fun p => readable m a p ∨
    Ssz.Contract.L0.sharedReads (mB e) (HashTreeRootCall.ctxOf a) a.type p) (mB e) (fun p => u.mem.read8 p) := by
  have hf := (scr_fit he).1
  have b := big328 he big
  have hv := he.1.1
  have hdb := descriptorBytes_frame hv (agree_b he A big |>.mono fun p hp => Or.inl hp)
  obtain ⟨_, _, _, _, _, ⟨hA1, hA2⟩, _⟩ := id he
  intro p hp
  show u.mem.read8 p = mB e p
  have pre : ∀ p, readable m a p → ¬stack e p ∧ ¬Ssz.Layout.Within (a.scratch + 160) 104 p := by
    intro p hp
    refine ⟨notStack A (Or.inl hp), ?_⟩
    intro hw
    rcases hp with hp | hp | hp
    · have hd : Ssz.Layout.Within a.type (descriptorAt m a.type).size p := hp
      unfold Ssz.Layout.Within at hd hw; unfold Ssz.Layout.Apart at hA1; omega
    · exact hA2 p hp (by unfold Ssz.Layout.Within at hw ⊢; omega)
    · unfold Ssz.Layout.Within at hp hw; omega
  rcases hp with hp | hp | hp | hp | hp
  · exact keep2 he A big R (pre p hp).1 (pre p hp).2
  · rw [hdb] at hp; exact keep2 he A big R (pre p (Or.inl hp)).1 (pre p (Or.inl hp)).2
  · have hw : writable m a p := Or.inr (by
      unfold scratchBytes HashTreeRootCall.ctxOf scrCtx Ssz.Layout.Within at *; omega)
    exact keep2 he A big R (notStack A (Or.inr hw))
      (by unfold HashTreeRootCall.ctxOf scrCtx Ssz.Layout.Within at *; omega)
  · rw [show HashTreeRootCall.ctxOf a = a.scratch + 96 from rfl, ctxSha_b he A big] at hp
    have hw : writable m a p := Or.inr (by unfold scratchBytes Ssz.Layout.Within at *; omega)
    exact keep2 he A big R (notStack A (Or.inr hw)) (by unfold Ssz.Layout.Within at *; omega)
  · rw [show HashTreeRootCall.ctxOf a = a.scratch + 96 from rfl, ctxZero_b he A big] at hp
    have pl := A.placed.1
    have tb : textBytes = 10416 := rfl
    have him : image e p := Or.inl (by unfold Ssz.Layout.Within at *; rw [tb]; omega)
    have ap := zero_apart he A big hf (by omega) fun p hp => (Or.inr hp : writable m a p)
    exact keep2 he A big R (fun hs => (A.stackApart p hs).1 him)
      (by unfold Ssz.Layout.Apart at ap; unfold Ssz.Layout.Within at *; omega)

theorem setup_r (hfo : a.type + (DD m a).fieldsOffset < 2 ^ 64) :
    HashTreeRootCall.Setup m (fun p => u.mem.read8 p) a (slotN e.state) :=
  setup_frame (setup_b he A big hfo) he.1.1 (agree_r he A big R)

theorem zero8_r (hfo : a.type + (DD m a).fieldsOffset < 2 ^ 64) (b8 : e.base.toNat % 8 = 0) :
    ctxZero (fun p => u.mem.read8 p) (HashTreeRootCall.ctxOf a) % 8 = 0 := by
  rw [zero_frame (setup_b he A big hfo) (agree_r he A big R), show HashTreeRootCall.ctxOf a = a.scratch + 96 from rfl,
    ctxZero_b he A big]
  omega

theorem hlev_r : HoldsLevel (fun p => u.mem.read8 p) (Ssz.Reference.scrLevelAt a.scratch) (HashTreeRootCall.topLevel m a) := by
  have hf := (scr_fit he).1
  have b := big328 he big
  have h := R.vo.level
  rw [R.mo.mem]
  apply Ssz.ARM64.ssz_level_leaf.holdsLevel_same _ h
  apply Ssz.ARM64.ssz_level_leaf.same_w64 _ _ _ _ _ (by unfold Ssz.Reference.scrLevelAt scrLevel; omega)
    (by rw [wA_eq he A big R, toNat_ofNat_lt (by omega)]; omega)
  rw [wA_eq he A big R, toNat_ofNat_lt (by omega)]
  left; unfold Ssz.Reference.scrLevelAt scrLevel; omega

theorem hwork_r : HoldsU64 (fun p => u.mem.read8 p) (Ssz.Reference.scrWorkAt a.scratch)
    (Ssz.Reference.scrWorkSize (scratchSize m a.scratch)) := by
  have hf := (scr_fit he).1
  have b := big328 he big
  have lt : scratchSize m a.scratch < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  -- the size field at the second BL
  have sz : f.mem.read64 (rS e.state + 0#64) = BitVec.ofNat 64 (scratchSize m a.scratch) := by
    rw [BitVec.add_zero, reg2 A]
    have : f.mem.read64 (BitVec.ofNat 64 a.scratch) = e.state.mem.read64 (BitVec.ofNat 64 a.scratch) := by
      apply read64_congr
      intro i hi
      have hr : readable m a (BitVec.ofNat 64 a.scratch + BitVec.ofNat 64 i) := Or.inr (Or.inr (by
        rw [ofNat_add64]; unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega))
      have hn : ¬Ssz.Layout.Within (a.scratch + 160) 104 (BitVec.ofNat 64 a.scratch + BitVec.ofNat 64 i) := by
        rw [ofNat_add64]; unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega
      rw [R.vo.kept _ (by unfold Ssz.Layout.Within at hn; unfold Ssz.Reference.scrLevelAt scrLevel levelSize Ssz.Layout.Within; omega)
        (notStack A (Or.inl hr)), R.so.mem, memB_eq]
      have := mB_readable he A big hr
      simp only [mB] at this
      rw [this, A.memory]
    rw [this]; exact read64_u64At m _ A.memory _
  refine ⟨by unfold Ssz.Reference.scrWorkSize scrWork; omega, ?_⟩
  rw [u64At_read64 _ u.mem (fun _ => rfl), show Ssz.Reference.scrWorkAt a.scratch = a.scratch + 256 from rfl,
    ← wA_eq he A big R, R.mo.mem, read64_write64_same, sz,
    show ((0x100#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 256 from rfl, BitVec.toNat_sub, toNat_ofNat_lt lt,
    toNat_ofNat_lt (by omega)]
  unfold Ssz.Reference.scrWorkSize scrWork
  omega

end

end Ssz.ARM64.ssz_hash_tree_root
