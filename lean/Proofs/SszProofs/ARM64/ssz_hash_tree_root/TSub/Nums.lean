import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Head
import SszProofs.Reference.CallSiteSubtree2
import SszProofs.Reference.MerkleWalkBounds
import SszProofs.Reference.ValueLevelWalk

/-!
The numbers of one `ssz_subtree_root` call: `lo`, `depth`, `count`, the leaf count `m`,
the work size, the node `h` and the leaf work, with their bounds, and the values the
head loads.
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

abbrev lo (m : Bytes) (a : SubtreeRoot.Args) : Nat := SubtreeRoot.lo m a
abbrev dp (m : Bytes) (a : SubtreeRoot.Args) : Nat := SubtreeRoot.depth m a
abbrev cnt (m : Bytes) (a : SubtreeRoot.Args) : Nat := (SubtreeRoot.L m a).count
abbrev mm (m : Bytes) (a : SubtreeRoot.Args) : Nat := subtreeLeaves (cnt m a) (lo m a) (dp m a)
abbrev sz (m : Bytes) (a : SubtreeRoot.Args) : Nat := workSize m a.work
abbrev hN (m : Bytes) (a : SubtreeRoot.Args) : Nat := subtreeNodeAt a.work (dp m a)
abbrev lw (m : Bytes) (a : SubtreeRoot.Args) : Nat := subtreeLeafWorkAt a.work (dp m a)
abbrev lws (m : Bytes) (a : SubtreeRoot.Args) : Nat := subtreeLeafWorkSize (sz m a) a.work (dp m a)

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem dp_le (he : SubtreeRoot.entry m a) : dp m a ≤ 64 := by
  have h7 := he.2.2.2.2.2.2.1
  have hd := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.level_depth m a he
  rw [hd, ← Ssz.Proofs.Reference.ValueLevelWalk.levelDepth_eq] at h7
  exact Nat.le_trans h7 (Ssz.Proofs.Reference.MerkleWalkBounds.levelDepth_le _ _)

/-- The work area numbers. -/
theorem nums (he : SubtreeRoot.entry m a) :
    a.work % 8 = 0 ∧ a.work + sz m a < 2 ^ 64 ∧ hN m a = a.work + 8 + 32 * (dp m a + 1) ∧
    lw m a = hN m a + 32 ∧ lw m a + lws m a = a.work + sz m a ∧ lw m a % 8 = 0 ∧
    leafWorkNeed (SubtreeRoot.D m a) a.node ≤ lws m a := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.subtree_work m a he
  have hW := (Ssz.Proofs.Reference.CallSite.Bounds.sub_shaWork he).2
  have h8 := he.2.2.2.2.2.2.2.2.1.1
  refine ⟨h8, hW, rfl, w4.symm, w6, w3, w7⟩

theorem lo_lt (m : Bytes) (a : SubtreeRoot.Args) : lo m a < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
theorem cnt_lt (m : Bytes) (a : SubtreeRoot.Args) : cnt m a < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
theorem dpv_lt (m : Bytes) (a : SubtreeRoot.Args) : dp m a < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
theorem sz_lt (m : Bytes) (a : SubtreeRoot.Args) : sz m a < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

theorem mm_le (m : Bytes) (a : SubtreeRoot.Args) : mm m a ≤ cnt m a - lo m a :=
  Ssz.Proofs.Reference.MerkleWalkBounds.subtreeLeaves_le _ _ _

theorem lo_val (he : SubtreeRoot.entry m a) (A : Adm e m a) :
    (s0 e.state).mem.read64 (rR e.state + 0#64) = BitVec.ofNat 64 (lo m a) := by
  rw [show rR e.state + 0#64 = rR e.state + BitVec.ofNat 64 0 from rfl, rR_add A 0]
  have hF := range_fit he
  exact rd0 he A (by omega) (fun p hp => Or.inl (Or.inr (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hp ⊢; omega)))))

theorem dp_val (he : SubtreeRoot.entry m a) (A : Adm e m a) :
    (s0 e.state).mem.read64 (rR e.state + 8#64) = BitVec.ofNat 64 (dp m a) := by
  rw [show rR e.state + 8#64 = rR e.state + BitVec.ofNat 64 8 from rfl, rR_add A 8]
  have hF := range_fit he
  exact rd0 he A (by omega) (fun p hp => Or.inl (Or.inr (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hp ⊢; omega)))))

theorem cnt_val (he : SubtreeRoot.entry m a) (A : Adm e m a) :
    (s0 e.state).mem.read64 (rL e.state + 8#64) = BitVec.ofNat 64 (cnt m a) := by
  rw [show rL e.state + 8#64 = rL e.state + BitVec.ofNat 64 8 from rfl, rL_add A 8]
  have hF := level_fit he
  exact rd0 he A (by omega) (fun p hp => Or.inl (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))))

theorem mode_val (he : SubtreeRoot.entry m a) (A : Adm e m a) :
    (s0 e.state).mem.read64 (rL e.state + 0#64) = BitVec.ofNat 64 (SubtreeRoot.L m a).mode := by
  rw [show rL e.state + 0#64 = rL e.state + BitVec.ofNat 64 0 from rfl, rL_add A 0]
  have hF := level_fit he
  exact rd0 he A (by omega) (fun p hp => Or.inl (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))))

theorem range_rd (he : SubtreeRoot.entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 16) :
    RdOk (s0 e.state) (W0 e.state) (rR e.state + BitVec.ofNat 64 k) := by
  rw [rR_add A k]
  have hF := range_fit he
  exact rdok_w0 he A (by omega) (fun p hp => Or.inr (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; omega))))

theorem level_rd0 (he : SubtreeRoot.entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 64) :
    RdOk (s0 e.state) (W0 e.state) (rL e.state + BitVec.ofNat 64 k) := by
  rw [rL_add A k]
  have hF := level_fit he
  exact rdok_w0 he A (by omega) (fun p hp => Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega)))

end

end Ssz.ARM64.ssz_subtree_root.T
