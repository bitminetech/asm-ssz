import SszProofs.ARM64.ssz_progressive_root.Head
import SszProofs.ARM64.ssz_get_generalized_index.Arith
import SszProofs.Reference.CallSiteProgressiveCalls
import SszProofs.Reference.MerkleWalkBounds
import SszProofs.Reference.ValueLevelWalk

/-!
The numbers of one `ssz_progressive_root` call: `lo`, `depth`, `count`, with their bounds,
the values the head loads, and the arithmetic of the two flag tests.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

abbrev lo (m : Bytes) (a : ProgressiveRoot.Args) : Nat := ProgressiveRoot.lo m a
abbrev dp (m : Bytes) (a : ProgressiveRoot.Args) : Nat := ProgressiveRoot.depth m a
abbrev cnt (m : Bytes) (a : ProgressiveRoot.Args) : Nat := (ProgressiveRoot.L m a).count
abbrev sz (m : Bytes) (a : ProgressiveRoot.Args) : Nat := workSize m a.work

theorem cs_iff (x y : BitVec 64) : ConditionHolds .CS (subFlags x y) = decide (y.toNat ≤ x.toNat) :=
  Ssz.ARM64.ssz_get_generalized_index.cond_cs x y

theorem ls_iff (x y : BitVec 64) : ConditionHolds .LS (subFlags x y) = decide (x.toNat ≤ y.toNat) :=
  Ssz.ARM64.ssz_get_generalized_index.cond_ls x y

theorem cs_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .CS (subFlags (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = decide (y ≤ x) := by
  rw [cs_iff, toNat_ofNat_lt hx, toNat_ofNat_lt hy]

theorem ls_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .LS (subFlags (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = decide (x ≤ y) := by
  rw [ls_iff, toNat_ofNat_lt hx, toNat_ofNat_lt hy]


theorem one_shl {n : Nat} (hn : n < 64) : ((1#16 : BitVec 16).zeroExtend 64) <<< n = BitVec.ofNat 64 (2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : ((1#16 : BitVec 16).zeroExtend 64).toNat = 1 := by decide
  rw [h1, Nat.one_mul]

theorem sub_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y ≤ x) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt hx, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

theorem add_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := (BitVec.ofNat_add _ _).symm

theorem e64 : ((0x040#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 64 := by decide
theorem e2 : ((0x002#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 2 := by decide

/-- The registers the two loops hold fixed. -/
def FL (n : Nat) : Bool := n == 18 || n == 19 || n == 20 || n == 23 || n == 24 || n == 25 || n == 26

theorem fl_kept : ∀ j : BitVec 5, FL j.toNat = true → Kept j := by
  intro j h
  simp only [FL, Bool.or_eq_true, beq_iff_eq] at h
  unfold Kept; omega

theorem fl18 : ∀ n, F18 n = true → FL n = true := by
  intro n h; simp only [F18, beq_iff_eq] at h; subst h; rfl

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

theorem lo_lt (m : Bytes) (a : ProgressiveRoot.Args) : lo m a < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
theorem cnt_lt (m : Bytes) (a : ProgressiveRoot.Args) : cnt m a < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
theorem dpv_lt (m : Bytes) (a : ProgressiveRoot.Args) : dp m a < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
theorem sz_lt (m : Bytes) (a : ProgressiveRoot.Args) : sz m a < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

/-- The range names spine level `k`. -/
theorem spine_of (he : ProgressiveRoot.entry m a) : SpineStart (lo m a) (dp m a) := he.2.2.2.2.2.2.2.1

theorem lo_val (he : ProgressiveRoot.entry m a) (A : Adm e m a) :
    (s0 e.state).mem.read64 (rR e.state + 0#64) = BitVec.ofNat 64 (lo m a) := by
  rw [show rR e.state + 0#64 = rR e.state + BitVec.ofNat 64 0 from rfl, rR_add A 0]
  have hF := range_fit he
  exact rd0 he A (by omega) (fun p hp => Or.inl (Or.inr (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hp ⊢; omega)))))

theorem dp_val (he : ProgressiveRoot.entry m a) (A : Adm e m a) :
    (s0 e.state).mem.read64 (rR e.state + 8#64) = BitVec.ofNat 64 (dp m a) := by
  rw [show rR e.state + 8#64 = rR e.state + BitVec.ofNat 64 8 from rfl, rR_add A 8]
  have hF := range_fit he
  exact rd0 he A (by omega) (fun p hp => Or.inl (Or.inr (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hp ⊢; omega)))))

theorem cnt_val (he : ProgressiveRoot.entry m a) (A : Adm e m a) :
    (s0 e.state).mem.read64 (rL e.state + 8#64) = BitVec.ofNat 64 (cnt m a) := by
  rw [show rL e.state + 8#64 = rL e.state + BitVec.ofNat 64 8 from rfl, rL_add A 8]
  have hF := level_fit he
  exact rd0 he A (by omega) (fun p hp => Or.inl (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))))

theorem range_rd (he : ProgressiveRoot.entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 16) :
    RdOk (s0 e.state) (W0 e.state) (rR e.state + BitVec.ofNat 64 k) := by
  rw [rR_add A k]
  have hF := range_fit he
  exact rdok_w0 he A (by omega) (fun p hp => Or.inr (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; omega))))

theorem level_rd0 (he : ProgressiveRoot.entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ 64) :
    RdOk (s0 e.state) (W0 e.state) (rL e.state + BitVec.ofNat 64 k) := by
  rw [rL_add A k]
  have hF := level_fit he
  exact rdok_w0 he A (by omega) (fun p hp => Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega)))

end

end Ssz.ARM64.ssz_progressive_root
