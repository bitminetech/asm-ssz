import SszProofs.ARM64.ssz_child_level.WSets

/-!
The variable mode of `ssz_child_level` against the reference: the scan starts at
nested value `i0` (0, or `walk_i` when the index is not below it), its `n`
steps visit nested values `i0` to `index`, and it ends at nested value `index`
(`varV_eq`).
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits Level levelAt formPlace formNested modeFixed modeVariable modeFields)
open Ssz.Reference (walkFrom)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem wi_eq (he : entry m a) (adm : Adm e m a) : wiOf (m0 e.state) (cL e.state) = BitVec.ofNat 64 (L m a).walkI :=
  rdL he adm 64 (by omega)
theorem wv_eq (he : entry m a) (adm : Adm e m a) : wvOf (m0 e.state) (cL e.state) = BitVec.ofNat 64 (L m a).walkV :=
  rdL he adm 72 (by omega)
theorem bb_eq (he : entry m a) (adm : Adm e m a) : bbOf (m0 e.state) (cL e.state) = BitVec.ofNat 64 (L m a).b :=
  rdL he adm 24 (by omega)

/-- The header of nested value `t` read after ENTER. -/
theorem rd_header (he : entry m a) (adm : Adm e m a) (hm : (L m a).mode = modeVariable) (t : Nat)
    (ht : t < (L m a).count) :
    (m0 e.state).read64 (BitVec.ofNat 64 (walkFrom m t (L m a).b)) =
      BitVec.ofNat 64 (u64At m (walkFrom m t (L m a).b)) := by
  obtain ⟨hf, hs⟩ := Ref.var_header he hm t ht
  exact rd0 adm hf fun p hp => Or.inl (Or.inr (Or.inr (Or.inr (hs p hp))))

theorem var_start (he : entry m a) (adm : Adm e m a) (hm : (L m a).mode = modeVariable) :
    ∃ i0, i0 ≤ idx m a ∧ nOf (m0 e.state) (cL e.state) (cI e.state) = idx m a - i0 ∧
      v0Of (m0 e.state) (cL e.state) (cI e.state) = BitVec.ofNat 64 (walkFrom m i0 (L m a).b) := by
  have hk : (cI e.state).toNat = idx m a := by rw [cI_eq he adm]; exact toNat_ofNat_lt (lt64 _)
  have hw : (wiOf (m0 e.state) (cL e.state)).toNat = (L m a).walkI := by
    rw [wi_eq he adm]; exact toNat_ofNat_lt (lt64 _)
  by_cases hr : restartOf (m0 e.state) (cL e.state) (cI e.state)
  · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · unfold nOf i0Of; rw [if_pos hr, hk]; rfl
    · unfold v0Of; rw [if_pos hr, bb_eq he adm]; rfl
  · have hle : (L m a).walkI ≤ idx m a := by unfold restartOf at hr; omega
    refine ⟨(L m a).walkI, hle, ?_, ?_⟩
    · unfold nOf i0Of; rw [if_neg hr, hk, hw]
    · unfold v0Of; rw [if_neg hr, wv_eq he adm, Ref.var_walk he hm hle]

/-- Every scan value is the address of a nested value. -/
theorem var_scan (he : entry m a) (adm : Adm e m a) (hm : (L m a).mode = modeVariable) (i0 : Nat)
    (hi0 : i0 ≤ idx m a) (j : Nat) (hj : j ≤ idx m a - i0) :
    vAt (m0 e.state) j (BitVec.ofNat 64 (walkFrom m i0 (L m a).b)) =
      BitVec.ofNat 64 (walkFrom m (i0 + j) (L m a).b) := by
  have hk := he.2.2.2.2.2.2.2.1
  exact vAt_walk _ _ j i0 fun t ht => rd_header he adm hm (i0 + t) (by omega)

theorem varV_eq (he : entry m a) (adm : Adm e m a) (hm : (L m a).mode = modeVariable) :
    varV (m0 e.state) (cL e.state) (cI e.state) = BitVec.ofNat 64 (walkFrom m (idx m a) (L m a).b) := by
  obtain ⟨i0, hi0, hn, hv⟩ := var_start he adm hm
  unfold varV
  rw [hn, hv, var_scan he adm hm i0 hi0 _ (Nat.le_refl _), Nat.add_sub_cancel' hi0]

end

end Ssz.ARM64.ssz_child_level
