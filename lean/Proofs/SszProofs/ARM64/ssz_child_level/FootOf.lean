import SszProofs.ARM64.ssz_child_level.Foot
import SszProofs.ARM64.ssz_child_level.MEntryOf

/-!
`MFoot` from the contract entry: the frame is stack, the walk fields are
writable, and every load reads a readable byte.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The bytes a load may read and a store may write. -/
def Rp (e : Env) (m : Crypto.Baseline.Memory) (a : Args) (p : BitVec 64) : Prop :=
  stack e p ∨ readable m a p ∨ writable m a p
def Wp (e : Env) (m : Crypto.Baseline.Memory) (a : Args) (p : BitVec 64) : Prop := stack e p ∨ writable m a p

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem rd8L (he : entry m a) (adm : Adm e m a) (j : Nat) (hj : j + 8 ≤ 96) :
    Rd8 (Rp e m a) (cL e.state + BitVec.ofNat 64 j) := by
  have hf := lvl_fit he
  rw [cL_eq adm]
  exact nat8 (by omega) fun p hp => Or.inr (Or.inl (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at *; unfold Ssz.Layout.levelSize; omega))))

theorem mfoot (he : entry m a) (adm : Adm e m a) : MFoot e.state (Rp e m a) (Wp e m a) where
  frame := fun p hp => by
    have hs := frame_stack0 adm (k := 128) (by omega) hp
    exact ⟨Or.inl hs, Or.inl hs⟩
  walk := fun p hp => Or.inr (Or.inr (walk_within he adm hp))
  rI := by
    have hf := idx_fit he
    rw [cX_eq adm, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
    exact nat8 (A := a.index) (c := 0) (by omega) fun p hp => Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp))))
  rM := rd8L he adm 0 (by omega)
  rA := rd8L he adm 16 (by omega)
  fixed := fun _ => ⟨rd8L he adm 24 (by omega), rd8L he adm 32 (by omega)⟩
  var := fun h2 => by
    have hm := (var_iff he adm).mp h2
    refine ⟨rd8L he adm 64 (by omega), rd8L he adm 72 (by omega), rd8L he adm 24 (by omega), ?_⟩
    intro k hk
    obtain ⟨i0, hi0, hn, hv⟩ := var_start he adm hm
    rw [hn] at hk
    rw [hv, var_scan he adm hm i0 hi0 k (by omega), show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
    have hc := he.2.2.2.2.2.2.2.1
    obtain ⟨hf, hs⟩ := Ref.var_header he hm (i0 + k) (by omega)
    exact nat8 (A := Ssz.Reference.walkFrom m (i0 + k) (L m a).b) (c := 0) (by omega)
      fun p hp => Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (hs p hp)))))
  cont := fun h1 h2 h4 => by
    have cv := cont_vals he adm (fun h => h1 ((fixed_iff he adm).mpr h)) (fun h => h2 ((var_iff he adm).mpr h))
      (fun h => h4 ((pos_iff he adm).mpr h))
    have sh : ∀ {A : BitVec 64}, (∀ p, Within A 8 p → sharedReads m a.ctx a.desc p) → Rd8 (Rp e m a) A :=
      fun h p hp => Or.inr (Or.inl (Or.inl (h p hp)))
    exact ⟨sh cv.sE, sh cv.sF, rd8L he adm 24 (by omega), sh cv.sMO, sh cv.sFN, sh cv.sNB⟩
  pos := fun h4 => by
    have pv := pos_vals he adm ((pos_iff he adm).mp h4)
    have sh : ∀ {A : BitVec 64}, (∀ p, Within A 8 p → DescCtx m a p) → Rd8 (Rp e m a) A :=
      fun h p hp => Or.inr (Or.inl (Or.inl (DescCtx.shared (h p hp))))
    have scan : ∀ n P, ScanSh m a n P → ScanRd (Rp e m a) n P := by
      intro n
      induction n with
      | zero => intros; trivial
      | succ n ih => intro P h; exact ⟨sh h.1, ih _ h.2⟩
    exact ⟨sh pv.sEl, sh pv.sFb, sh pv.sLn, scan _ _ pv.sScan, rd8L he adm 24 (by omega),
      fun k hk => ⟨sh (pv.sTail k hk).1, sh (pv.sTail k hk).2.1, sh (pv.sTail k hk).2.2⟩⟩

end

end Ssz.ARM64.ssz_child_level
