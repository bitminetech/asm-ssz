import SszProofs.ARM64.ssz_child_level.Equal
import SszProofs.ARM64.ssz_value_level.OkR24

/-!
Facts for the public trace of `ssz_child_level`.

- `write_congr`: a byte after a store depends on the memory before only outside the store.
- `p24_class`: every byte the callee loads (`OkR24`) is a readable contract byte off the
  stack, or one of the 24 slot bytes `ssz_child_level` writes.
- `vals_same`: two entries that agree on the readable bytes have the same child slot, child
  node, index, mode and walk value.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits modeVariable descriptorAt descriptorBytes)
open Ssz.Reference (walkFrom valueLevel childLevel)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

theorem write_congr (m m' : Memory) (a v q : BitVec 64) (h : Within a 8 q ∨ m.read8 q = m'.read8 q) :
    (m.write64 a v).read8 q = (m'.write64 a v).read8 q := by
  by_cases hw : Within a 8 q
  · have hq : q = a + BitVec.ofNat 64 (q - a).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    unfold Within at hw
    rw [hq, read8_write64_at _ _ _ _ hw, read8_write64_at _ _ _ _ hw]
  · rw [read8_write64_out _ _ _ _ hw, read8_write64_out _ _ _ _ hw]
    exact h.resolve_left hw

/-- A byte of the three slot stores. -/
theorem slot3_congr (m m' : Memory) (S P B F q : BitVec 64) (hq : Within (S + 96#64) 24 q) :
    (((m.write64 (S + 96#64) P).write64 (S + 104#64) B).write64 (S + 112#64) F).read8 q =
      (((m'.write64 (S + 96#64) P).write64 (S + 104#64) B).write64 (S + 112#64) F).read8 q := by
  have hc : Within (S + 96#64) 8 q ∨ Within (S + 104#64) 8 q ∨ Within (S + 112#64) 8 q := by
    unfold Within at *; bv_omega
  apply write_congr
  rcases hc with h | h | h
  · right; apply write_congr; right; apply write_congr; left; exact h
  · right; apply write_congr; left; exact h
  · left; exact h

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

/-- The bytes the callee loads. -/
theorem p24_class (he : entry m a) (adm : Adm e m a) (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = false) {p : BitVec 64}
    (hp : Ssz.ARM64.ssz_value_level.P24 (mcOf e.state) (bArgs m a e.state) p) :
    (readable m a p ∧ ¬stack e p) ∨ Within (S0 e.state + 96#64) 24 p := by
  have hun : ∀ q, readable m a q → ¬walkBytes a.level q → mcOf e.state q = m q := fun q hq hw =>
    memBl_byte he adm (notStack adm (Or.inl hq)) hw
  have hsh : Frame.AgreeOn (sharedReads m a.ctx a.desc) m (mcOf e.state) := fun q hq =>
    hun q (Or.inl hq) (fun hw => shared_notWalk he hq (by
      simp only [Ssz.Contract.L0.walkBytes, Ssz.Layout.Within] at hw ⊢; omega))
  rcases hp with h | h | h
  · -- shared
    have e1 : sharedReads (mcOf e.state) a.ctx a.desc = sharedReads m a.ctx a.desc :=
      Frame.sharedReads_frame he.1.1 he.1.2 hsh
    have h' : sharedReads m a.ctx a.desc p := by
      have : sharedReads (mcOf e.state) (bArgs m a e.state).ctx (bArgs m a e.state).desc p := h
      rw [show (bArgs m a e.state).ctx = a.ctx from rfl, show (bArgs m a e.state).desc = a.desc from rfl, e1] at this
      exact this
    exact Or.inl ⟨Or.inl h', notStack adm (Or.inl (Or.inl h'))⟩
  · right
    have hsf := slot_fit adm
    have hS := S0_toNat adm
    rw [← slotOf_eq adm, within_nat_iff (by omega)]
    exact h
  · -- the child's value bytes
    left
    obtain ⟨_, hcv, hcs⟩ := Ref.slot he hg
    have hda : Frame.AgreeOn (descriptorBytes m a.desc) m (mcOf e.state) := hsh.mono fun q hq => Or.inl hq
    have hS := Frame.descSame_of_agree he.1.1 hda
    have hspan : Frame.AgreeOn (slotSpan (D m a) m (Ref.cs m a).1 (Ref.cs m a).2) m (mcOf e.state) := by
      intro q hq
      have hpar := hcs q hq
      refine hun q (Or.inr (Or.inr (Or.inr hpar))) (fun hw => he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 q hpar ?_)
      simp only [Ssz.Contract.L0.walkBytes, Ssz.Layout.Within, Ssz.Layout.levelSize] at hw ⊢; omega
    have hsame := Frame.slot_frame_at he.1.1 hda hcv hspan
    have hni : Ssz.Contract.ValueLevel.nodeIndex (mcOf e.state) (bArgs m a e.state) = (Ref.cs m a).1 := by
      show (descriptorAt (mcOf e.state) a.desc).nodeIndex ((D m a).nodeAddr (Ref.cs m a).1) = _
      rw [Frame.nodeIndex_same hS]; exact MerkleLevels.nodeIndex_nodeAddr _ _
    have hsr : Ssz.Contract.ValueLevel.slotRef (mcOf e.state) (bArgs m a e.state) = (Ref.cs m a).2 :=
      slot_at he adm hg
    have e2 : Ssz.Contract.ValueLevel.D (mcOf e.state) (bArgs m a e.state) = descriptorAt (mcOf e.state) a.desc :=
      rfl
    generalize bArgs m a e.state = bb at h hni hsr e2
    generalize mcOf e.state = mc at h hni hsr e2 hsame
    rw [hni, hsr, e2, hsame.span] at h
    have h1 := h
    have hpar := hcs p h1
    exact ⟨Or.inr (Or.inr (Or.inr hpar)), notStack adm (Or.inl (Or.inr (Or.inr (Or.inr hpar))))⟩

end

end Ssz.ARM64.ssz_child_level
