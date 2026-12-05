import SszProofs.ARM64.ssz_child_level.Vals

/-!
The write sets `W0` and `W` of the run against the contract's bytes: no readable
byte is in `W0` (the callee's `Slot` is on the stack, the child is apart from
every input), and no shared read, value byte or `Level` field below the walk
fields is in `W`.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem child_fit (he : entry m a) : a.child + 96 ≤ 2 ^ 64 := he.2.2.2.2.2.2.2.2.2.1

theorem slot_notR (adm : Adm e m a) {p : BitVec 64} (h : readable m a p ∨ writable m a p)
    (hp : Within (S0 e.state + 96#64) 24 p) : False :=
  notStack adm h (frame_stack adm (c := 96) (k := 24) (by omega) hp)

theorem child_within (he : entry m a) (adm : Adm e m a) {p : BitVec 64} (hp : Within (cH e.state) 80 p) :
    Ssz.Layout.Within a.child 96 p := by
  have hf := child_fit he
  rw [cH_eq adm, within_nat_iff (by omega)] at hp
  unfold Ssz.Layout.Within at hp ⊢; omega

theorem walk_within (he : entry m a) (adm : Adm e m a) {p : BitVec 64} (hp : Within (cL e.state + 64#64) 16 p) :
    Ssz.Layout.Within (a.level + 64) 16 p := by
  have hf := lvl_fit he
  rw [cL_eq adm, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, off_ofNat,
    within_nat_iff (by omega)] at hp
  exact hp

theorem shared_notChild (he : entry m a) {p : Crypto.Baseline.Address} (h : sharedReads m a.ctx a.desc p) :
    ¬Ssz.Layout.Within a.child 96 p := by
  obtain ⟨s1, s2, s3, s4⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases h with h | h | h | h
  · exact apart_within s1 h
  · exact apart_within s2 h
  · exact apart_within s3 h
  · exact apart_within s4 h

theorem shared_notWalk (he : entry m a) {p : Crypto.Baseline.Address} (h : sharedReads m a.ctx a.desc p) :
    ¬Ssz.Layout.Within (a.level + 64) 16 p := by
  obtain ⟨s1, s2, s3, s4⟩ := he.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sub : ∀ q, Ssz.Layout.Within (a.level + 64) 16 q → Ssz.Layout.Within a.level 96 q := by
    intro q hq; unfold Ssz.Layout.Within at *; omega
  intro hw
  rcases h with h | h | h | h
  · exact apart_within s1 h (sub p hw)
  · exact apart_within s2 h (sub p hw)
  · exact apart_within s3 h (sub p hw)
  · exact apart_within s4 h (sub p hw)

/-- No readable byte is in `W0`. -/
theorem notW0 (he : entry m a) (adm : Adm e m a) {p : BitVec 64} (h : readable m a p) : ¬W0 e.state p := by
  rintro (hs | hc)
  · exact slot_notR adm (Or.inl h) hs
  · have hc' := child_within he adm hc
    rcases h with h | h | h | h
    · exact shared_notChild he h hc'
    · exact apart_within he.2.2.2.2.2.2.2.2.2.2.1 h hc'
    · exact apart_within he.2.2.2.2.2.2.2.2.2.2.2.1 h hc'
    · exact he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p h hc'

/-- Shared reads, the parent's value bytes and the first 64 bytes of `level` are not in `W`. -/
theorem notW (he : entry m a) (adm : Adm e m a) {p : BitVec 64}
    (h : sharedReads m a.ctx a.desc p ∨ slotSpan (D m a) m a.node a.slot p ∨ Ssz.Layout.Within a.level 64 p) :
    ¬W e.state p := by
  have hr : readable m a p := by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · refine Or.inr (Or.inl ?_); unfold Ssz.Layout.Within at *; unfold Ssz.Layout.levelSize; omega
  rintro (h0 | hw)
  · exact notW0 he adm hr h0
  · have hw' := walk_within he adm hw
    rcases h with h | h | h
    · exact shared_notWalk he h hw'
    · refine he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p h ?_
      unfold Ssz.Layout.Within at *; unfold Ssz.Layout.levelSize; omega
    · unfold Ssz.Layout.Within at *; omega

end

end Ssz.ARM64.ssz_child_level
