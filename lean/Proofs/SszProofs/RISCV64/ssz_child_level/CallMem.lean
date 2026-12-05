import SszProofs.RISCV64.ssz_child_level.Ref

/-! The memory at the call of `ssz_value_level`: the stores before the call change only
the stack region and the walk fields of `level` (`Chg`), and the call's slot holds the
child slot of the reference. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.RISCV64
open Ssz.Contract.ChildLevel
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot enterWrites)
open Ssz.Proofs.Reference.ChildSlot (childSlot)

local notation "ofN" => BitVec.ofNat 64

/-- The bytes the code changes before the call: its stack region and the walk fields. -/
def Chg (e : Env) (a : Args) (p : Crypto.Baseline.Address) : Prop :=
  Machine.stack bound e p ∨ Ssz.Contract.L0.walkBytes a.level p

/-- The memory at the call, as the contract sees it. -/
def mcOf (e : Env) (a : Args) (P : Pub) (m : Bytes) : Bytes :=
  fun p => (writes e.cpu.mem (Wmid a P e m)).read8 p

theorem wmid_chg {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    ∀ w ∈ Wmid a P e m, ∀ i < 8, Chg e a (w.1 + ofN i) := by
  have F := facts g.ent g.adm
  have V := pubv g
  have big := F.sp
  have lF := F.lF
  intro w hw i hi
  simp only [Wmid, List.mem_append] at hw
  rcases hw with (hw | hw) | hw
  · simp only [enterWrites, List.mem_map, List.mem_range'_1] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    left; unfold Machine.stack bound slot
    generalize e.cpu.reg 2 = sp at big
    bv_omega
  · unfold walkW at hw
    split at hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      right; unfold Ssz.Contract.L0.walkBytes Within
      rcases hw with rfl | rfl
      · dsimp only; rw [show (0x40 : Addr) = ofN 64 from rfl, ofN_add, ofN_add, toNat_of (by omega)]; omega
      · dsimp only; rw [show (0x48 : Addr) = ofN 72 from rfl, ofN_add, ofN_add, toNat_of (by omega)]; omega
    · simp at hw
  · simp only [slotW, List.mem_cons, List.not_mem_nil, or_false] at hw
    left; unfold Machine.stack bound
    rw [V.1] at hw
    generalize e.cpu.reg 2 = sp at big hw
    rcases hw with rfl | rfl | rfl <;> bv_omega

theorem near {p w : Addr} (h : (p - w).toNat < 8) : ∃ i, i < 8 ∧ p = w + ofN i :=
  ⟨(p - w).toNat, h, by bv_omega⟩

/-- Outside `Chg` the memory at the call is the entry memory. -/
theorem mc_out {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    {p : Crypto.Baseline.Address} (hp : ¬Chg e a p) : mcOf e a P m p = m p := by
  unfold mcOf
  rw [Ssz.RISCV64.Mem.writes_read8_outside, g.adm.memory]
  intro w hw
  by_contra hc
  obtain ⟨i, hi, rfl⟩ := near (Nat.lt_of_not_le hc)
  exact hp (wmid_chg g w hw i hi)

/-- The changed bytes are apart from the shared bytes, the parent's value and `child`. -/
theorem chg_apart {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    {p : Crypto.Baseline.Address} (hp : Chg e a p) :
    ¬Ssz.Contract.L0.sharedReads m a.ctx a.desc p ∧ ¬Ssz.Contract.L0.slotSpan (D m a) m a.node a.slot p ∧
      ¬Within a.child levelSize p := by
  rcases hp with hs | hw
  · have ap := g.adm.stackApart p hs
    refine ⟨fun h => ap.2.1 (Or.inl h), fun h => ap.2.1 (Or.inr (Or.inr (Or.inr h))), fun h => ap.2.2 (Or.inl h)⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, apCL, -, -, apSL, -, apVL⟩ := g.ent
    have hl : Within a.level levelSize p := by
      unfold Ssz.Contract.L0.walkBytes Within at hw; unfold Within levelSize; omega
    obtain ⟨a1, a2, a3, a4⟩ := apSL
    simp only [levelSize] at a1 a2 a3 a4 apCL hl
    unfold Within at hl
    refine ⟨?_, fun h => apVL p h hl, ?_⟩
    · rintro (h | h | h | h)
      · unfold descriptorBytes Within at h;  unfold Apart at a1; omega
      · unfold Within at h;  unfold Apart at a2; omega
      · unfold Within at h;  unfold Apart at a3; omega
      · unfold Within at h;  unfold Apart at a4; omega
    · intro h; unfold Within at h; simp only [levelSize] at h; unfold Apart at apCL; omega

end Ssz.RISCV64.ssz_child_level
