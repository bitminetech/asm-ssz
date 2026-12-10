import SszProofs.RISCV64.ssz_level_root.After

/-! `ssz_level_root` at 0x456: the `mixin` load and test, and the path with no length
mixed in (to 0x3d6). -/

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.RISCV64.ssz_level_root.Listed
open Ssz.Proofs.Reference.CallSite.LevelRootCall (RangeSetup stArgs)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {u : CPU}

theorem lvl_canRead (ent : entry m a) (adm : Adm b e m a) (h : After1 b e m a u) {k : Nat} (hk : k + 8 ≤ 96) :
    u.mem.canRead (ofN a.level + ofN k) 8 = true := by
  have lF := ent.2.2.2.1
  unfold Fits levelSize at lF
  apply h.auth.read
  apply Ssz.RISCV64.Mem.canRead_from
  intro i hi
  refine adm.readPerm _ (Or.inr (Or.inl ?_))
  unfold Within levelSize
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_of (by omega)]; omega

theorem lvl_al (ent : entry m a) {k : Nat} (hk : k + 8 ≤ 96) (hk8 : k % 8 = 0) :
    (ofN a.level + ofN k).toNat % 8 = 0 := by
  have lF := ent.2.2.2.1
  have lA := ent.2.2.1
  unfold Fits levelSize at lF
  rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega

/-- The load of `mixin`. -/
theorem mixinLoad (ent : entry m a) (adm : Adm b e m a) (h : After1 b e m a u) :
    RQ Tr e.base u (Q b e m a) 0x456 [] (view1 a (sp1 e)) 0x45a []
      (Function.update (view1 a (sp1 e)) 5 (some (ofN (L m a).mixin)))
      [.fetch (e.base + ofN 0x456) 4, .read (ofN a.level + 0x30) .double] 1 :=
  q2 (fun _ _ => Footprint.ok_fetch _ _)
    (load at_46 (by imgR) (by decide) rfl (by decide) rfl (lvl_al ent (k := 48) (by omega) rfl)
      (lvl_canRead ent adm h (k := 48) (by omega)) (wk1 ent adm h (k := 48) (by omega)))
    (level_read ent adm (k := 48) (by omega))

/-- The state at 0x48a from a state with the `mixin` test passed (`mixin = 0`), as an `AtFin`. -/
theorem atFin_of {t : CPU} (h : After1 b e m a u) (hpc : t.pc = e.base + ofN 0x48a) (h2 : t.reg 2 = sp1 e) (h8 : t.reg 8 = u.reg 8) (h27 : t.reg 27 = u.reg 27)
    (hmem : t.mem = u.mem) (h0 : (L m a).mixin = 0) : AtFin b e m a t := by
  refine ⟨hpc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h2
  · rw [h8, h.r8]
  · rw [h27, h.r27]
  · intro k hk; rw [hmem]; exact h.slots k hk
  · rw [hmem]; exact h.auth
  · rw [hmem]; exact h.placed
  · rw [hmem]; exact h.chg
  · rw [hmem]; exact h.zero h0

/-- The path with nothing mixed in. -/
theorem pathZero (ent : entry m a) (adm : Adm b e m a) (h : After1 b e m a u)
    (h0 : (L m a).mixin = 0) :
    ∃ t A, Seg e.base e.cpu.mem u 0 t 0 A 2 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtFin b e m a t := by
  have R := (mixinLoad ent adm h).trans (q1 (fun _ _ => Footprint.ok_fetch _ _)
    (brT (c := .eq) (vx := ofN (L m a).mixin) (vy := 0) at_4a (by imgR) (by decide) rfl rfl
      (by rw [h0]; rfl) (T := 0x48a) (by decide)))
  obtain ⟨t, g, su⟩ := R.1 h.placed u (st1 h)
  exact ⟨t, _, Seg.lift h.auth g, R.2, atFin_of h su.pc (su.known 2 _ rfl) (su.frame 8 rfl) (su.frame 27 rfl) su.mem h0⟩
end
end Ssz.RISCV64.ssz_level_root
