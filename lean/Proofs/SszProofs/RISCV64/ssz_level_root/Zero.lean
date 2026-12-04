import SszProofs.RISCV64.ssz_level_root.After

/-! `ssz_level_root` at 0x13c6: the `mixin` load and test, and the path with no length
mixed in (to 0x13e6). -/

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
open Ssz.Proofs.Reference.CallSite.LevelRootCall (RangeSetup stArgs subtreeRoot_call)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

theorem lvl_canRead (ent : entry m a) (adm : Adm b e m a) (h : After1 b e m a s out) {k : Nat} (hk : k + 8 ≤ 96) :
    out.mem.canRead (ofN a.level + ofN k) 8 = true := by
  have lF := ent.2.2.2.1
  unfold Fits levelSize at lF
  apply h.post.auth.read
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
theorem mixinLoad (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a s out) :
    RQ Tr e.base out (Q b e m a) 0x13c6 [] (view1 a (sp1 e)) 0x13ca []
      (Function.update (view1 a (sp1 e)) 5 (some (ofN (L m a).mixin)))
      [.fetch (e.base + ofN 0x13c6) 4, .read (ofN a.level + 0x30) .double] 1 :=
  q2 (fun _ _ => Footprint.ok_fetch _ _)
    (load at_36 (by imgR) (by decide) rfl (by decide) rfl (lvl_al ent (k := 48) (by omega) rfl)
      (lvl_canRead ent adm h (k := 48) (by omega)) (wk1 ent adm hb h (k := 48) (by omega)))
    (level_read ent adm (k := 48) (by omega))

/-- The path with no length mixed in. -/
theorem pathZero (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a s out)
    (h0 : (L m a).mixin = 0) :
    ∃ u A, Seg e.base e.cpu.mem out 0 u 0 A 2 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtFin b e m a u := by
  have R := (mixinLoad ent adm hb h).trans (q1 (fun _ _ => Footprint.ok_fetch _ _)
    (brT (c := .eq) (vx := ofN (L m a).mixin) (vy := 0) at_3a (by imgR) (by decide) rfl rfl
      (by rw [h0]; rfl) (T := 0x13e6) (by decide)))
  obtain ⟨u, g, su⟩ := R.1 h.post.placed out (st1 h)
  have P := h.post
  have mu : u.mem = out.mem := su.mem
  obtain ⟨_, hres, _, _⟩ := subtreeRoot_call ent h.rs
  have R1 := hres _ _ P.res
  refine ⟨u, _, Seg.lift P.auth g, R.2, ⟨su.pc, su.known 2 _ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [su.frame 8 rfl, P.saved 8 (by decide), h.st.frame 8 rfl]
  · rw [su.frame 27 rfl, P.saved 27 (by decide), h.st.frame 27 rfl]
  · intro k hk; rw [mu]; exact slots1 adm hb h hk
  · exact LocalCallL.Auth.trans P.auth su.auth
  · rw [mu]; exact P.placed
  · rw [mu]; exact P.chg
  · have := R1.2.2.2 h0
    rw [mu]; exact this

end

end Ssz.RISCV64.ssz_level_root
