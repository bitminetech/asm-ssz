import SszProofs.X86_64.ssz_level_leaf.PubCallC

/-! `call_root` of `ssz_level_leaf` (the `ssz_level_root` call at 0xc0) with the callee's
trace, its `Exec`, its admissible entry and its contract entry exposed, for the two-run
proof. Same proof as `Setup.call_root`, without the result part. -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LeafCall Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved leaI zeroD)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem call_root_x (u : Cpu) (c : AtR e m a u) (hm : (L m a).mode ≠ modePacked)
    (hg : childGap (D m a) (L m a) (idx m a) = false) (T : Nat)
    (bR sbR : Bytes → Ssz.Contract.LevelRoot.Args → Nat) (hR : RootOk m a N T bR sbR) :
    ∃ trace g, LPiece e m a N u g ((u.rip, callR) :: trace) (1 + trace.length) ∧ Exit e g ∧
      Exec (cenvR e u (bR (mcR u) (la m a))) g (project (cenvR e u (bR (mcR u) (la m a))) g trace) ∧
      (Root.machineAt bR).admissible (cenvR e u (bR (mcR u) (la m a))) (mcR u) (la m a) ∧
      Ssz.Contract.LevelRoot.entry (mcR u) (la m a) := by
  have r := h.room
  have := h.big
  have lf := h.levelFits
  have st := h.callR_step_eq u c
  have rs := h.root_setup u c hm
  obtain ⟨eqR, hb, hT⟩ := hR _ hg rs
  obtain ⟨ent, res, incl, inclW⟩ := levelRoot_call h.entry hm hg rs
  obtain ⟨wr1, wr2⟩ := h.work_room hm
  have wr176 := work_big h.entry hm c.ng
  set b := bR (mcR u) (la m a) with hbdef
  have adm := h.adm_root u c hm b hb incl inclW
  have fetched := fetch_listed ll member e.link 0xc0 callR l_callR u c.rip c.live c.text
  have ra : (cenvR e u b).cpu.mem.readSize .q ((cenvR e u b).cpu.regs.get .rsp) = pcAt e.link 0xc5 := by
    show (X86.step callR u).mem.readSize .q ((X86.step callR u).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvR e u b).cpu.mem.readSize .q ((cenvR e u b).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ j, fetchLinked e.link t = some j → Crypto.X86_64.isReturn j = false := by
    intro t tr tt j fj
    have f2 := fetch_listed ll member e.link 0xc5 zeroD l_zero {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; rfl
  have sp64 : SP e - 8 = e.cpu.regs.get .rsp - 64 := by
    unfold SP; rw [← h.rsp_sub 56 (by omega)]; bv_omega
  have hR' : ((cenvR e u b).cpu.regs.get .rsp).toNat + 8 + 64 = (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [h.cenvR_rsp u c b, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link u callR = some "ssz_level_root" := by
    simp only [callName, callR]
    rw [c.rip, callR_target, calleeName_lr e.link h.adm.valid]
  obtain ⟨trace, f, run, P, hr, ex, G, R, fl, ft⟩ := call_piece (N := N) (Al := Allowed m a) (C := CallOk)
    (spec := withBC Ssz.Contract.LevelRoot.spec bR) eqR c.live fetched rfl (cenvR e u b) rfl rfl ⟨adm, rfl⟩ notRet
    (by rw [callR, accessOf_call])
    (fun j hj => by rw [c.rsp, sp64]; exact h.stack_sub 64 (by decide) j hj)
    (by rw [c.rsp, h.depth_sp]; omega)
    (h.cstackR_sub u c b hb) (Nat.le_refl _)
    (depC_of hR' (by rw [h.cenvR_rsp u c b, toNat_ofNat_lt (by omega)]; show b ≤ _; omega)
      (by show 64 + b ≤ N; omega) r.2)
    (fun p hp _ => incl p hp) (fun p hp _ => ⟨inclW p hp, Or.inr (inclW p hp)⟩)
    (fun c' hc => by rw [hcn] at hc; cases hc; show _ ∈ closure; simp [closure])
    (fun c' hc => hc)
  have stepsle : trace.length ≤ T := by
    have := G.steps; rw [hr] at this; exact Nat.le_trans this hT
  have after_eq : ∀ p, ¬Ssz.Contract.LevelRoot.writable (mcR u) (la m a) p → ¬stack (cenvR e u b) p →
      f.mem.read p = mcR u p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hr] at this; exact this
  have cs_ns : ∀ p, ¬stack e p → ¬stack (cenvR e u b) p := fun p n c' => n (h.cstackR_sub u c b hb p c')
  refine ⟨trace, f, P, ⟨fl, ft, R.2.2.2, by rw [R.1, ra], ?_, ?_⟩, by rw [← hr]; exact ex, ⟨adm, rfl⟩, ent⟩
  · rw [R.2.1, h.cenvR_rsp u c b]; unfold SP; rw [nv_add]
    exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 64 + 8 = _; omega)
  · intro p lo hi
    have ns' : ¬stack (cenvR e u b) p := fun cs' => by rw [h.cstackR_iff u c b hb] at cs'; omega
    have nw : ¬Ssz.Contract.LevelRoot.writable (mcR u) (la m a) p := fun w =>
      h.writable_not_stack (inclW p w) (h.stack_frame p (by omega) hi)
    rw [after_eq p nw ns', h.mcR_eq u c p (by omega)]; exact c.saved p lo hi

end Setup

end Ssz.X86_64.ssz_level_leaf
