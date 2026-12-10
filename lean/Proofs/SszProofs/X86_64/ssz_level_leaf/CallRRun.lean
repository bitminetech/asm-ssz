import SszProofs.X86_64.ssz_level_leaf.CallRAdm

/-! The `call` of `ssz_level_root` at 0xc0 as a piece, from the callee's `EqualAt`
(contract `withBC`, bound `bR`) at every call memory `RootSetup` allows (`RootOk`), to
label 90 with the leaf's result. -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LeafCall Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved leaI zeroD)
open Crypto.ARM64.Imported (DataAccess)

/-- What the joint induction gives for the `ssz_level_root` call of a leaf that is a value. -/
def RootOk (m : Bytes) (a : Args) (N T : Nat) (bR sbR : Bytes → Ssz.Contract.LevelRoot.Args → Nat) : Prop :=
  ∀ mc, childGap (D m a) (L m a) (idx m a) = false → RootSetup m mc a →
    LocalCall.EqualAt (withBC Ssz.Contract.LevelRoot.spec bR) .x86_64 sbR (Root.machineAt bR) mc (la m a) ∧
    bR mc (la m a) + 64 ≤ N ∧ sbR mc (la m a) ≤ T

theorem calleeName_lr (link : Link) (valid : link.Valid) :
    calleeName link (link.base + BitVec.ofNat 64 level_root.offset) = "ssz_level_root" := by
  unfold calleeName
  have ne : link.base + BitVec.ofNat 64 level_root.offset ≠ link.sha := by
    intro c
    have t := valid.text
    have ap := valid.apart
    have := congrArg BitVec.toNat c
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 level_root.offset).toNat = 0x470 from rfl] at this
    have ts : textSize = 0x2e40 := rfl
    have is : Crypto.X86_64.image.size = 1200 := ssz_hash_pair.Witness.image_size
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [if_neg ne]
  have hf : (fun r : Routine => link.base + BitVec.ofNat 64 r.offset == link.base + BitVec.ofNat 64 level_root.offset) =
      (fun r : Routine => BitVec.ofNat 64 r.offset == BitVec.ofNat 64 level_root.offset) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => by have := congrArg (· - link.base) h; simpa using this, fun h => by rw [h]⟩
  rw [hf]
  decide +kernel

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- The bytes of `level` are not written by the `ssz_level_root` callee. -/
theorem level_not_rootW (u : Cpu) (c : AtR e m a u) (hm : (L m a).mode ≠ modePacked) (p : Val)
    (hp : Within a.level 96 p) : ¬Ssz.Contract.LevelRoot.writable (mcR u) (la m a) p := by
  obtain ⟨wr1, wr2⟩ := h.work_room hm
  have wr176 := work_big h.entry hm c.ng
  obtain ⟨_, _, wl, _, _, _⟩ := h.work_imp hm
  have lS : ApartFromShared m a.ctx a.desc a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ol := h.out_level
  have rs := h.root_setup u c hm
  have ws : workSize (mcR u) (leafChildWorkAt a.work) = workSize m a.work - 104 := rs.childWork.2
  have sh : shaInput (mcR u) a.ctx = shaInput m a.ctx := shaInput_agree rs.agree
  obtain ⟨_, _, l3, _⟩ := lS
  unfold Apart levelSize at wl l3
  unfold Within at hp
  intro w
  rcases w with w | w | w | w
  · have w' : Within a.out 32 p := w
    unfold Within at w'; omega
  · have w' : Within (leafChildWorkAt a.work) (workSize (mcR u) (leafChildWorkAt a.work)) p := w
    rw [ws] at w'; unfold Within leafChildWorkAt levelSize at w'; omega
  · have w' : walkBytes (leafChildLevelAt a.work) p := w
    unfold walkBytes Within leafChildLevelAt at w'; omega
  · have w' : shaInput (mcR u) a.ctx p := w
    rw [sh] at w'; unfold shaInput Within at w'; omega

/-- The size word of the work area is not written by the `ssz_level_root` callee. -/
theorem work_not_rootW (u : Cpu) (c : AtR e m a u) (hm : (L m a).mode ≠ modePacked) (p : Val)
    (hp : Within a.work 8 p) : ¬Ssz.Contract.LevelRoot.writable (mcR u) (la m a) p := by
  obtain ⟨wr1, wr2⟩ := h.work_room hm
  have wr176 := work_big h.entry hm c.ng
  obtain ⟨_, wo, _, _, wS, _⟩ := h.work_imp hm
  have rs := h.root_setup u c hm
  have ws : workSize (mcR u) (leafChildWorkAt a.work) = workSize m a.work - 104 := rs.childWork.2
  have sh : shaInput (mcR u) a.ctx = shaInput m a.ctx := shaInput_agree rs.agree
  obtain ⟨_, _, l3, _⟩ := wS
  unfold Apart at wo l3
  unfold Within at hp
  intro w
  rcases w with w | w | w | w
  · have w' : Within a.out 32 p := w
    unfold Within at w'; omega
  · have w' : Within (leafChildWorkAt a.work) (workSize (mcR u) (leafChildWorkAt a.work)) p := w
    rw [ws] at w'; unfold Within leafChildWorkAt levelSize at w'; omega
  · have w' : walkBytes (leafChildLevelAt a.work) p := w
    unfold walkBytes Within leafChildLevelAt at w'; omega
  · have w' : shaInput (mcR u) a.ctx p := w
    rw [sh] at w'; unfold shaInput Within at w'; omega

theorem call_root (u : Cpu) (c : AtR e m a u) (hm : (L m a).mode ≠ modePacked)
    (hg : childGap (D m a) (L m a) (idx m a) = false) (T : Nat)
    (bR sbR : Bytes → Ssz.Contract.LevelRoot.Args → Nat) (hR : RootOk m a N T bR sbR) :
    ∃ tr g k, k ≤ T ∧ LPiece e m a N u g tr (1 + k) ∧ Exit e g ∧
      (∀ p, ¬stack e p → ¬writable m a p → g.mem.read p = m p) ∧ result m a Status.OK g.mem.read ∧
      (∀ i < 8, g.mem.read (addr (a.work + i)) = m (addr (a.work + i))) := by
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
  have gr := G.result
  rw [hr] at gr
  obtain ⟨_, hout⟩ := res _ _ gr
  have wk : ∀ i < 8, f.mem.read (addr (a.work + i)) = m (addr (a.work + i)) := by
    intro i hi
    obtain ⟨wr1, wr2⟩ := h.work_room hm
    have wr176 := work_big h.entry hm c.ng
    obtain ⟨_, _, wl, _, _, _⟩ := h.work_imp hm
    unfold Apart levelSize at wl
    have hw : Within a.work 8 (addr (a.work + i)) := by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    have ns := h.writable_not_stack (h.work_writable hm (addr (a.work + i)) ⟨by rw [toNat_ofNat_lt (by omega)]; omega,
      by rw [toNat_ofNat_lt (by omega)]; omega⟩)
    rw [after_eq _ (h.work_not_rootW u c hm _ hw) (cs_ns _ ns), h.mcR_ns u c _ ns]
    exact c.keepW _ ns (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
      (by unfold walkBytes Within; rw [toNat_ofNat_lt (by omega)]; omega)
  refine ⟨_, f, trace.length, stepsle, P, ⟨fl, ft, R.2.2.2, by rw [R.1, ra], ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [R.2.1, h.cenvR_rsp u c b]; unfold SP; rw [nv_add]
    exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 64 + 8 = _; omega)
  · intro p lo hi
    have ns' : ¬stack (cenvR e u b) p := fun cs' => by rw [h.cstackR_iff u c b hb] at cs'; omega
    have nw : ¬Ssz.Contract.LevelRoot.writable (mcR u) (la m a) p := fun w =>
      h.writable_not_stack (inclW p w) (h.stack_frame p (by omega) hi)
    rw [after_eq p nw ns', h.mcR_eq u c p (by omega)]; exact c.saved p lo hi
  · intro p ns nw
    rw [after_eq p (fun w => nw (inclW p w)) (cs_ns p ns), h.mcR_ns u c p ns]
    exact c.keepW p ns (fun w => nw (h.work_writable hm p
      ⟨by unfold Within at w; omega, by unfold Within at w; omega⟩)) (fun w => nw (Or.inr (Or.inr (Or.inl w))))
  · have walk : ∀ i < 16, f.mem.read (addr (a.level + 64 + i)) = u.mem.read (addr (a.level + 64 + i)) := by
      intro i hi
      have hw : Within a.level 96 (addr (a.level + 64 + i)) := by
        unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
      have ns := h.readable_not_stack (Or.inr (Or.inl hw))
      rw [after_eq _ (h.level_not_rootW u c hm _ hw) (cs_ns _ ns), h.mcR_ns u c _ ns]
    refine ⟨rfl, hout, ?_, ?_⟩
    · rw [if_neg hm]
      exact holdsU64_same c.walkI (fun i hi => walk i (by omega))
    · rw [if_neg hm]
      exact ⟨holdsU64_same c.walkV (fun i hi => by
        rw [show a.level + 72 + i = a.level + 64 + (8 + i) by omega]; exact walk _ (by omega)),
        fun _ => Ssz.Proofs.Reference.Frame.u64At_same (fun i hi => wk i hi)⟩
  · exact wk

end Setup

end Ssz.X86_64.ssz_level_leaf
