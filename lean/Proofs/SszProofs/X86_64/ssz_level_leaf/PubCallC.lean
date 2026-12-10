import SszProofs.X86_64.ssz_level_leaf.PubPacked

/-! `call_child` of `ssz_level_leaf` (the `ssz_child_level` call at 0x7e) with the callee's
trace, its `Exec`, its admissible entry and its contract entry exposed, for the two-run
proof. Same proof as `Setup.call_child`. -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LeafCall Ssz.Proofs.Reference.Frame
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved leaI)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem call_child_x (v : Cpu) (c : AtC e m a v) (hm : (L m a).mode ≠ modePacked) :
    ∃ trace f, LPiece e m a N v f ((v.rip, callC) :: trace) (1 + trace.length) ∧ AfterC e m a f ∧
      Exec (cenvC e v) f (project (cenvC e v) f trace) ∧
      ssz_child_level.machine.admissible (cenvC e v) (mcC v) (clArgs a) ∧
      Ssz.Contract.ChildLevel.entry (mcC v) (clArgs a) := by
  have r := h.room
  have := h.big
  have xf := h.indexFits
  have st := h.callC_step_eq v c
  have agree : AgreeOn (readable m a) m (mcC v) := fun p hp => h.mcC_off v c p (h.readable_not_stack hp)
  obtain ⟨ent, res, incl, inclW⟩ := childLevel_call h.entry hm agree
  have adm := h.adm_child v c hm incl inclW
  have eq := (LocalCall.equal_iff _ _ _ _).mp ssz_child_level.equal _ _ ent
  have text0 : TextLoaded e.link v.mem := by rw [c.mem]; exact h.keep0_text h.keep0_M1
  have fetched := fetch_listed ll member e.link 0x7e callC l_callC v c.rip c.live text0
  have ra : (cenvC e v).cpu.mem.readSize .q ((cenvC e v).cpu.regs.get .rsp) = pcAt e.link 0x83 := by
    show (X86.step callC v).mem.readSize .q ((X86.step callC v).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvC e v).cpu.mem.readSize .q ((cenvC e v).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ j, fetchLinked e.link t = some j → Crypto.X86_64.isReturn j = false := by
    intro t tr tt j fj
    have f2 := fetch_listed ll member e.link 0x83 testRax l_test {t with ms := none}
      (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; rfl
  have sp64 : SP e - 8 = e.cpu.regs.get .rsp - 64 := by
    unfold SP; rw [← h.rsp_sub 56 (by omega)]; bv_omega
  have hR : ((cenvC e v).cpu.regs.get .rsp).toNat + 8 + 64 = (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [h.cenvC_rsp v c, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link v callC = some "ssz_child_level" := by
    simp only [callName, callC]
    rw [c.rip, callC_target, calleeName_cl e.link h.adm.valid]
  obtain ⟨trace, f, run, P, hr, ex, G, R, fl, ft⟩ := call_piece (N := N) (Al := Allowed m a) (C := CallOk)
    (spec := Ssz.Contract.ChildLevel.spec) eq c.live fetched rfl (cenvC e v) rfl rfl ⟨adm, rfl⟩ notRet
    (by rw [callC, accessOf_call])
    (fun j hj => by rw [c.rsp, sp64]; exact h.stack_sub 64 (by decide) j hj)
    (by rw [c.rsp, h.depth_sp]; omega)
    (h.cstackC_sub v c) (Nat.le_refl _)
    (depC_of hR (by rw [h.cenvC_rsp v c, toNat_ofNat_lt (by omega)]; show 104 ≤ _; omega) (by show 64 + 104 ≤ N; omega) r.2)
    (fun p hp _ => Or.inl (incl p hp)) (fun p hp _ => ⟨inclW p hp, Or.inr (inclW p hp)⟩)
    (fun c' hc => by rw [hcn] at hc; cases hc; show _ ∈ closure; simp [closure])
    (fun c' hc => by
      simp [Ssz.Contract.ChildLevel.spec] at hc
      subst hc; show _ ∈ closure; simp [closure])
  have idxEq : Ssz.Contract.ChildLevel.idx (mcC v) (clArgs a) = idx m a :=
    Frame.u64At_same (fun i hi => agree _ (h.within_index i hi))
  have stepsle : trace.length ≤ 120 + 14 * 2 ^ 64 := by
    have := G.steps; rw [hr] at this
    have hi := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt (mcC v) (clArgs a).index
    have hu := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt (mcC v) ((Ssz.Contract.ChildLevel.L (mcC v) (clArgs a)).a + 8)
    have e2 : ssz_child_level.stepBound (mcC v) (clArgs a) = 120 + 5 * Ssz.Contract.ChildLevel.idx (mcC v) (clArgs a) +
        9 * u64At (mcC v) ((Ssz.Contract.ChildLevel.L (mcC v) (clArgs a)).a + 8) := rfl
    rw [e2] at this
    unfold Ssz.Contract.ChildLevel.idx at this
    have hl : (project (cenvC e v) f trace).steps = trace.length := rfl
    omega
  have after_eq : ∀ p, ¬Ssz.Contract.ChildLevel.writable (mcC v) (clArgs a) p → ¬stack (cenvC e v) p →
      f.mem.read p = mcC v p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hr] at this; exact this
  have cs_ns : ∀ p, ¬stack e p → ¬stack (cenvC e v) p := fun p n c' => n (h.cstackC_sub v c p c')
  have g (q : GPR) (hq : q ∈ calleeSaved) (w : Val) (hv : v.regs.get q = w) : f.regs.get q = w := by
    rw [R.2.2.1 q hq]
    show (X86.step callC v).regs.get q = w
    have : q ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
    rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this), hv]
  have gr := G.result
  rw [hr] at gr
  obtain ⟨hgp, hok⟩ := res _ _ gr
  have hwIV : HoldsU64 f.mem.read (a.level + 64) (childLevel (D m a) m (L m a) (idx m a)).2.1 ∧
      HoldsU64 f.mem.read (a.level + 72) (childLevel (D m a) m (L m a) (idx m a)).2.2 := by
    cases hg : childGap (D m a) (L m a) (idx m a) with
    | true => exact ⟨(hgp hg).2.2.1, (hgp hg).2.2.2⟩
    | false => exact ⟨(hok hg).2.2.1, (hok hg).2.2.2⟩
  have hgapR : childGap (D m a) (L m a) (idx m a) = true → (f.regs.get .rax).toNat ≠ 0 := fun hg => by
    have s : (f.regs.get .rax).toNat = Status.PATH_INTO_GAP := (hgp hg).1
    rw [s]; first | decide | simp [Status.PATH_INTO_GAP]
  have hokR : childGap (D m a) (L m a) (idx m a) = false → f.regs.get .rax = 0 := fun hg =>
    BitVec.eq_of_toNat_eq (by
      have s : (f.regs.get .rax).toNat = Status.OK := (hok hg).1
      rw [s]; rfl)
  have aft : AfterC e m a f := by
    refine ⟨fl, ft, R.2.2.2, by rw [R.1, ra], ?_, g .rbx (by simp [calleeSaved]) _ c.rbx,
      g .rbp (by simp [calleeSaved]) _ c.rbp, g .r12 (by simp [calleeSaved]) _ c.r12, g .r13 (by simp [calleeSaved]) _ c.r13,
      g .r14 (by simp [calleeSaved]) _ c.r14, g .r15 (by simp [calleeSaved]) _ c.r15, ?_, ?_, hgapR, hokR, fun hg => (hok hg).2.1, hwIV.1, hwIV.2⟩
    · rw [R.2.1, h.cenvC_rsp v c]; unfold SP; rw [nv_add]
      exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 64 + 8 = _; omega)
    · intro p lo hi
      have ns' : ¬stack (cenvC e v) p := fun cs' => by rw [h.cstackC_iff v c] at cs'; omega
      have nw : ¬Ssz.Contract.ChildLevel.writable (mcC v) (clArgs a) p := fun w =>
        h.writable_not_stack (inclW p w) (h.stack_frame p (by omega) hi)
      rw [after_eq p nw ns', h.mcC_eq v c p (by omega)]
    · intro p ns hw hk
      rw [after_eq p (fun w => w.elim hw hk) (cs_ns p ns)]
      exact h.mcC_off v c p ns
  exact ⟨trace, f, P, aft, by rw [← hr]; exact ex, ⟨adm, rfl⟩, ent⟩

end Setup

end Ssz.X86_64.ssz_level_leaf
