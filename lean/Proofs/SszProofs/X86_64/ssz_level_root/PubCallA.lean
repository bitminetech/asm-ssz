import SszProofs.X86_64.ssz_level_root.CallARun

/-! `active_run` of `ssz_level_root` (the `ssz_active_fields_word` call) with the callee's trace, its `Exec`, entry and admissible entry exposed, for the two-run proof. Same proof as `Setup.active_run`. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.LevelRootCall Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem active_run_x {f v : Cpu} (c : AtA e m a f v) (hm2 : (L m a).mixin = 2) :
    ∃ trace f', trace.length ≤ afSteps ∧ RPiece e m a N v f' ((v.rip, callA) :: trace) (1 + trace.length) ∧
      AfterA e m a f f' ∧ Exec (cenvA e v) f' (project (cenvA e v) f' trace) ∧
      Ssz.Contract.ActiveFieldsWord.spec.entry (mcA v) (afArgs m a (xH e)) ∧
      ssz_active_fields_word.machine.admissible (cenvA e v) (mcA v) (afArgs m a (xH e)) := by
  have r := h.room
  have := h.big
  have lf := h.levelFits
  have st := h.callA_step_eq c
  obtain ⟨ent, res, incl, inclW⟩ := activeFields_call h.entry (h.active_setup c) hm2
  have adm := h.active_admissible c incl inclW
  have eq := (LocalCall.equal_iff _ _ _ _).mp ssz_active_fields_word.equal _ _ ent
  have text0 : TextLoaded e.link v.mem := by
    rw [c.mem]; exact c.after.text
  have fetched := fetch_listed lr member e.link 0x9c callA l_callA v c.rip c.live text0
  have ra : (cenvA e v).cpu.mem.readSize .q ((cenvA e v).cpu.regs.get .rsp) = pcAt e.link 0xa1 := by
    show (X86.step callA v).mem.readSize .q ((X86.step callA v).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvA e v).cpu.mem.readSize .q ((cenvA e v).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ j, fetchLinked e.link t = some j → Crypto.X86_64.isReturn j = false := by
    intro t tr tt j fj
    have f2 := fetch_listed lr member e.link 0xa1 (movR .rdi .rbx) l_hash0 {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; rfl
  obtain ⟨trace, f', run, full, bal, rn, hcl, hr, ex, G, R, fl, ft⟩ :=
    LocalCall.call eq c.live fetched rfl (cenvA e v) rfl rfl adm notRet
  have dff : f'.flags.df = false := R.2.2.2
  have stepsle : trace.length ≤ afSteps := by
    have := G.steps; rw [hr] at this
    have e2 : ssz_active_fields_word.stepBound (mcA v) (afArgs m a (xH e)) =
        13 * u64At (mcA v) ((L m a).a + 8) + 12 := rfl
    rw [e2] at this
    have hu := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt (mcA v) ((L m a).a + 8)
    have hl : (project (cenvA e v) f' trace).steps = trace.length := rfl
    unfold afSteps
    omega
  have after_eq : ∀ p, ¬Ssz.Contract.ActiveFieldsWord.writable (mcA v) (afArgs m a (xH e)) p → ¬stack (cenvA e v) p →
      f'.mem.read p = mcA v p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hr] at this; exact this
  have cs_ns : ∀ p, ¬stack e p → ¬stack (cenvA e v) p := fun p n c' => n (h.cstackA_sub c p c')
  have x_stack : ∀ p, Within (xH e) 32 p → stack e p := by
    intro p hp; unfold Within xH at hp; exact h.stack_frame p (by omega) (by omega)
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; omega
  have rsp112 : e.cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 112) + 112 := by
    rw [← h.rsp_sub 112 (by omega)]; bv_omega
  have g (q : GPR) (hq : q ∈ calleeSaved) (w : Val) (hv : v.regs.get q = w) : f'.regs.get q = w := by
    rw [R.2.2.1 q hq]
    show (X86.step callA v).regs.get q = w
    have : q ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
    rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this), hv]
  refine ⟨trace, f', stepsle, ⟨full, by simp [Nat.add_comm], bal, ?dep, ?safe, ?calls⟩,
    ?after, by rw [← hr]; exact ex, ent, adm⟩
  case dep =>
    intro x hx
    simp only [List.map_cons, observe, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [c.rsp]; exact dsp
    · have l := LocalCall.le_stackUse (cenvA e v) (observe (cenvA e v).cpu (trace.map Prod.snd)) x hx
      have gs := G.stack; rw [hr] at gs
      have z : ((cenvA e v).cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8 := Nat.le_trans l gs
      rw [h.cenvA_rsp c] at z
      rw [rsp112, show nv ((e.cpu.regs.get .rsp).toNat - 112) + 112 + 8 - x.1.regs.get .rsp =
        (nv ((e.cpu.regs.get .rsp).toNat - 112) + 8 - x.1.regs.get .rsp) + 112 by bv_omega, BitVec.toNat_add]
      rw [show (112 : Val).toNat = 112 from rfl]; exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  case safe =>
    intro w p hp
    have obs : observe v (((v.rip, callA) :: trace).map Prod.snd) =
        [(v, callA)] ++ observe (X86.step callA v) (trace.map Prod.snd) := rfl
    rw [obs, dataBytes_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨⟨acc, ha, _, j, hj, rfl⟩, ns, _⟩ := mem_dataBytes hp
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, callA, accessOf_call,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      simp only at ns hj
      have hs : stack e (v.regs.get .rsp - 8 + BitVec.ofNat 64 j) := by
        rw [c.rsp, show SP e - 8 = e.cpu.regs.get .rsp - 112 by unfold SP; rw [← h.rsp_sub 104 (by omega)]; bv_omega]
        exact h.stack_sub 112 (by decide) j hj
      exact absurd hs ns
    · obtain ⟨⟨acc, ha, hw, j, hj, rfl⟩, ns, nc⟩ := mem_dataBytes hp
      rcases LocalCall.byte_cases (cenvA e v) w _ acc ha hw j hj with s1 | s1 | s1
      · exact absurd (h.cstackA_sub c _ s1) ns
      · exact absurd s1 nc
      · cases w <;> simp only [Allowed, if_true, Bool.false_eq_true, if_false]
        · have gr := G.reads _ (by rw [hr]; exact s1)
          rcases gr with rd | wr
          · exact Or.inl (incl _ rd)
          · exact absurd (x_stack _ (inclW _ wr)) ns
        · exact absurd (x_stack _ (inclW _ (G.writes _ (by rw [hr]; exact s1)))) ns
  case calls =>
    intro nm hn
    have obs : observe v (((v.rip, callA) :: trace).map Prod.snd) =
        (v, callA) :: observe (X86.step callA v) (trace.map Prod.snd) := rfl
    rw [obs] at hn
    simp only [Machine.calls, List.filterMap_cons] at hn
    have cn : callName e.link v callA = some "ssz_active_fields_word" := by
      simp only [callName, callA]
      rw [c.rip, callA_target, calleeName_af e.link h.adm.valid]
    rw [cn] at hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl | hn
    · show _ ∈ closure; simp [closure]
    · have gc := G.calls nm (by rw [hr]; exact hn)
      simp [Ssz.Contract.ActiveFieldsWord.spec] at gc
  case after =>
    have gr := G.result
    rw [hr] at gr
    obtain ⟨_, hx⟩ := res _ _ gr
    refine ⟨c.after, fl, ft, dff, by rw [R.1, ra], ?_, g .rbx (by simp [calleeSaved]) _ c.rbx,
      g .r12 (by simp [calleeSaved]) _ c.r12, g .r13 (by simp [calleeSaved]) _ c.r13,
      g .r14 (by simp [calleeSaved]) _ c.r14, ?_, hx⟩
    · rw [R.2.1, h.cenvA_rsp c]; unfold SP; rw [nv_add]
      exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 112 + 8 = _; omega)
    · intro p hp
      have ns' : ¬stack (cenvA e v) p := fun cs' => by rw [h.cstackA_iff c] at cs'; omega
      have nw : ¬Ssz.Contract.ActiveFieldsWord.writable (mcA v) (afArgs m a (xH e)) p := fun w => by
        have w' : Within (xH e) 32 p := w
        unfold Within xH at w'; omega
      rw [after_eq p nw ns', h.mcA_eq c p (by omega)]

end Setup

end Ssz.X86_64.ssz_level_root
