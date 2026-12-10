import SszProofs.X86_64.ssz_level_root.CallA
import SszProofs.X86_64.ssz_active_fields_word.Equal

/-! The `call` of `ssz_active_fields_word` at offset 0x9c through `LocalCall.call` with
`ssz_active_fields_word.equal` (callee stack bound 8: the region `[R - 112, R - 104)`). The callee writes
the word buffer `x = R - 88` on the caller's stack. The instruction count of the call is below
`13 * 2 ^ 64 + 12` (`13 n + 12` with a record count `n < 2 ^ 64`). -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.LevelRootCall Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem l_hash0 : listed lr 0xa1 [movR .rdi .rbx] = true := by decide +kernel

/-- The instruction bound of the call: `13 n + 12`, `n < 2 ^ 64`. -/
def afSteps : Nat := 13 * 2 ^ 64 + 12

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem cenvA_rsp {f v : Cpu} (c : AtA e m a f v) :
    (cenvA e v).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 112) := by
  show (X86.step callA v).regs.get .rsp = _
  rw [h.callA_step_eq c]; simp

theorem cstackA_iff {f v : Cpu} (c : AtA e m a f v) (p : Address) :
    stack (cenvA e v) p ↔ (e.cpu.regs.get .rsp).toNat - 112 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 104 := by
  have r := h.room; have := h.big
  have hr : ((cenvA e v).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 112 := by
    rw [h.cenvA_rsp c, toNat_ofNat_lt (by omega)]
  have hb : (cenvA e v).bound = 8 := rfl
  rw [stack_iff_gen (cenvA e v) (by rw [hr, hb]; omega) (by rw [hr]; omega), hr, hb]
  constructor
  · intro q; exact ⟨by omega, by omega⟩
  · intro q; exact ⟨by omega, by omega⟩

theorem cstackA_sub {f v : Cpu} (c : AtA e m a f v) (p : Address) (hp : stack (cenvA e v) p) : stack e p := by
  rw [h.cstackA_iff c] at hp
  exact h.stack_frame p (by omega) (by omega)

/-- The descriptor bytes are not writable. -/
theorem desc_not_writable (p : Val) (hp : Within a.desc (descriptorAt m a.desc).size p) : ¬writable m a p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨wd, _, _, _⟩, ⟨od, _, _, _⟩, ⟨ld, _, _, _⟩, _, _, _, _, _, _, _, dsha, _⟩ :=
    id h.entry
  intro w
  unfold Within at hp
  rcases w with w | w | w | w
  · unfold Within at w; unfold Apart at od; omega
  · unfold Within at w; unfold Apart at wd; omega
  · unfold walkBytes Within at w; unfold Apart levelSize at ld; omega
  · have dsha' : Apart a.desc (descriptorAt m a.desc).size (ctxSha m a.ctx) 88 := dsha
    unfold shaInput Within at w; unfold Apart at dsha'; omega

theorem active_admissible {f v : Cpu} (c : AtA e m a f v)
    (incl : ∀ p, Ssz.Contract.ActiveFieldsWord.readable (mcA v) (afArgs m a (xH e)) p → readable m a p)
    (inclW : ∀ p, Ssz.Contract.ActiveFieldsWord.writable (mcA v) (afArgs m a (xH e)) p → Within (xH e) 32 p) :
    ssz_active_fields_word.machine.admissible (cenvA e v) (mcA v) (afArgs m a (xH e)) := by
  have r := h.room
  have := h.big
  have st := h.callA_step_eq c
  have code_same : ∀ p, code e.link p → (X86.step callA v).mem.read p = e.cpu.mem.read p := by
    intro p hc
    have ns : ¬stack e p := fun st' => (h.adm.stackApart p st').1 hc
    exact (h.mcA_off c p ns).trans (c.after.keep p ns (fun w => h.adm.dataApart p w hc) |>.trans
      (h.adm.memory p).symm)
  have x_stack : ∀ p, Within (xH e) 32 p → stack e p := by
    intro p hp; unfold Within xH at hp; exact h.stack_frame p (by omega) (by omega)
  have x_not : ∀ p, Within (xH e) 32 p → ¬stack (cenvA e v) p := by
    intro p hp hs; rw [h.cstackA_iff c] at hs; unfold Within xH at hp; omega
  have of := h.outFits
  have cf := h.ctxFits
  refine ⟨{
    valid := h.adm.valid
    loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
    live := by show (X86.step callA v).ms = none; rw [st]; exact c.live
    pc := by show (X86.step callA v).rip = _; rw [st]; rfl
    memory := fun _ => rfl
    argCount := by simp [ssz_active_fields_word.args]
    argFit := by
      intro x hx
      simp only [ssz_active_fields_word.args, afArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · omega
      · exact ssz_child_level.u64_lt m (a.level + 16)
      · unfold xH; omega
    argValues := by
      intro i hi
      have g (q : GPR) (hq : q ≠ .rsp) : (cenvA e v).cpu.regs.get q = v.regs.get q := by
        show (X86.step callA v).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
      have hl : (ssz_active_fields_word.args (afArgs m a (xH e))).length = 3 := rfl
      rw [hl] at hi
      match i, hi with
      | 0, _ => show (cenvA e v).cpu.regs.get .rdi = nv a.ctx; rw [g _ (by decide), c.rdi]
      | 1, _ => show (cenvA e v).cpu.regs.get .rsi = nv (L m a).a; rw [g _ (by decide), c.rsi]
      | 2, _ => show (cenvA e v).cpu.regs.get .rdx = nv (xH e); rw [g _ (by decide), c.rdx]
    direction := by show (X86.step callA v).flags.df = false; rw [st]; exact c.df
    aligned := by rw [h.cenvA_rsp c, toNat_ofNat_lt (by omega)]; have := h.aligned; omega
    stackFits := by rw [h.cenvA_rsp c, toNat_ofNat_lt (by omega)]; show 8 ≤ _ ∧ _; omega
    returnCanonical := by
      show canonical ((X86.step callA v).mem.readSize .q ((X86.step callA v).regs.get .rsp)) = true
      rw [st]; simp only [Regs.get_set_same]; rw [load_store]
      exact pcOf_canonical lr member e.link h.adm.valid _ (by rw [size_eq]; decide)
    stackApart := by
      intro p hp
      have cs' := h.cstackA_sub c p hp
      exact ⟨(h.adm.stackApart p cs').1, fun rd => h.readable_not_stack (incl p rd) cs', fun wr => x_not p (inclW p wr) hp⟩
    dataApart := fun p wr hc => (h.adm.stackApart p (x_stack p (inclW p wr))).1 hc
    codePerm := h.adm.codePerm
    stackPerm := fun p hp => h.adm.stackPerm p (h.cstackA_sub c p hp)
    readPerm := fun p rd => h.adm.readPerm p (incl p rd)
    writePerm := fun p wr => h.adm.stackPerm p (x_stack p (inclW p wr)) }, rfl⟩

theorem active_run {f v : Cpu} (c : AtA e m a f v) (hm2 : (L m a).mixin = 2) :
    ∃ tr f' k, k ≤ afSteps ∧ RPiece e m a N v f' tr (1 + k) ∧ AfterA e m a f f' := by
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
  refine ⟨(v.rip, callA) :: trace, f', trace.length, stepsle, ⟨full, by simp [Nat.add_comm], bal, ?dep, ?safe, ?calls⟩,
    ?after⟩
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
