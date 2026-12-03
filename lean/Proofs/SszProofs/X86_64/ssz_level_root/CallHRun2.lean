import SszProofs.X86_64.ssz_level_root.CallHRun
import SszProofs.X86_64.ssz_hash_pair.Equal

/-! The admissible entry of `ssz_hash_pair` at offset 0x7b (stack region `[R - 680, R - 104)`)
and the run of the call through `LocalCall.call` with `ssz_hash_pair.equal`. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.LevelRootCall Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem iffH (R P : Nat) (h : 688 ≤ R + 8) :
    (R - 112 + 8 - 576 ≤ P ∧ P < R - 112 + 8) ↔ (R - 680 ≤ P ∧ P < R - 104) := by
  constructor
  · intro q; exact ⟨by omega, by omega⟩
  · intro q; exact ⟨by omega, by omega⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem cenvH_rsp {f v : Cpu} (c : AtH e m a f v) :
    (cenvH e v).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 112) := by
  show (X86.step callH v).regs.get .rsp = _
  rw [h.callH_step_eq c]; simp

theorem cstackH_iff {f v : Cpu} (c : AtH e m a f v) (p : Address) :
    stack (cenvH e v) p ↔ (e.cpu.regs.get .rsp).toNat - 680 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 104 := by
  have r := h.room; have := h.big
  have hr : ((cenvH e v).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 112 := by
    rw [h.cenvH_rsp c, toNat_ofNat_lt (by omega)]
  have hb : (cenvH e v).bound = 576 := rfl
  rw [stack_iff_gen (cenvH e v) (by rw [hr, hb]; omega) (by rw [hr]; omega), hr, hb]
  exact iffH _ _ (by omega)

theorem cstackH_sub {f v : Cpu} (c : AtH e m a f v) (p : Address) (hp : stack (cenvH e v) p) : stack e p := by
  rw [h.cstackH_iff c] at hp
  exact h.stack_frame p (by omega) (by omega)

theorem hash_admissible {f v : Cpu} (c : AtH e m a f v)
    (incl : ∀ p, Ssz.Contract.HashPair.readable (mcH v) (hpArgs a (xH e)) p →
      readable m a p ∨ writable m a p ∨ Within (xH e) 32 p)
    (inclW : ∀ p, Ssz.Contract.HashPair.writable (mcH v) (hpArgs a (xH e)) p → writable m a p) :
    ssz_hash_pair.machine.admissible (cenvH e v) (mcH v) (hpArgs a (xH e)) := by
  have r := h.room
  have := h.big
  have st := h.callH_step_eq c
  have code_same : ∀ p, code e.link p → (X86.step callH v).mem.read p = e.cpu.mem.read p := by
    intro p hc
    have ns : ¬stack e p := fun st' => (h.adm.stackApart p st').1 hc
    exact (h.mcH_off c p ns).trans (c.after.keep p ns (fun w => h.adm.dataApart p w hc) |>.trans
      (h.adm.memory p).symm)
  have x_stack : ∀ p, Within (xH e) 32 p → stack e p := by
    intro p hp; unfold Within xH at hp; exact h.stack_frame p (by omega) (by omega)
  have x_not : ∀ p, Within (xH e) 32 p → ¬stack (cenvH e v) p := by
    intro p hp hs; rw [h.cstackH_iff c] at hs; unfold Within xH at hp; omega
  have of := h.outFits
  have cf := h.ctxFits
  refine ⟨{
    valid := h.adm.valid
    loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
    live := by show (X86.step callH v).ms = none; rw [st]; exact c.live
    pc := by show (X86.step callH v).rip = _; rw [st]; rfl
    memory := fun _ => rfl
    argCount := by simp [ssz_hash_pair.args]
    argFit := by
      intro x hx
      simp only [ssz_hash_pair.args, hpArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> first | omega | (unfold xH; omega)
    argValues := by
      intro i hi
      have g (q : GPR) (hq : q ≠ .rsp) : (cenvH e v).cpu.regs.get q = v.regs.get q := by
        show (X86.step callH v).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
      match i, hi with
      | 0, _ => show (cenvH e v).cpu.regs.get .rdi = nv a.ctx; rw [g _ (by decide), c.rdi]
      | 1, _ => show (cenvH e v).cpu.regs.get .rsi = nv a.out; rw [g _ (by decide), c.rsi]
      | 2, _ => show (cenvH e v).cpu.regs.get .rdx = nv (xH e); rw [g _ (by decide), c.rdx]
      | 3, _ => show (cenvH e v).cpu.regs.get .rcx = nv a.out; rw [g _ (by decide), c.rcx]
    direction := by show (X86.step callH v).flags.df = false; rw [st]; exact c.df
    aligned := by rw [h.cenvH_rsp c, toNat_ofNat_lt (by omega)]; have := h.aligned; omega
    stackFits := by rw [h.cenvH_rsp c, toNat_ofNat_lt (by omega)]; show 576 ≤ _ ∧ _; omega
    returnCanonical := by
      show canonical ((X86.step callH v).mem.readSize .q ((X86.step callH v).regs.get .rsp)) = true
      rw [st]; simp only [Regs.get_set_same]; rw [load_store]
      exact pcOf_canonical lr member e.link h.adm.valid _ (by rw [size_eq]; decide)
    stackApart := by
      intro p hp
      have cs' := h.cstackH_sub c p hp
      refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => h.writable_not_stack (inclW p wr) cs'⟩
      rcases incl p rd with r1 | r1 | r1
      · exact h.readable_not_stack r1 cs'
      · exact h.writable_not_stack r1 cs'
      · exact x_not p r1 hp
    dataApart := fun p wr hc => h.adm.dataApart p (inclW p wr) hc
    codePerm := h.adm.codePerm
    stackPerm := fun p hp => h.adm.stackPerm p (h.cstackH_sub c p hp)
    readPerm := by
      intro p rd
      rcases incl p rd with r1 | r1 | r1
      · exact h.adm.readPerm p r1
      · exact (h.adm.writePerm p r1).1
      · exact (h.adm.stackPerm p (x_stack p r1)).1
    writePerm := fun p hp => h.adm.writePerm p (inclW p hp) }, rfl⟩

theorem hash_run {f v : Cpu} (c : AtH e m a f v) (ctxApart : Apart a.ctx 64 (ctxSha m a.ctx) 88)
    (hmix : (L m a).mixin ≠ 0) :
    ∃ tr f' k, k ≤ 38 + Crypto.X86_64.callSteps 64 ∧ RPiece e m a N v f' tr (1 + k) ∧ AfterH e m a f' := by
  have r := h.room
  have := h.big
  have lf := h.levelFits
  have st := h.callH_step_eq c
  obtain ⟨ent, res, incl, inclW⟩ := hashPair_call h.entry (h.mix_setup c ctxApart) hmix
  have adm := h.hash_admissible c incl inclW
  have eq := (LocalCall.equal_iff _ _ _ _).mp ssz_hash_pair.equal _ _ ent
  have text0 : TextLoaded e.link v.mem := by rw [c.mem]; exact (c.after.text.frame (fun p hp => by
    have ns : ¬stack e p := fun st' => (h.adm.stackApart p st').1 (Or.inl hp)
    have := (h.stack_iff p).not.mp ns
    unfold mixMem
    rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]))
  have fetched := fetch_listed lr member e.link 0x7b callH l_callH v c.rip c.live text0
  have ra : (cenvH e v).cpu.mem.readSize .q ((cenvH e v).cpu.regs.get .rsp) = pcAt e.link 0x80 := by
    show (X86.step callH v).mem.readSize .q ((X86.step callH v).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvH e v).cpu.mem.readSize .q ((cenvH e v).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ j, fetchLinked e.link t = some j → Crypto.X86_64.isReturn j = false := by
    intro t tr tt j fj
    have f2 := fetch_listed lr member e.link 0x80 zeroD l_zero {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; rfl
  obtain ⟨trace, f', run, full, bal, rn, hcl, hr, ex, G, R, fl, ft⟩ :=
    LocalCall.call eq c.live fetched rfl (cenvH e v) rfl rfl adm notRet
  have dff : f'.flags.df = false := R.2.2.2
  have stepsle : trace.length ≤ 38 + Crypto.X86_64.callSteps 64 := by
    have := G.steps; rw [hr] at this; exact this
  have after_eq : ∀ p, ¬Ssz.Contract.HashPair.writable (mcH v) (hpArgs a (xH e)) p → ¬stack (cenvH e v) p →
      f'.mem.read p = mcH v p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hr] at this; exact this
  have cs_ns : ∀ p, ¬stack e p → ¬stack (cenvH e v) p := fun p n c' => n (h.cstackH_sub c p c')
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; omega
  have rsp112 : e.cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 112) + 112 := by
    rw [← h.rsp_sub 112 (by omega)]; bv_omega
  refine ⟨(v.rip, callH) :: trace, f', trace.length, stepsle, ⟨full, by simp [Nat.add_comm], bal, ?dep, ?safe, ?calls⟩,
    ?after⟩
  case dep =>
    intro x hx
    simp only [List.map_cons, observe, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [c.rsp]; exact dsp
    · have l := LocalCall.le_stackUse (cenvH e v) (observe (cenvH e v).cpu (trace.map Prod.snd)) x hx
      have gs := G.stack; rw [hr] at gs
      have z : ((cenvH e v).cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 576 := Nat.le_trans l gs
      rw [h.cenvH_rsp c] at z
      rw [rsp112, show nv ((e.cpu.regs.get .rsp).toNat - 112) + 112 + 8 - x.1.regs.get .rsp =
        (nv ((e.cpu.regs.get .rsp).toNat - 112) + 8 - x.1.regs.get .rsp) + 112 by bv_omega, BitVec.toNat_add]
      rw [show (112 : Val).toNat = 112 from rfl]; exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  case safe =>
    intro w p hp
    have obs : observe v (((v.rip, callH) :: trace).map Prod.snd) =
        [(v, callH)] ++ observe (X86.step callH v) (trace.map Prod.snd) := rfl
    rw [obs, dataBytes_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨⟨acc, ha, _, j, hj, rfl⟩, ns, _⟩ := mem_dataBytes hp
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, callH, accessOf_call,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      simp only at ns hj
      have hs : stack e (v.regs.get .rsp - 8 + BitVec.ofNat 64 j) := by
        rw [c.rsp, show SP e - 8 = e.cpu.regs.get .rsp - 112 by unfold SP; rw [← h.rsp_sub 104 (by omega)]; bv_omega]
        exact h.stack_sub 112 (by decide) j hj
      exact absurd hs ns
    · obtain ⟨⟨acc, ha, hw, j, hj, rfl⟩, ns, nc⟩ := mem_dataBytes hp
      rcases LocalCall.byte_cases (cenvH e v) w _ acc ha hw j hj with s1 | s1 | s1
      · exact absurd (h.cstackH_sub c _ s1) ns
      · exact absurd s1 nc
      · cases w <;> simp only [Allowed, if_true, Bool.false_eq_true, if_false]
        · have gr := G.reads _ (by rw [hr]; exact s1)
          rcases gr with rd | wr
          · rcases incl _ rd with r1 | r1 | r1
            · exact Or.inl r1
            · exact Or.inr r1
            · exact absurd (by unfold Within xH at r1; exact h.stack_frame _ (by omega) (by omega)) ns
          · exact Or.inr (inclW _ wr)
        · exact inclW _ (G.writes _ (by rw [hr]; exact s1))
  case calls =>
    intro nm hn
    have obs : observe v (((v.rip, callH) :: trace).map Prod.snd) =
        (v, callH) :: observe (X86.step callH v) (trace.map Prod.snd) := rfl
    rw [obs] at hn
    simp only [Machine.calls, List.filterMap_cons] at hn
    have cn : callName e.link v callH = some "ssz_hash_pair" := by
      simp only [callName, callH]
      rw [c.rip, callH_target, calleeName_hp e.link h.adm.valid]
    rw [cn] at hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl | hn
    · show _ ∈ closure; simp [closure]
    · have gc := G.calls nm (by rw [hr]; exact hn)
      simp only [Ssz.Contract.HashPair.spec, List.mem_cons, List.not_mem_nil, or_false] at gc
      subst gc; show _ ∈ closure; simp [closure]
  case after =>
    have gr := G.result
    rw [hr] at gr
    obtain ⟨s0, hout, hres⟩ := res _ _ gr
    have lvl : levelAt f'.mem.read a.level = levelAt f.mem.read a.level := by
      apply Frame.levelAt_same
      intro i hi
      have w : Within a.level levelSize (addr (a.level + i)) := by
        unfold Within levelSize; rw [toNat_ofNat_lt (by omega)]; omega
      have ns := h.readable_not_stack (Or.inr (Or.inl w))
      obtain ⟨_, _, _, _, _, _, _, _, hol, _, _, ⟨_, _, hsl, _⟩, _⟩ := h.entry
      have nw : ¬Ssz.Contract.HashPair.writable (mcH v) (hpArgs a (xH e)) (addr (a.level + i)) := by
        intro q
        rcases q with q | q
        · simp only [hpArgs] at q
          unfold Within at q; rw [toNat_ofNat_lt (by omega)] at q; unfold Apart levelSize at hol; omega
        · have q' : Within (ctxSha m a.ctx + 24) 64 (addr (a.level + i)) := by
            have := (h.mix_setup c ctxApart).ctxSame
            have hsha : Ssz.Contract.HashPair.sha (mcH v) (hpArgs a (xH e)) = ctxSha m a.ctx :=
              (Frame.ctx_fields_frame (h.mix_setup c ctxApart).ctxSame).2.2.2.2.1
            rw [hsha] at q; exact q
          unfold Within at q'; rw [toNat_ofNat_lt (by omega)] at q'; unfold Apart levelSize at hsl; omega
      rw [after_eq _ nw (cs_ns _ ns), h.mcH_off c _ ns]
    refine ⟨fl, ft, dff, by rw [R.1, ra], ?_, ?_, ?_, ?_⟩
    · rw [R.2.1, h.cenvH_rsp c]; unfold SP; rw [nv_add]
      exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 112 + 8 = _; omega)
    · intro p lo hi
      have ns' : ¬stack (cenvH e v) p := fun cs' => by rw [h.cstackH_iff c] at cs'; omega
      have nw : ¬Ssz.Contract.HashPair.writable (mcH v) (hpArgs a (xH e)) p := fun w =>
        h.writable_not_stack (inclW p w) (h.stack_frame p (by omega) hi)
      rw [after_eq p nw ns', h.mcH_eq c p (by omega)]; exact c.after.saved p lo hi
    · intro p ns nw
      rw [after_eq p (fun w => nw (inclW p w)) (cs_ns p ns), h.mcH_off c p ns]
      exact c.after.keep p ns nw
    · exact hres (by show WalkOf m _ (levelAt f'.mem.read a.level); rw [lvl]; exact c.after.walk)

end Setup

end Ssz.X86_64.ssz_level_root
