import SszProofs.X86_64.ssz_level_root.CallHRun2

/-! `hash_run` of `ssz_level_root` (the `ssz_hash_pair` call) with the callee's trace, its
`Exec`, entry and admissible entry exposed, for the two-run proof. Same proof as
`Setup.hash_run`. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.LevelRootCall Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem hash_run_x {f v : Cpu} (c : AtH e m a f v) (ctxApart : Apart a.ctx 64 (ctxSha m a.ctx) 88)
    (hmix : (L m a).mixin ≠ 0) :
    ∃ trace f', trace.length ≤ 38 + Crypto.X86_64.callSteps 64 ∧ RPiece e m a N v f' ((v.rip, callH) :: trace) (1 + trace.length) ∧
      AfterH e m a f' ∧ Exec (cenvH e v) f' (project (cenvH e v) f' trace) ∧
      Ssz.Contract.HashPair.spec.entry (mcH v) (hpArgs a (xH e)) ∧
      ssz_hash_pair.machine.admissible (cenvH e v) (mcH v) (hpArgs a (xH e)) := by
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
  refine ⟨trace, f', stepsle, ⟨full, by simp [Nat.add_comm], bal, ?dep, ?safe, ?calls⟩,
    ?after, by rw [← hr]; exact ex, ent, adm⟩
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
