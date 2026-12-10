import SszProofs.X86_64.ssz_build_proof.Run

/-! `ssz_build_proof` on x86-64: the whole run, its guarantees, and `equal`.

`to_ret`: from the entry to the `ret` (offset 1308): `to99` and LEAVE. `core`: one finished
run from an admissible entry of `machine` with the eight `Guarantees` fields and the return
ABI. `equal`: the contract statement on `machine` (`Aligned.alignedMachine`: the shared
x86-64 machine with an 8 byte aligned load address). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The whole run up to the `ret`. -/
theorem to_ret :
    ∃ tr W n, BPiece e m a e.cpu W tr n ∧ n + 1 ≤ stepBound m a ∧
      W.ms = none ∧ W.rip = pcAt e.link 1308 ∧ W.flags.df = false ∧ W.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧ Saved e W.mem ∧
      (∀ p, ¬stack e p → ¬writable m a p → W.mem.read p = m p) ∧
      result m a (W.regs.get .rax).toNat W.mem.read := by
  obtain ⟨t1, g, n1, p1, n1le, fg⟩ := h.to99
  obtain ⟨t2, W, p2, l, rp, d, sp, sv, ax, mm⟩ := h.post fg.frm
  refine ⟨_, W, _, p1.append p2, by unfold stepBound; omega, l, rp, d, sp, sv, by rw [mm]; exact fg.frm.saved,
    ?_, ?_⟩
  · intro p ns nw; rw [mm]; exact fg.keep p ns nw
  · rw [ax, mm]; exact fg.res

end Setup

/-- One finished run with the guarantees and the return ABI from an admissible entry of
`machine`. -/
theorem core (e : Env) (m : Bytes) (a : Args) (ent : spec.entry m a) (adm : machine.admissible e m a) :
    ∃ fin T', Ssz.X86_64.Run e.link e.cpu T' fin ∧ closes 0 T' = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e fin T') ∧ Returned e fin := by
  obtain ⟨⟨A, hb⟩, al⟩ := adm
  have h : Setup e m a := ⟨ent, A, hb, al⟩
  obtain ⟨tr, W, n, P, hn, lW, pW, dW, rW, sW, svW, kW, resW⟩ := h.to_ret
  have room := h.room
  have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [rW, h.return_read svW]
  have stR : X86.step retI W = _ := ret_step W lW 1 (by rw [ra]; exact h.adm.returnCanonical)
  have tW : TextLoaded e.link W.mem := h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    have ns : ¬stack e p := fun st => (h.adm.stackApart p st).1 c
    exact (kW p ns (fun w => h.adm.dataApart p w c)).trans (h.adm.memory p).symm)
  have run : Ssz.X86_64.Run e.link e.cpu (tr ++ [(W.rip, retI)]) (X86.step retI W) :=
    P.run.append (one_run bp member e.link 1308 retI l_retI W pW lW tW)
  have cl : closes 0 (tr ++ [(W.rip, retI)]) = true := by rw [P.closes 0 _]; rfl
  have finmem : (X86.step retI W).mem = W.mem := by rw [stR]
  have finrax : (X86.step retI W).regs.get .rax = W.regs.get .rax := by
    rw [stR]; simp [Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ GPR.rax by decide)]
  have finret : Returned e (X86.step retI W) := by
    refine ⟨by rw [stR]; exact ra, by rw [stR]; simp [rW], fun g hg => ?_, by rw [stR]; exact dW⟩
    have : g ≠ .rsp := by intro c; subst c; simp [calleeSaved] at hg
    rw [stR]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm this)]; exact sW g hg
  generalize X86.step retI W = fin at run finmem finrax finret
  generalize hT' : tr ++ [(W.rip, retI)] = T' at run cl
  have obs : observe e.cpu (T'.map Prod.snd) = observe e.cpu (tr.map Prod.snd) ++ [(W, retI)] := by
    rw [← hT', List.map_append, observe_append, Run.final P.run]; rfl
  have retAcc : accessList [(W, retI)] = [⟨false, W.regs.get .rsp, 8⟩] := by
    simp [accessList, retI, accessOf_ret]
  have ret_none : ∀ w p, p ∉ dataBytes e w [(W, retI)] := by
    intro w p hp
    obtain ⟨⟨acc, ha, _, j, hj, rfl⟩, ns, _⟩ := mem_dataBytes hp
    rw [retAcc] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    simp only at ns hj
    apply ns
    rw [rW, show e.cpu.regs.get .rsp = nv (e.cpu.regs.get .rsp).toNat by simp, nv_add, toNat_ofNat_lt (by omega)]
    apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega
  refine ⟨fin, T', run, cl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, finret⟩
  · show result m a (fin.regs.get .rax).toNat fin.mem.read
    rw [finrax, finmem]; exact resW
  · intro p hp
    rw [show (project e fin T').writes = dataBytes e true (observe e.cpu (T'.map Prod.snd)) from rfl, obs,
      dataBytes_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have := P.safe true p hp; simp only [Allowed, if_true] at this; exact this
    · exact absurd hp (ret_none true p)
  · intro p hp
    rw [show (project e fin T').reads = dataBytes e false (observe e.cpu (T'.map Prod.snd)) from rfl, obs,
      dataBytes_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have nc := (mem_dataBytes hp).2.2
      have := P.safe false p hp; simp only [Allowed, Bool.false_eq_true, if_false] at this
      rcases this with q | q | q
      · exact Or.inl q
      · exact Or.inr q
      · exact absurd q (by simpa using nc)
    · exact absurd hp (ret_none false p)
  · intro p nw ns
    show fin.mem.read p = m p
    rw [finmem]; exact kW p ns nw
  · intro _ p hp; exact absurd hp id
  · intro c hc
    rw [show (project e fin T').calls = Machine.calls e.link (observe e.cpu (T'.map Prod.snd)) from rfl, obs,
      calls_append] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact P.calls c hc
    · simp [Machine.calls, callName, retI] at hc
  · show stackUse e (observe e.cpu (T'.map Prod.snd)) ≤ 5792
    apply stackUse_le
    intro x hx
    rw [obs] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact P.depth x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      simp only
      rw [rW, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 by bv_omega]
      show (8 : Val).toNat ≤ 5792; decide
  · show T'.length ≤ stepBound m a
    rw [← hT', List.length_append, P.len]; simp only [List.length_singleton]; exact hn

/-- **`ssz_build_proof` meets its contract on x86-64** on `machine`: the shared x86-64
machine with an 8 byte aligned load address (`Aligned.alignedMachine`). -/
theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨fin, T', run, cl, G, R⟩ := core e m a ent adm
  refine ⟨⟨fin, _, T', run, cl, rfl⟩, fun f' run' ex => ?_⟩
  obtain ⟨T'', run'', cl', hr⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
  subst hr
  exact ⟨G, R⟩

end Ssz.X86_64.ssz_build_proof
