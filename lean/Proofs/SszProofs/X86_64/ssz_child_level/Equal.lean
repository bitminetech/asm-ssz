import SszProofs.X86_64.ssz_child_level.Final

/-! `Ssz.X86_64.ssz_child_level.equal`: every admissible entry that meets the contract runs to
its `ret` and meets every guarantee, and the call returns under the ABI. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The instruction bound: 13 to the dispatch, at most 18 + 5 × index on a mode path, 3 to
the call, the call and at most 64 callee instructions, 8 to the `ret`, and the `ret`. -/
def stepBound (m : Bytes) (a : Args) : Nat := 110 + 5 * idx m a

theorem setup_of {e : Env} {m : Bytes} {a : Args} (entry : spec.entry m a) (adm : machine.admissible e m a) :
    Setup e m a := ⟨entry, adm.1, adm.2⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem mode_cases : (L m a).mode = modeFixed ∨ (L m a).mode = modeVariable ∨ (L m a).mode = modeFields := by
  obtain ⟨hs, hw⟩ := h.hL
  have same : (L m a).mode = (valueLevel (D m a) m a.node a.slot).mode := by
    rcases hw with e1 | ⟨_, _, _, e1⟩ <;> rw [e1]
  have hmW : (valueLevel (D m a) m a.node a.slot).mode ≠ modePacked := by rw [← same]; exact h.hmode
  obtain ⟨n, _, sh⟩ := ChildShape.level_shape (D m a) m h.allValid a.node a.slot hs hmW
  rw [same]
  rcases sh with ⟨_, hf, _⟩ | ⟨_, hf, _⟩
  · exact Or.inr (Or.inr hf)
  · rcases hf with c | c
    · exact Or.inl c
    · exact Or.inr (Or.inl c)

/-- The whole run up to the `ret`. -/
theorem to_ret : ∃ tr W f n, Piece e m a e.cpu W tr n ∧ n ≤ 109 + 5 * idx m a ∧ After e m a f ∧
    W.ms = none ∧ W.rip = pcAt e.link 0x131 ∧ W.regs.get .rsp = e.cpu.regs.get .rsp ∧
    (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧ W.regs.get .rax = 0 ∧ W.mem = f.mem := by
  obtain ⟨tr0, u0, p0, hd, mem0, pc0, rax0, ne0⟩ := h.head
  have ready : ∃ n tr u, n ≤ 18 + 5 * idx m a ∧ Piece e m a u0 u tr n ∧ Ready e m a u := by
    rcases h.mode_cases with hm | hm | hm
    · obtain ⟨tr, u, p, r⟩ := h.fixed hm hd mem0 pc0 ne0
      exact ⟨9, tr, u, by omega, p, r⟩
    · exact h.variableMode hm hd mem0 pc0 rax0 ne0
    · obtain ⟨tr, u, p, r⟩ := h.fields hm hd mem0 pc0 rax0 ne0
      exact ⟨17, tr, u, by omega, p, r⟩
  obtain ⟨n1, tr1, u1, hn1, p1, r1⟩ := ready
  obtain ⟨tr2, s, p2, c⟩ := h.to_call r1
  obtain ⟨tr3, f, k, hk, p3, hf⟩ := h.call_run s c
  obtain ⟨tr4, W, p4, lW, pW, rW, sW, aW, mW⟩ := h.post hf
  exact ⟨_, W, f, _, ((p0.append p1).append p2).append p3 |>.append p4, by omega, hf, lW, pW, rW, sW, aW, mW⟩

end Setup

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a entry adm
  have h := setup_of entry adm
  obtain ⟨tr, W, f, n, P, hn, hf, lW, pW, rW, sW, aW, mW⟩ := h.to_ret
  have room := h.room
  have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [rW, mW, h.return_read hf.saved]
  have stR : X86.step retI W = _ := ret_step W lW 1 (by rw [ra]; exact h.adm.returnCanonical)
  have tW : TextLoaded e.link W.mem := by rw [mW]; exact hf.text
  have run : Ssz.X86_64.Run e.link e.cpu (tr ++ [(W.rip, retI)]) (X86.step retI W) :=
    P.run.append (one_run e.link 0x131 retI l305 W pW lW tW)
  have cl : closes 0 (tr ++ [(W.rip, retI)]) = true := by rw [P.closes 0 _]; rfl
  have finmem : (X86.step retI W).mem = f.mem := by rw [stR]; exact mW
  have finrax : (X86.step retI W).regs.get .rax = 0 := by
    rw [stR]; simp [Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ GPR.rax by decide), aW]
  have finret : Returned e (X86.step retI W) := by
    refine ⟨by rw [stR]; exact ra, by rw [stR]; simp [rW], fun g hg => ?_, run.df.trans h.adm.direction⟩
    have : g ≠ .rsp := by intro c; subst c; simp [calleeSaved] at hg
    rw [stR]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm this)]; exact sW g hg
  generalize X86.step retI W = fin at run finmem finrax finret
  generalize hT : tr ++ [(W.rip, retI)] = T at run cl
  have obs : observe e.cpu (T.map Prod.snd) = observe e.cpu (tr.map Prod.snd) ++ [(W, retI)] := by
    rw [← hT, List.map_append, observe_append, Run.final P.run]; rfl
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
    rw [h.stack_iff, rW, BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hlen : T.length ≤ 110 + 5 * idx m a := by rw [← hT, List.length_append, P.len]; simp; omega
  have hst : (project e fin T).status = 0 := by show (fin.regs.get .rax).toNat = 0; rw [finrax]; rfl
  have haft : (project e fin T).after = f.mem.read := by show fin.mem.read = _; rw [finmem]
  have hwr : (project e fin T).writes = dataBytes e true (observe e.cpu (T.map Prod.snd)) := rfl
  have hrd : (project e fin T).reads = dataBytes e false (observe e.cpu (T.map Prod.snd)) := rfl
  have hca : (project e fin T).calls = Machine.calls e.link (observe e.cpu (T.map Prod.snd)) := rfl
  have hsu : (project e fin T).stack = stackUse e (observe e.cpu (T.map Prod.snd)) := rfl
  have hsp : (project e fin T).steps = T.length := rfl
  have G : spec.Guarantees .x86_64 stepBound (machine.stack e) m a (project e fin T) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show result m a (project e fin T).status (project e fin T).after
      rw [hst, haft]
      have below := LevelBounds.child_level_below m a entry
      unfold result
      dsimp only
      refine ⟨rfl, ?_, ⟨below.2.1, ?_⟩, ⟨below.2.2, ?_⟩⟩
      · exact hf.hold
      · have w := hf.walkI
        unfold cw at w
        exact w
      · have w := hf.walkV
        unfold cw at w
        exact w
    · intro p hp
      rw [hwr, obs, dataBytes_append e true _ [(W, retI)]] at hp
      rcases List.mem_append.mp hp with hp | hp
      · have := P.safe true p hp; simp only [Allowed, if_true] at this; exact this
      · exact absurd hp (ret_none true p)
    · intro p hp
      rw [hrd, obs, dataBytes_append e false _ [(W, retI)]] at hp
      rcases List.mem_append.mp hp with hp | hp
      · have := P.safe false p hp; simp only [Allowed, Bool.false_eq_true, if_false] at this; exact this
      · exact absurd hp (ret_none false p)
    · intro p nw ns
      rw [haft]
      exact hf.keep p ns (fun w => nw (Or.inr w)) (fun w => nw (Or.inl w))
    · intro hs; exact absurd hst hs
    · intro c hc
      rw [hca, obs, calls_append] at hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [P.calls c hc]; simp [spec]
      · simp [Machine.calls, callName, retI] at hc
    · rw [hsu]
      apply stackUse_le
      intro x hx
      rw [obs] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact P.depth x hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        simp only
        rw [rW, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 by bv_omega]
        show (8 : Val).toNat ≤ 104; decide
    · rw [hsp]; exact hlen
  refine ⟨⟨fin, _, ⟨T, run, cl, rfl⟩⟩, fun f' run' ex => ?_⟩
  obtain ⟨T', run'', cl', hr⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
  subst hr
  exact ⟨G, finret⟩

end Ssz.X86_64.ssz_child_level
