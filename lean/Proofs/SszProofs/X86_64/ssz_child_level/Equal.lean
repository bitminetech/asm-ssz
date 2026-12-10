import SszProofs.X86_64.ssz_child_level.Final
import SszProofs.X86_64.ssz_child_level.Pos
import SszProofs.X86_64.ssz_child_level.Gap

/-! `Ssz.X86_64.ssz_child_level.equal`: every admissible entry that meets the contract runs to
its `ret` and meets every guarantee, and the call returns under the ABI. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The instruction bound: 13 to the dispatch, at most 25 + 5 × index + 9 × record count on a mode
path, 3 to the call, the call and at most 64 callee instructions, 8 to the `ret`, and the `ret`. -/
def stepBound (m : Bytes) (a : Args) : Nat := 120 + 5 * idx m a + 9 * u64At m ((L m a).a + 8)

theorem setup_of {e : Env} {m : Bytes} {a : Args} (entry : spec.entry m a) (adm : machine.admissible e m a) :
    Setup e m a := ⟨entry, adm.1, adm.2⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem mode_cases : (L m a).mode = modeFixed ∨ (L m a).mode = modeVariable ∨ (L m a).mode = modeFields ∨
    (L m a).mode = modePositions := by
  by_cases hp : (L m a).mode = modePositions
  · exact Or.inr (Or.inr (Or.inr hp))
  obtain ⟨hs, hw⟩ := h.hL
  have same : (L m a).mode = (valueLevel (D m a) m a.node a.slot).mode := by
    rcases hw with e1 | ⟨_, _, _, e1⟩ <;> rw [e1]
  have hmW : (valueLevel (D m a) m a.node a.slot).mode ≠ modePacked := by rw [← same]; exact h.hmode
  have hmP : (valueLevel (D m a) m a.node a.slot).mode ≠ modePositions := by rw [← same]; exact hp
  obtain ⟨n, _, sh⟩ := ChildShape.level_shape (D m a) m h.allValid a.node a.slot hs hmW hmP
  rw [same]
  rcases sh with ⟨_, hf, _⟩ | ⟨_, hf, _⟩
  · exact Or.inr (Or.inr (Or.inl hf))
  · rcases hf with c | c
    · exact Or.inl c
    · exact Or.inr (Or.inl c)

/-- The whole run up to the `ret`, at a leaf that is not a gap. -/
theorem to_ret (hg : childGap (D m a) (L m a) (idx m a) = false) :
    ∃ tr W f n, Piece e m a e.cpu W tr n ∧ n ≤ 114 + 5 * idx m a + 9 * u64At m ((L m a).a + 8) ∧ After e m a f ∧
    W.ms = none ∧ W.rip = pcAt e.link 0x131 ∧ W.regs.get .rsp = e.cpu.regs.get .rsp ∧
    (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧ W.regs.get .rax = 0 ∧ W.mem = f.mem := by
  obtain ⟨tr0, u0, p0, hd, mem0, pc0, rax0, ne0⟩ := h.head
  have ready : ∃ n tr u, n ≤ 25 + 5 * idx m a + 9 * u64At m ((L m a).a + 8) ∧ Piece e m a u0 u tr n ∧ Ready e m a u := by
    rcases h.mode_cases with hm | hm | hm | hm
    · obtain ⟨tr, u, p, r⟩ := h.fixed hm hd mem0 pc0 ne0
      exact ⟨9, tr, u, by omega, p, r⟩
    · obtain ⟨n, tr, u, hn, p, r⟩ := h.variableMode hm hd mem0 pc0 rax0 ne0
      exact ⟨n, tr, u, by omega, p, r⟩
    · obtain ⟨tr, u, p, r⟩ := h.fields hm hd mem0 pc0 rax0 ne0
      exact ⟨19, tr, u, by omega, p, r⟩
    · obtain ⟨n', rr, k, tr, u, hn', hlen, hr, hp, hb, hk, p, rd⟩ := h.positions hm hg hd mem0 pc0 rax0 ne0
      exact ⟨k, tr, u, by omega, p.piece, rd⟩
  obtain ⟨n1, tr1, u1, hn1, p1, r1⟩ := ready
  obtain ⟨tr2, s, p2, c⟩ := h.to_call r1
  obtain ⟨tr3, f, k, hk, p3, hf⟩ := h.call_run s c
  obtain ⟨tr4, W, p4, lW, pW, rW, sW, aW, mW⟩ := h.post hf
  exact ⟨_, W, f, _, ((p0.append p1).append p2).append p3 |>.append p4, by omega, hf, lW, pW, rW, sW, aW, mW⟩

/-- The whole run up to the `ret`, at a gap. -/
theorem to_ret_gap (hg : childGap (D m a) (L m a) (idx m a) = true) :
    ∃ tr W n, Piece e m a e.cpu W tr n ∧ n ≤ 38 + 9 * u64At m ((L m a).a + 8) ∧
    W.ms = none ∧ W.rip = pcAt e.link 0x131 ∧ W.regs.get .rsp = e.cpu.regs.get .rsp ∧
    (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧ W.regs.get .rax = nv Status.PATH_INTO_GAP ∧
    W.mem = M1 e := by
  obtain ⟨tr0, u0, p0, hd, mem0, pc0, rax0, ne0⟩ := h.head
  have hm : (L m a).mode = modePositions := by
    by_contra hn
    have := MerkleBase.childGap_of_ne (D m a) (L m a) (idx m a) hn
    rw [this] at hg; exact absurd hg (by decide)
  obtain ⟨n', hn', hlen, hb, k, tr, W, hk, p, lW, pW, rW, sW, aW, mW⟩ := h.gapRun hm hg hd mem0 pc0 rax0 ne0
  exact ⟨_, W, _, p0.append p.piece, by omega, lW, pW, rW, sW, aW, mW⟩

/-- The end of every run: from a piece to the `ret`, the run, its return and its trace facts. -/
theorem finish {tr : List (Val × Instr)} {W : Cpu} {n : Nat} (P : Piece e m a e.cpu W tr n)
    (lW : W.ms = none) (pW : W.rip = pcAt e.link 0x131) (rW : W.regs.get .rsp = e.cpu.regs.get .rsp)
    (sW : ∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g)
    (sv : Saved e W.mem) (tx : TextLoaded e.link W.mem) :
    ∃ fin T, Ssz.X86_64.Run e.link e.cpu T fin ∧ closes 0 T = true ∧ Returned e fin ∧
      (project e fin T).status = (W.regs.get .rax).toNat ∧ (project e fin T).after = W.mem.read ∧
      (∀ p ∈ (project e fin T).writes, spec.writable m a p) ∧
      (∀ p ∈ (project e fin T).reads, spec.readable m a p ∨ spec.writable m a p) ∧
      (∀ c ∈ (project e fin T).calls, c ∈ spec.callees) ∧ (project e fin T).stack ≤ 104 ∧
      (project e fin T).steps = n + 1 := by
  have room := h.room
  have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [rW, h.return_read sv]
  have stR : X86.step retI W = _ := ret_step W lW 1 (by rw [ra]; exact h.adm.returnCanonical)
  have run : Ssz.X86_64.Run e.link e.cpu (tr ++ [(W.rip, retI)]) (X86.step retI W) :=
    P.run.append (one_run e.link 0x131 retI l305 W pW lW tx)
  have cl : closes 0 (tr ++ [(W.rip, retI)]) = true := by rw [P.closes 0 _]; rfl
  have finmem : (X86.step retI W).mem = W.mem := by rw [stR]
  have finrax : (X86.step retI W).regs.get .rax = W.regs.get .rax := by
    rw [stR]; simp [Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ GPR.rax by decide)]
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
  refine ⟨fin, T, run, cl, finret, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (fin.regs.get .rax).toNat = _; rw [finrax]
  · show fin.mem.read = _; rw [finmem]
  · intro p hp
    replace hp : p ∈ dataBytes e true (observe e.cpu (T.map Prod.snd)) := hp
    rw [obs, dataBytes_append e true _ [(W, retI)]] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have := P.safe true p hp; simp only [Allowed, if_true] at this; exact this
    · exact absurd hp (ret_none true p)
  · intro p hp
    replace hp : p ∈ dataBytes e false (observe e.cpu (T.map Prod.snd)) := hp
    rw [obs, dataBytes_append e false _ [(W, retI)]] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have := P.safe false p hp; simp only [Allowed, Bool.false_eq_true, if_false] at this; exact this
    · exact absurd hp (ret_none false p)
  · intro c hc
    replace hc : c ∈ Machine.calls e.link (observe e.cpu (T.map Prod.snd)) := hc
    rw [obs, calls_append] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [P.calls c hc]; simp [spec]
    · simp [Machine.calls, callName, retI] at hc
  · show stackUse e (observe e.cpu (T.map Prod.snd)) ≤ 104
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
  · show T.length = n + 1
    rw [← hT, List.length_append, P.len]; rfl

end Setup

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a entry adm
  have h := setup_of entry adm
  have room := h.room
  have K0 : Keep0 e (M1 e) := h.keep0_M1
  have memeq : ∀ p, e.cpu.mem.read p = m p := h.adm.memory
  have key : ∀ (fin : Cpu) (T : List (Val × Instr)), Ssz.X86_64.Run e.link e.cpu T fin → closes 0 T = true →
      Returned e fin → spec.Guarantees .x86_64 stepBound (machine.stack e) m a (project e fin T) →
      (∃ f run, machine.exec e f run) ∧
        ∀ f run, machine.exec e f run → spec.Guarantees .x86_64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
    intro fin T run cl finret G
    refine ⟨⟨fin, _, ⟨T, run, cl, rfl⟩⟩, fun f' run' ex => ?_⟩
    obtain ⟨T', run'', cl', hr⟩ := ex
    obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
    subst hr
    exact ⟨G, finret⟩
  have below := LevelBounds.child_level_below m a entry
  by_cases hg : childGap (D m a) (L m a) (idx m a) = true
  · obtain ⟨tr, W, n, P, hn, lW, pW, rW, sW, aW, mW⟩ := h.to_ret_gap hg
    have sv : Saved e W.mem := by rw [mW]; exact h.saved_M1
    have tx : TextLoaded e.link W.mem := by rw [mW]; exact h.keep_text (keep_of0 K0)
    obtain ⟨fin, T, run, cl, finret, hst, haft, hwr, hrd, hca, hsk, hsp⟩ := h.finish P lW pW rW sW sv tx
    have hw := ChildSlot.childLevel_gap (D m a) m (L m a) (idx m a) hg
    refine key fin T run cl finret ⟨?_, hwr, hrd, ?_, ?_, hca, hsk, ?_⟩
    · show result m a (project e fin T).status (project e fin T).after
      rw [hst, haft, aW, mW]
      unfold result
      dsimp only
      have wI : u64At (M1 e).read (a.level + 64) = (L m a).walkI := by
        rw [h.walk_keep0 K0 64 (by omega)]; rfl
      have wV : u64At (M1 e).read (a.level + 72) = (L m a).walkV := by
        rw [h.walk_keep0 K0 72 (by omega)]; rfl
      refine ⟨fun _ => ⟨?_, ?_, ⟨below.2.1, ?_⟩, ⟨below.2.2, ?_⟩⟩, fun hf => absurd hg (by rw [hf]; decide)⟩
      · rw [toNat_ofNat_lt (by decide)]
      · intro p hp
        rw [K0 p (h.writable_not_stack (Or.inl hp)), memeq]
      · rw [hw]; exact wI
      · rw [hw]; exact wV
    · intro p nw ns
      rw [haft, mW, K0 p ns, memeq]
    · intro _ p hp
      rw [haft, mW, K0 p (h.level_not_stack p hp), memeq]
    · rw [hsp]; unfold stepBound; omega
  · have hg' : childGap (D m a) (L m a) (idx m a) = false := by simpa using hg
    obtain ⟨tr, W, f, n, P, hn, hf, lW, pW, rW, sW, aW, mW⟩ := h.to_ret hg'
    have tx : TextLoaded e.link W.mem := by rw [mW]; exact hf.text
    have sv : Saved e W.mem := by rw [mW]; exact hf.saved
    obtain ⟨fin, T, run, cl, finret, hst, haft, hwr, hrd, hca, hsk, hsp⟩ := h.finish P lW pW rW sW sv tx
    have hst0 : (project e fin T).status = 0 := by rw [hst, aW]; rfl
    refine key fin T run cl finret ⟨?_, hwr, hrd, ?_, fun hs => absurd hst0 hs, hca, hsk, ?_⟩
    · show result m a (project e fin T).status (project e fin T).after
      rw [hst0, haft, mW]
      unfold result
      dsimp only
      refine ⟨fun hg'' => absurd hg'' hg, fun _ => ⟨rfl, hf.hold, ⟨below.2.1, ?_⟩, ⟨below.2.2, ?_⟩⟩⟩
      · have w := hf.walkI
        unfold cw at w
        exact w
      · have w := hf.walkV
        unfold cw at w
        exact w
    · intro p nw ns
      rw [haft, mW]
      exact hf.keep p ns (fun w => nw (Or.inr w)) (fun w => nw (Or.inl w))
    · rw [hsp]; unfold stepBound; omega

end Ssz.X86_64.ssz_child_level
