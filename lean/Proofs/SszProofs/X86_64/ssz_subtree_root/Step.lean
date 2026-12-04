import SszProofs.X86_64.ssz_subtree_root.Fin

/-! `ssz_subtree_root` as one step of the joint induction: from the `EqualAt` of the
`ssz_level_leaf` callee at every call memory that `LeafSetup` allows (`LeafOk`: stack bound at
most `bS - 128`, step bound at most `T`), `ssz_subtree_root` meets `EqualAt` (contract
`withBC`: stack bound `bS`) at its own entry. The `ssz_hash_pair` calls go through
`ssz_hash_pair.equal`. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

/-- The steps up to the `ret` over the leaf count `k` and the leaf call bound `T`. -/
def stepsTo (k T : Nat) : Nat := 73 + k * turnSteps T + 64 * (closeTurn + 2)

/-- The step bound of `ssz_subtree_root` (the `ret` included). -/
def stepsWith (k T : Nat) : Nat := stepsTo k T + 1

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- The main path: from the leaf loop's start to label 90. -/
theorem main_path (T : Nat) (bL sbL : Bytes → Ssz.Contract.LevelLeaf.Args → Nat) (hL : LeafOk m a N T bL sbL)
    {v : Cpu} (cv : Core e m a v) (rv : v.rip = pcAt e.link 0xc7) (bp : v.regs.get .rbp = 0) (wz : WZ m a v.mem) :
    ∃ tr g n, SPiece e m a N v g tr n ∧ n ≤ mm m a * turnSteps T + 2 + 2 + dp m a * (closeTurn + 2) + 2 + 15 ∧
      Exit e g ∧ (∀ p, ¬stack e p → ¬writable m a p → g.mem.read p = m p) ∧ result m a Status.OK g.mem.read := by
  let F0 : Frontier := fun j => rootAt v.mem.read (subtreeSlotAt a.work j)
  let h0 : ByteArray := rootAt v.mem.read (hN m a)
  have s0 : LSt e m a v 0 F0 h0 := ⟨cv, bp, fun j _ => rfl, rfl, wz⟩
  obtain ⟨tr1, v1, n1, p1, hn1, l1, rip1⟩ := h.leaf_loop T bL sbL hL (mm m a) (k := 0) (by omega) s0 rv
  generalize hr : leafLoop (leafF m a) (lo0 m a) (mm m a) 0 F0 h0 = r at l1
  obtain ⟨F1, h1⟩ := r
  obtain ⟨tr2, v2, p2, c2, rip2⟩ := h.close_start l1 rip1
  obtain ⟨tr3, v3, n3, p3, hn3, c3, rip3⟩ := h.close_loop (dp m a) (j := 0) (by omega) c2 rip2
  generalize hc : closeRun F1 (mm m a) (dp m a) 0 false h1 = cr at c3
  obtain ⟨pend, hcF⟩ := cr
  obtain ⟨tr4, g, n4, p4, hn4, ex, cg, wzg, rg⟩ := h.fin_part c3 rip3
  refine ⟨_, g, _, ((p1.append p2).append p3).append p4, by
    show n1 + 2 + n3 + n4 ≤ _; have := hn1; have := hn3; have := hn4; omega, ex, cg.keep, ?_⟩
  apply (Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.result_iff_walk m a _ _ F0 h0).mpr
  refine ⟨rfl, ?_, cg.walk, Ssz.Proofs.Reference.Frame.u64At_same (fun i hi => wzg i hi)⟩
  unfold subtreeWalk
  rw [if_neg (by have := cg.lt; show ¬(cnt m a ≤ lo0 m a); omega), rg]
  dsimp only
  rw [hr]
  dsimp only
  rw [hc]

/-- The whole run up to the `ret`. -/
theorem to_ret (T : Nat) (bL sbL : Bytes → Ssz.Contract.LevelLeaf.Args → Nat) (hL : LeafOk m a N T bL sbL) :
    ∃ tr W n, SPiece e m a N e.cpu W tr n ∧ n ≤ stepsTo (mm m a) T ∧
      W.ms = none ∧ W.rip = pcAt e.link 0x243 ∧ W.flags.df = false ∧ W.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧ W.regs.get .rax = 0 ∧ Saved e W.mem ∧
      (∀ p, ¬stack e p → ¬writable m a p → W.mem.read p = m p) ∧ result m a Status.OK W.mem.read := by
  have d64 := h.depth_le64
  obtain ⟨tr0, u, p0, hu, br⟩ := h.head
  have fin : ∀ {g : Cpu} {n : Nat} {tr : List (Val × Instr)}, SPiece e m a N e.cpu g tr n → Exit e g →
      (∀ p, ¬stack e p → ¬writable m a p → g.mem.read p = m p) → result m a Status.OK g.mem.read →
      ∃ tr W, SPiece e m a N e.cpu W tr (n + 8) ∧
      W.ms = none ∧ W.rip = pcAt e.link 0x243 ∧ W.flags.df = false ∧ W.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧ W.regs.get .rax = 0 ∧ Saved e W.mem ∧
      (∀ p, ¬stack e p → ¬writable m a p → W.mem.read p = m p) ∧ result m a Status.OK W.mem.read := by
    intro g n tr pg ex kp rs
    obtain ⟨tr', W, pw, l, r, d, sp, sv, ax, mm'⟩ := h.post ex
    exact ⟨_, W, pg.append pw, l, r, d, sp, sv, ax, by rw [mm']; exact ex.saved, by rw [mm']; exact kp,
      by rw [mm']; exact rs⟩
  rcases br with ⟨hc, rip⟩ | ⟨hc, rip⟩
  · obtain ⟨tr1, w, n1, p1, hn1, aw⟩ := h.count_part hu rip hc
    obtain ⟨tr2, v, n2, p2, hn2, cv, rv, bp, wz⟩ := h.work_part aw hc
    obtain ⟨tr3, g, n3, p3, hn3, ex, kp, rs⟩ := h.main_path T bL sbL hL cv rv bp wz
    obtain ⟨tr, W, pW, rest⟩ := fin (((p0.append p1).append p2).append p3) ex kp rs
    refine ⟨tr, W, _, pW, ?_, rest⟩
    have : dp m a * (closeTurn + 2) ≤ 64 * (closeTurn + 2) := Nat.mul_le_mul_right _ d64
    unfold stepsTo; omega
  · obtain ⟨tr1, g, p1, ex, kp, rs⟩ := h.zero_path hu rip hc
    obtain ⟨tr, W, pW, rest⟩ := fin (p0.append p1) ex kp rs
    exact ⟨tr, W, _, pW, by unfold stepsTo; omega, rest⟩

end Setup

/-- **The induction step of `ssz_subtree_root`.** -/
theorem step (bS sbS : Bytes → Args → Nat) (m : Bytes) (a : Args) (ent : entry m a) (big : 704 ≤ bS m a)
    (T : Nat) (bL sbL : Bytes → Ssz.Contract.LevelLeaf.Args → Nat) (hL : LeafOk m a (bS m a) T bL sbL)
    (hT : stepsWith (mm m a) T ≤ sbS m a) :
    LocalCall.EqualAt (withBC spec bS) .x86_64 sbS (Sub.machineAt bS) m a := by
  have core : ∀ e, Admissible st (Sub.args a) (readable m a) (writable m a) e m → e.bound = bS m a →
      ∃ fin T', Ssz.X86_64.Run e.link e.cpu T' fin ∧ closes 0 T' = true ∧
        (withBC spec bS).Guarantees .x86_64 sbS (stack e) m a (project e fin T') ∧ Returned e fin := by
    intro e A hb
    have h : Setup e m a (bS m a) := ⟨ent, A, hb, big⟩
    obtain ⟨tr, W, n, P, hn, lW, pW, dW, rW, sW, aW, svW, kW, resW⟩ := h.to_ret T bL sbL hL
    have room := h.room
    have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [rW, h.return_read svW]
    have stR : X86.step retI W = _ := ret_step W lW 1 (by rw [ra]; exact h.adm.returnCanonical)
    have tW : TextLoaded e.link W.mem := h.adm.loaded.text.frame (fun p hp => by
      have c : code e.link p := Or.inl hp
      have ns : ¬stack e p := fun st => (h.adm.stackApart p st).1 c
      exact (kW p ns (fun w => h.adm.dataApart p w c)).trans (h.adm.memory p).symm)
    have run : Ssz.X86_64.Run e.link e.cpu (tr ++ [(W.rip, retI)]) (X86.step retI W) :=
      P.run.append (one_run st member e.link 0x243 retI l_ret W pW lW tW)
    have cl : closes 0 (tr ++ [(W.rip, retI)]) = true := by rw [P.closes 0 _]; rfl
    have finmem : (X86.step retI W).mem = W.mem := by rw [stR]
    have finrax : (X86.step retI W).regs.get .rax = 0 := by
      rw [stR]; simp [Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ GPR.rax by decide), aW]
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
      · have := P.safe false p hp; simp only [Allowed, Bool.false_eq_true, if_false] at this; exact this
      · exact absurd hp (ret_none false p)
    · intro p nw ns
      show fin.mem.read p = m p
      rw [finmem]; exact kW p ns nw
    · intro hs; exact absurd (by show (fin.regs.get .rax).toNat = 0; rw [finrax]; rfl) hs
    · intro c hc
      rw [show (project e fin T').calls = Machine.calls e.link (observe e.cpu (T'.map Prod.snd)) from rfl, obs,
        calls_append] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact P.calls c hc
      · simp [Machine.calls, callName, retI] at hc
    · show stackUse e (observe e.cpu (T'.map Prod.snd)) ≤ bS m a
      apply stackUse_le
      intro x hx
      rw [obs] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact P.depth x hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        simp only
        rw [rW, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 by bv_omega]
        show (8 : Val).toNat ≤ bS m a; have := h.big; simp; omega
    · show T'.length ≤ sbS m a
      rw [← hT', List.length_append, P.len]; simp only [List.length_singleton]
      unfold stepsWith at hT; omega
  intro e adm
  obtain ⟨A, hb⟩ := adm
  obtain ⟨fin, T', run, cl, G, R⟩ := core e A hb
  refine ⟨⟨fin, _, T', run, cl, rfl⟩, fun f' run' ex => ?_⟩
  obtain ⟨T'', run'', cl', hr⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
  subst hr
  exact ⟨G, R⟩

end Ssz.X86_64.ssz_subtree_root
