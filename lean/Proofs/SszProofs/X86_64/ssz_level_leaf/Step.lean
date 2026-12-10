import SszProofs.X86_64.ssz_level_leaf.CallRRun
import SszProofs.X86_64.ssz_level_leaf.Gap

/-! `ssz_level_leaf` as one step of the joint induction: from the `EqualAt` of the
`ssz_level_root` callee at every call memory that `RootSetup` allows (a leaf that is a
value), with its stack bound at most `bR - 64` and its step bound at most `T`,
`ssz_level_leaf` meets `EqualAt` (contract `withBC`: stack bound `bR`) at its own entry.
The `ssz_child_level` call goes through `ssz_child_level.equal`. -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LeafCall Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

set_option maxHeartbeats 1600000 in
/-- The whole run up to the `ret`. -/
theorem to_ret (T : Nat) (bS sbS : Bytes → Ssz.Contract.LevelRoot.Args → Nat)
    (hS : (L m a).mode ≠ modePacked → RootOk m a N T bS sbS) :
    ∃ tr W n, LPiece e m a N e.cpu W tr n ∧ n ≤ 160 + 14 * 2 ^ 64 + T ∧
      W.ms = none ∧ W.rip = pcAt e.link 0xd5 ∧ W.flags.df = false ∧ W.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧ W.regs.get .rax = 0 ∧ Saved e W.mem ∧
      (∀ p, ¬stack e p → ¬writable m a p → W.mem.read p = m p) ∧ result m a Status.OK W.mem.read ∧
      ((L m a).mode ≠ modePacked → ∀ i < 8, W.mem.read (addr (a.work + i)) = m (addr (a.work + i))) := by
  obtain ⟨tr0, u, p0, c⟩ := h.pre
  obtain ⟨tr1, v, p1, cv⟩ := h.dispatch c
  have fin : ∀ {g : Cpu} {n : Nat} {tr : List (Val × Instr)}, LPiece e m a N e.cpu g tr n → Exit e g →
      (∀ p, ¬stack e p → ¬writable m a p → g.mem.read p = m p) → result m a Status.OK g.mem.read →
      ((L m a).mode ≠ modePacked → ∀ i < 8, g.mem.read (addr (a.work + i)) = m (addr (a.work + i))) →
      ∃ tr W, LPiece e m a N e.cpu W (tr) (n + 8) ∧
      W.ms = none ∧ W.rip = pcAt e.link 0xd5 ∧ W.flags.df = false ∧ W.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧ W.regs.get .rax = 0 ∧ Saved e W.mem ∧
      (∀ p, ¬stack e p → ¬writable m a p → W.mem.read p = m p) ∧ result m a Status.OK W.mem.read ∧
      ((L m a).mode ≠ modePacked → ∀ i < 8, W.mem.read (addr (a.work + i)) = m (addr (a.work + i))) := by
    intro g n tr pg ex kp rs kw
    obtain ⟨tr', W, pw, l, r, d, sp, sv, ax, mm⟩ := h.post ex
    refine ⟨_, W, pg.append pw, l, r, d, sp, sv, ax, by rw [mm]; exact ex.saved, by rw [mm]; exact kp,
      by rw [mm]; exact rs, by rw [mm]; exact kw⟩
  by_cases hm : (L m a).mode = modePacked
  · rw [if_pos hm] at cv
    obtain ⟨tr2, g, k, p2, hk, ex, off, res⟩ := h.packed cv hm
    obtain ⟨tr, W, pW, rest⟩ := fin ((p0.append p1).append p2) ex (fun p ns nw => h.keep_off off p ns nw) res
      (fun c => absurd hm c)
    exact ⟨tr, W, _, pW, by omega, rest⟩
  · rw [if_neg hm] at cv
    obtain ⟨tr2, w, p2, cw⟩ := h.child_block cv
    obtain ⟨tr3, f, k1, hk1, p3, cf⟩ := h.call_child w cw hm
    obtain ⟨hbn, hbg⟩ := h.branch cf
    by_cases hg : childGap (D m a) (L m a) (idx m a) = true
    · obtain ⟨tr4, x, p4, cx⟩ := hbg hg
      obtain ⟨tr5, g, p5, ex, kp, res, kw⟩ := h.gap_path cx hm
      obtain ⟨tr, W, pW, rest⟩ := fin (((((p0.append p1).append p2).append p3).append p4).append p5) ex kp res
        (fun _ => kw)
      exact ⟨tr, W, _, pW, by omega, rest⟩
    · have hg' : childGap (D m a) (L m a) (idx m a) = false := by simpa using hg
      obtain ⟨tr4, x0, p4, cx0⟩ := hbn hg'
      obtain ⟨tr4', x, p4', cx⟩ := h.root_block cx0 hm
      obtain ⟨tr5, g, k2, hk2, p5, ex, kp, res, kw⟩ := h.call_root x cx hm hg' T bS sbS (hS hm)
      obtain ⟨tr, W, pW, rest⟩ := fin (((((((p0.append p1).append p2).append p3).append p4).append p4').append p5)) ex kp res
        (fun _ => kw)
      exact ⟨tr, W, _, pW, by omega, rest⟩

end Setup

/-- Every finished run of a leaf that is a value keeps the size word of its work area
(the joint induction carries it: `ssz_subtree_root` calls leaves with one work area). -/
def LeafKeep (b : Bytes → Args → Nat) (m : Bytes) (a : Args) : Prop :=
  ∀ e f run, (Leaf.machineAt b).admissible e m a → Exec e f run → (L m a).mode ≠ modePacked →
    Ssz.Layout.SameBytes m run.after a.work 8

/-- The step bound of `ssz_level_leaf` over its index `k` and a bound `T` on its `ssz_level_root` call. -/
def stepsWith (k T : Nat) : Nat := 161 + 14 * 2 ^ 64 + 5 * k + T

/-- **The induction step of `ssz_level_root`.** -/
theorem step (bR sbR : Bytes → Args → Nat) (m : Bytes) (a : Args) (ent : entry m a) (big : 168 ≤ bR m a)
    (T : Nat) (bS sbS : Bytes → Ssz.Contract.LevelRoot.Args → Nat)
    (hS : (L m a).mode ≠ modePacked → RootOk m a (bR m a) T bS sbS)
    (hT : stepsWith (idx m a) T ≤ sbR m a) :
    LocalCall.EqualAt (withBC spec bR) .x86_64 sbR (Leaf.machineAt bR) m a ∧ LeafKeep bR m a := by
  have core : ∀ e, Admissible ll (Leaf.args a) (readable m a) (writable m a) e m → e.bound = bR m a →
      ∃ fin T', Ssz.X86_64.Run e.link e.cpu T' fin ∧ closes 0 T' = true ∧
        (withBC spec bR).Guarantees .x86_64 sbR (stack e) m a (project e fin T') ∧ Returned e fin ∧
        fin.flags.df = false ∧
        ((L m a).mode ≠ modePacked → ∀ i < 8, fin.mem.read (addr (a.work + i)) = m (addr (a.work + i))) := by
    intro e A hb
    have h : Setup e m a (bR m a) := ⟨ent, A, hb, big⟩
    obtain ⟨tr, W, n, P, hn, lW, pW, dW, rW, sW, aW, svW, kW, resW, kwW⟩ := h.to_ret T bS sbS hS
    have room := h.room
    have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [rW, h.return_read svW]
    have stR : X86.step retI W = _ := ret_step W lW 1 (by rw [ra]; exact h.adm.returnCanonical)
    have tW : TextLoaded e.link W.mem := h.adm.loaded.text.frame (fun p hp => by
      have c : code e.link p := Or.inl hp
      have ns : ¬stack e p := fun st => (h.adm.stackApart p st).1 c
      exact (kW p ns (fun w => h.adm.dataApart p w c)).trans (h.adm.memory p).symm)
    have run : Ssz.X86_64.Run e.link e.cpu (tr ++ [(W.rip, retI)]) (X86.step retI W) :=
      P.run.append (one_run ll member e.link 0xd5 retI l_ret W pW lW tW)
    have cl : closes 0 (tr ++ [(W.rip, retI)]) = true := by rw [P.closes 0 _]; rfl
    have finmem : (X86.step retI W).mem = W.mem := by rw [stR]
    have finrax : (X86.step retI W).regs.get .rax = 0 := by
      rw [stR]; simp [Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ GPR.rax by decide), aW]
    have findf : (X86.step retI W).flags.df = false := by rw [stR]; exact dW
    have finret : Returned e (X86.step retI W) := by
      refine ⟨by rw [stR]; exact ra, by rw [stR]; simp [rW], fun g hg => ?_, by rw [stR]; exact dW⟩
      have : g ≠ .rsp := by intro c; subst c; simp [calleeSaved] at hg
      rw [stR]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm this)]; exact sW g hg
    generalize X86.step retI W = fin at run finmem finrax finret findf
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
    refine ⟨fin, T', run, cl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, finret, findf, fun hm => by rw [finmem]; exact kwW hm⟩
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
    · show stackUse e (observe e.cpu (T'.map Prod.snd)) ≤ bR m a
      apply stackUse_le
      intro x hx
      rw [obs] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact P.depth x hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        simp only
        rw [rW, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 by bv_omega]
        show (8 : Val).toNat ≤ bR m a; have := h.big; simp; omega
    · show T'.length ≤ sbR m a
      rw [← hT', List.length_append, P.len]; simp only [List.length_singleton]
      unfold stepsWith at hT; omega
  refine ⟨fun e adm => ?_, fun e f' run' adm ex hm => ?_⟩
  · obtain ⟨A, hb⟩ := adm
    obtain ⟨fin, T', run, cl, G, R, _⟩ := core e A hb
    refine ⟨⟨fin, _, T', run, cl, rfl⟩, fun f' run' ex => ?_⟩
    obtain ⟨T'', run'', cl', hr⟩ := ex
    obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
    subst hr
    exact ⟨G, R⟩
  · obtain ⟨A, hb⟩ := adm
    obtain ⟨fin, T', run, cl, _, _, _, kw⟩ := core e A hb
    obtain ⟨T'', run'', cl', hr⟩ := ex
    obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
    subst hr
    exact kw hm

end Ssz.X86_64.ssz_level_leaf
