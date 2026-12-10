import SszProofs.X86_64.ssz_progressive_root.Tail
import SszProofs.X86_64.MerkleRecSteps

/-! `ssz_progressive_root` as one step of the joint induction (`progStep : ProgStep`): the whole run to
the `ret` (`to_ret`), then `EqualAt` with the step bound `stepsWith T`. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

/-- The step bound of `ssz_progressive_root` over the bound `T` on its `ssz_subtree_root` calls: 450 own
instructions (head 21, first loop at most 392, store 2, end 9, rounded up), then at most 33 turns of
24 own instructions, one call of `ssz_subtree_root` and one of `ssz_hash_pair`. -/
def stepsWith (T : Nat) : Nat := 450 + 33 * (24 + T + (38 + Crypto.X86_64.callSteps 64))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- The whole run up to the `ret`. -/
theorem to_ret (T : Nat) (bS sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat) (hS : ProgSubOk m a N T bS sbS) :
    ∃ tr W n, SPiece e m a N e.cpu W tr n ∧ n ≤ stepsWith T - 1 ∧ ToRet e m a W := by
  have hcn : cnt m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  obtain ⟨tr0, u, p0, c, br⟩ := h.head
  rcases br with ⟨hlt, rip⟩ | ⟨hle, rip⟩
  · obtain ⟨k, hk32, hdk, hlok⟩ := (h.entry.2.2.2.2.2.2.2.1 : SpineStart (lo0 m a) (d0 m a))
    obtain ⟨tr1, f, k1, hk1, -, p1, b1, mem1, hax, hcx, rip1⟩ := h.search_loop (cnt m a - lo0 m a) (lo0 m a) (d0 m a) k u
      (Nat.le_refl _) ⟨hdk, hlok, hlt⟩ c.base rip c.rax c.rcx
    obtain ⟨m', hkm, hm32, hsl, hlt', hle'⟩ := spineLast_spec (cnt m a) hcn (cnt m a - lo0 m a) (lo0 m a) (d0 m a) k
      (Nat.le_refl _) ⟨hdk, hlok, hlt⟩
    rw [hsl] at hax hcx
    obtain ⟨tr2, g, p2, cg, -⟩ := h.slot71 b1 rip1 hax hcx
    obtain ⟨tr3, w, n3, hn3, p3, c3⟩ := h.fold_loop T bS sbS hS (k := k) hdk (m' - k) m' (spineLo m') (2 * m') zeroNode g
      rfl hkm hm32 rfl rfl hlt' cg
    have hfold : spineFold (leafF m a) (cnt m a) (d0 m a) (spineLo m') (2 * m') zeroNode =
        spineWith (leafF m a) (cnt m a) (lo0 m a) (d0 m a) := by
      have hdk' : d0 m a = 2 * k := hdk
      have hlok' : lo0 m a = spineLo k := hlok
      rw [hdk', hlok']
      exact spineFold_correct (leafF m a) (cnt m a) k (m' - k) m' _ _ _ (by omega) (fold_init _ hlt' hle')
    rw [hfold] at c3
    obtain ⟨tr4, W, p4, rest⟩ := h.finish c3.core c3.rip c3.out
    have hm33 : (m' - k + 1) * (24 + T + (38 + Crypto.X86_64.callSteps 64)) ≤ 33 * (24 + T + (38 + Crypto.X86_64.callSteps 64)) :=
      Nat.mul_le_mul_right _ (by omega)
    refine ⟨_, W, _, (((p0.piece.append p1.piece).append p2.piece).append p3).append p4.piece, ?_, rest⟩
    unfold stepsWith
    omega
  · have c1 := c
    obtain ⟨tr4, W, p4, rest⟩ := h.finish (h.core_of_base c.base) rip
      (by rw [spineWith_of_le _ _ hle]; exact rootAt_zeroNode (fun i hi => c.zero i hi))
    refine ⟨_, W, _, p0.piece.append p4.piece, ?_, rest⟩
    unfold stepsWith
    omega

end Setup

/-- **The induction step of `ssz_progressive_root`.** -/
theorem step (b sb : Bytes → Args → Nat) (m : Bytes) (a : Args) (ent : entry m a) (big : 704 ≤ b m a)
    (T : Nat) (bS sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat) (hS : ProgSubOk m a (b m a) T bS sbS)
    (hT : stepsWith T ≤ sb m a) :
    LocalCall.EqualAt (withBC Ssz.Contract.ProgressiveRoot.spec b) .x86_64 sb (Prog.machineAt b) m a := by
  have core : ∀ e, Admissible pr (Prog.args a) (readable m a) (writable m a) e m → e.bound = b m a →
      ∃ fin T', Ssz.X86_64.Run e.link e.cpu T' fin ∧ closes 0 T' = true ∧
        (withBC Ssz.Contract.ProgressiveRoot.spec b).Guarantees .x86_64 sb (stack e) m a (project e fin T') ∧ Returned e fin ∧
        fin.flags.df = false := by
    intro e A hb
    have h : Setup e m a (b m a) := ⟨ent, A, hb, big⟩
    obtain ⟨tr, W, n, P, hn, lW, pW, dW, rW, sW, aW, svW, kW, resW⟩ := h.to_ret T bS sbS hS
    have room := h.room
    have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [rW, h.return_read svW]
    have stR : X86.step retI W = _ := ret_step W lW 1 (by rw [ra]; exact h.adm.returnCanonical)
    have tW : TextLoaded e.link W.mem := h.adm.loaded.text.frame (fun p hp => by
      have c : code e.link p := Or.inl hp
      have ns : ¬stack e p := fun st => (h.adm.stackApart p st).1 c
      exact (kW p ns (fun w => h.adm.dataApart p w c)).trans (h.adm.memory p).symm)
    have run : Ssz.X86_64.Run e.link e.cpu (tr ++ [(W.rip, retI)]) (X86.step retI W) :=
      P.run.append (one_run pr member e.link 0xd6 retI l_ret W pW lW tW)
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
    refine ⟨fin, T', run, cl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, finret, findf⟩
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
    · show stackUse e (observe e.cpu (T'.map Prod.snd)) ≤ b m a
      apply stackUse_le
      intro x hx
      rw [obs] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact P.depth x hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        simp only
        rw [rW, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 by bv_omega]
        show (8 : Val).toNat ≤ b m a; have := h.big; simp; omega
    · show T'.length ≤ sb m a
      rw [← hT', List.length_append, P.len]; simp only [List.length_singleton]
      unfold stepsWith at hT hn; omega
  intro e adm
  obtain ⟨A, hb⟩ := adm
  obtain ⟨fin, T', run, cl, G, R, _⟩ := core e A hb
  refine ⟨⟨fin, _, T', run, cl, rfl⟩, fun f' run' ex => ?_⟩
  obtain ⟨T'', run'', cl', hr⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
  subst hr
  exact ⟨G, R⟩



/-- The step of `ssz_progressive_root` for the joint induction. -/
theorem progStep : ProgStep := fun b sb m a ent big T bS sbS hS hT =>
  step b sb m a ent big T bS sbS hS (by
    unfold stepsWith
    have : (cst.prog + 33 * (cst.spine + T + cst.hp + cst.hash)) = 256 + 33 * (1024 + T + (38 + Crypto.X86_64.callSteps 64) + 64) := rfl
    omega)

end Ssz.X86_64.ssz_progressive_root
