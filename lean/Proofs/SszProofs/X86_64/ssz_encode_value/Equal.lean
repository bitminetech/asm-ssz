import SszProofs.X86_64.ssz_encode_value.ElemLoop
import SszProofs.X86_64.Df
import SszProofs.Reference.EncodeComposes

/-! The assembly of `equal` for `ssz_encode_value` from the body of one call.

`BodyOK`: from every entry of the induction machine whose smaller calls meet `EqualAt`
(`IH`), a piece from the entry to label 90 with the walk's bytes written, within the step
bound. `equalAt_of_body` turns it into `EqualAt` of the induction machine (`specL`,
`machineL`, stack bound 144 × levels); `equalL_of_body` runs the induction on the levels.
The final shrink to the contract's 12 × 144 bytes is in `Shrink.lean`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The body of one call. -/
def BodyOK : Prop :=
  ∀ e m a, Setup e m a → IH stepB m a →
    ∃ tr t n, Piece e m a e.cpu t tr n ∧ Done e m a t (W0 m a) ∧ n + 9 ≤ stepB m a



theorem lv_pos {m : Bytes} {a : Args} (he : Ssz.Contract.EncodeValue.entry m a) : 1 ≤ lv m a := by
  have hN : Ssz.Proofs.Reference.MerkleSeq.AllValid (D m a) := he.1.1.2.2.2.2.2.2.2.2.1
  obtain ⟨i, hi, hn⟩ := he.2.1
  have : nodeIndex m a = i := by
    show (D m a).nodeIndex a.node = i
    rw [hn, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  obtain ⟨_, x, _, hx, _⟩ := hN i hi
  unfold lv Ssz.Proofs.Reference.CallSite.Measure.levelsOf
  rw [this, hx]
  exact Ssz.Proofs.Reference.CallSite.Bounds.info_levels_pos _ _ _ _ hx

theorem equalAt_of_body (hB : BodyOK) (m : Bytes) (a : Args) (he : Ssz.Contract.EncodeValue.entry m a)
    (ih : IH stepB m a) : LocalCall.EqualAt specL .x86_64 stepB machineL m a := by
  intro e adm
  have h : Setup e m a := ⟨he, adm.1, adm.2, lv_pos he⟩
  obtain ⟨tr, t, n, P, Dn, hn⟩ := hB e m a h ih
  obtain ⟨tr2, W, P2, lW, pW, rW, sW, aW, mW, dW⟩ := h.post Dn.base Dn.rip
  have r := h.rR
  have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [rW, mW, h.return_read Dn.base.mem]
  have stR : X86.step i975 W = _ := ret_step W lW 1 (by rw [ra]; exact h.adm.returnCanonical)
  have tW : TextLoaded e.link W.mem := by rw [mW]; exact h.text_of Dn.base.mem
  have P12 := P.append P2
  have run : Ssz.X86_64.Run e.link e.cpu ((tr ++ tr2) ++ [(W.rip, i975)]) (X86.step i975 W) :=
    P12.run.append (one_run e.link 894 i975 l975 W pW lW tW)
  have cl : closes 0 ((tr ++ tr2) ++ [(W.rip, i975)]) = true := by rw [P12.closes 0 _]; rfl
  have finmem : (X86.step i975 W).mem = t.mem := by rw [stR]; exact mW
  have finrax : (X86.step i975 W).regs.get .rax = 0 := by
    rw [stR]; simp [Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ GPR.rax by decide), aW]
  have finret : Returned e (X86.step i975 W) := by
    refine ⟨by rw [stR]; exact ra, by rw [stR]; simp [rW], fun g hg => ?_, run.df.trans h.adm.direction⟩
    have : g ≠ .rsp := by intro c; subst c; simp [calleeSaved] at hg
    rw [stR]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm this)]; exact sW g hg
  generalize X86.step i975 W = fin at run finmem finrax finret
  generalize hT : (tr ++ tr2) ++ [(W.rip, i975)] = T at run cl
  have obs : observe e.cpu (T.map Prod.snd) = observe e.cpu ((tr ++ tr2).map Prod.snd) ++ [(W, i975)] := by
    rw [← hT, List.map_append, observe_append, Run.final P12.run]; rfl
  have retAcc : accessList [(W, i975)] = [⟨false, W.regs.get .rsp, 8⟩] := by
    simp [accessList, accessOf_ret]
  have ret_none : ∀ w p, p ∉ dataBytes e w [(W, i975)] := by
    intro w p hp
    obtain ⟨⟨acc, ha, _, j, hj, rfl⟩, ns, _⟩ := mem_dataBytes hp
    rw [retAcc] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    simp only at ns hj
    apply ns
    have b := h.bound144
    rw [h.stack_iff, rW, BitVec.toNat_add, nv_toNat (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by unfold R at r; omega)]
    unfold R at r; omega
  have hlen : T.length ≤ stepB m a := by
    rw [← hT, List.length_append, List.length_append, P.len, P2.len]; simp; omega
  have hst : (project e fin T).status = 0 := by show (fin.regs.get .rax).toNat = 0; rw [finrax]; rfl
  have haft : (project e fin T).after = t.mem.read := by show fin.mem.read = _; rw [finmem]
  have hwr : (project e fin T).writes = dataBytes e true (observe e.cpu (T.map Prod.snd)) := rfl
  have hrd : (project e fin T).reads = dataBytes e false (observe e.cpu (T.map Prod.snd)) := rfl
  have hca : (project e fin T).calls = Machine.calls e.link (observe e.cpu (T.map Prod.snd)) := rfl
  have hsu : (project e fin T).stack = stackUse e (observe e.cpu (T.map Prod.snd)) := rfl
  have hsp : (project e fin T).steps = T.length := rfl
  have G : specL.Guarantees .x86_64 stepB (machineL.stack e) m a (project e fin T) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Ssz.Contract.EncodeValue.spec.result m a (project e fin T).status (project e fin T).after
      rw [Ssz.Proofs.Reference.EncodeComposes.encodeValue_iff_walk m a he, hst, haft]
      have ew : encodeWalk (Ssz.Contract.EncodeValue.D m a) m (nodeIndex m a) (slotRef m a) = W0 m a := by
        unfold encodeWalk; rw [Ssz.Proofs.Reference.CallSite.EncodeChild.valueFuel_eq]; rfl
      dsimp only
      rw [ew]
      have room := h.outRoom
      have le := h.len_eq
      refine ⟨rfl, ⟨by omega, Dn.out.1⟩, Dn.out.2⟩
    · intro p hp
      rw [hwr, obs, dataBytes_append] at hp
      rcases List.mem_append.mp hp with hp | hp
      · have := P12.safe true p hp; simp only [Allowed, if_true] at this; exact this
      · exact absurd hp (ret_none true p)
    · intro p hp
      rw [hrd, obs, dataBytes_append] at hp
      rcases List.mem_append.mp hp with hp | hp
      · have := P12.safe false p hp; simp only [Allowed, Bool.false_eq_true, if_false] at this; exact this
      · exact absurd hp (ret_none false p)
    · intro p nw ns
      rw [haft]
      exact Dn.base.mem.keep p ns nw
    · intro hs; exact absurd hst hs
    · intro c hc
      rw [hca, obs, calls_append] at hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [P12.calls c hc]; simp [specL, spec]
      · simp [Machine.calls, callName] at hc
    · rw [hsu]
      apply stackUse_le
      intro x hx
      rw [obs] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have := P12.depth x hx; rw [h.bound] at this; exact this
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        simp only
        rw [rW, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 by bv_omega]
        have := h.bound144; rw [h.bound] at this
        show (8 : Val).toNat ≤ _; exact Nat.le_trans (by decide) this
    · rw [hsp]; exact hlen
  refine ⟨⟨fin, _, ⟨T, run, cl, rfl⟩⟩, fun f' run' ex => ?_⟩
  obtain ⟨T', run'', cl', hr⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
  subst hr
  exact ⟨G, finret⟩

/-- `Spec.Equal` of the induction machine, by strong induction on the levels. -/
theorem equalL_of_body (hB : BodyOK) : specL.Equal .x86_64 stepB machineL :=
  LocalCall.equal_of_induction specL .x86_64 stepB machineL lv (fun m a he ih =>
    equalAt_of_body hB m a he (fun m' a' lt ent' => ih m' a' lt ent'))

end Ssz.X86_64.ssz_encode_value
