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

/-- The body of one call: from every entry of the induction machine whose smaller calls meet
`EqualAt` (`IH`), a piece to label 90 with the walk's bytes written when the reference accepts,
or to label 280 with the status of the refusal, within the step bound. -/
def BodyOK : Prop :=
  ∀ e m a, Setup e m a → IH stepB m a →
    ∃ tr t n, Piece e m a e.cpu t tr n ∧ DoneC e m a t (encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a)) ∧
      n + 10 ≤ stepB m a

/-- Equal 8-byte words have equal bytes. -/
theorem byte_of_u64eq' {M M' : Bytes} {A : Nat} (h : u64At M A = u64At M' A) (i : Nat) (hi : i < 8) :
    M (BitVec.ofNat 64 (A + i)) = M' (BitVec.ofNat 64 (A + i)) := by
  have e1 := Ssz.Proofs.Reference.MerklePacked.readLE_byte M 8 A i hi
  have e2 := Ssz.Proofs.Reference.MerklePacked.readLE_byte M' 8 A i hi
  unfold u64At at h
  rw [h, e2] at e1
  exact BitVec.eq_of_toNat_eq e1.symm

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

/-- From a piece to the `ret`'s address: the return, and every guarantee of the call. -/
theorem eq_finish {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {tr : List (Val × Instr)} {n : Nat} {W : Cpu}
    (P12 : Piece e m a e.cpu W tr n) (lW : W.ms = none) (pW : W.rip = pcAt e.link 975)
    (rW : W.regs.get .rsp = e.cpu.regs.get .rsp) (sW : ∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g)
    (dW : W.flags.df = false) {s : Nat} (hs : s < 2 ^ 64) (aW : W.regs.get .rax = nv s)
    (okM : MemOK e m a W.mem) (hres : Ssz.Contract.EncodeValue.spec.result m a s W.mem.read)
    (hroll : s ≠ 0 → ∀ p, Ssz.Contract.EncodeValue.state m a p → W.mem.read p = m p) (hn : n + 1 ≤ stepB m a) :
    (∃ f run, machineL.exec e f run) ∧
      ∀ f run, machineL.exec e f run → specL.Guarantees .x86_64 stepB (machineL.stack e) m a run ∧ machineL.returned e f := by
  have r := h.rR
  have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [rW, h.return_read okM]
  have stR : X86.step i975 W = _ := ret_step W lW 1 (by rw [ra]; exact h.adm.returnCanonical)
  have tW : TextLoaded e.link W.mem := h.text_of okM
  have run : Ssz.X86_64.Run e.link e.cpu ((tr) ++ [(W.rip, i975)]) (X86.step i975 W) :=
    P12.run.append (one_run e.link 975 i975 l975 W pW lW tW)
  have cl : closes 0 ((tr) ++ [(W.rip, i975)]) = true := by rw [P12.closes 0 _]; rfl
  have finmem : (X86.step i975 W).mem = W.mem := by rw [stR]
  have finrax : (X86.step i975 W).regs.get .rax = nv s := by
    rw [stR]; simp [Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ GPR.rax by decide), aW]
  have finret : Returned e (X86.step i975 W) := by
    refine ⟨by rw [stR]; exact ra, by rw [stR]; simp [rW], fun g hg => ?_, run.df.trans h.adm.direction⟩
    have : g ≠ .rsp := by intro c; subst c; simp [calleeSaved] at hg
    rw [stR]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm this)]; exact sW g hg
  generalize X86.step i975 W = fin at run finmem finrax finret
  generalize hT : (tr) ++ [(W.rip, i975)] = T at run cl
  have obs : observe e.cpu (T.map Prod.snd) = observe e.cpu (tr.map Prod.snd) ++ [(W, i975)] := by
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
    rw [← hT, List.length_append, P12.len]; simp; omega
  have hst : (project e fin T).status = s := by show (fin.regs.get .rax).toNat = s; rw [finrax, nv_toNat hs]
  have haft : (project e fin T).after = W.mem.read := by show fin.mem.read = _; rw [finmem]
  have hwr : (project e fin T).writes = dataBytes e true (observe e.cpu (T.map Prod.snd)) := rfl
  have hrd : (project e fin T).reads = dataBytes e false (observe e.cpu (T.map Prod.snd)) := rfl
  have hca : (project e fin T).calls = Machine.calls e.link (observe e.cpu (T.map Prod.snd)) := rfl
  have hsu : (project e fin T).stack = stackUse e (observe e.cpu (T.map Prod.snd)) := rfl
  have hsp : (project e fin T).steps = T.length := rfl
  have G : specL.Guarantees .x86_64 stepB (machineL.stack e) m a (project e fin T) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Ssz.Contract.EncodeValue.spec.result m a (project e fin T).status (project e fin T).after
      rw [hst, haft]; exact hres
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
      exact okM.keep p ns nw
    · intro hs'
      rw [haft]
      exact hroll (by rw [← hst]; exact hs')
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

theorem equalAt_of_body (hB : BodyOK) (m : Bytes) (a : Args) (he : Ssz.Contract.EncodeValue.entry m a)
    (ih : IH stepB m a) : LocalCall.EqualAt specL .x86_64 stepB machineL m a := by
  intro e adm
  have h : Setup e m a := ⟨he, adm.1, adm.2, lv_pos he⟩
  obtain ⟨tr, t, n, P, Dn, hn⟩ := hB e m a h ih
  have iff := Ssz.Proofs.Reference.EncodeComposes.encodeValue_iff_walk m a he
  generalize hR : encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a) = R at Dn
  cases R with
  | error c =>
    erw [DoneC_err] at Dn
    have hc31 : c = Status.RANGE := by
      have := Ssz.Proofs.Reference.EncodeWalk.encWalkC_error (D m a) m (valueFuel (D m a)) (nodeIndex m a)
        (slotRef m a) ByteArray.empty c (by unfold encodeWalkC at hR; exact hR)
      exact this
    obtain ⟨tr2, W, P2, lW, pW, rW, sW, aW, mW, dW⟩ := h.post_ref Dn.base Dn.rip
    have hw : writes m a = false := by
      by_contra hw
      obtain ⟨bytes, hb⟩ := he.2.2.2.2.2.2.2.2.2.2.1 (by simpa using hw)
      have e1 : encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a) = encodeValue (D m a) m (nodeIndex m a) (slotRef m a) :=
        (Ssz.Proofs.Reference.EncodeComposes.encodeComposes m a.desc _ _ h.dv h.slotValid.1 h.slotValid.2.1).1
      rw [hR] at e1
      have e2 : encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .error c := e1.symm
      rw [hb] at e2; cases e2
    have okM : MemOK e m a W.mem := by rw [mW]; exact h.memOK_cursor Dn.base.mem _
    refine eq_finish h (P.append P2) lW pW rW sW dW (s := c) Dn.lt (by rw [aW]; exact Dn.rax) okM ?_ ?_ (by omega)
    · rw [iff c W.mem.read]; rw [hR]
    · intro hne p hp
      have cf := h.cursorFits
      by_cases p8 : p.toNat < a.cursor + 8
      · have hu : u64At W.mem.read a.cursor = u64At m a.cursor := by
          have hlt : out m a < 2 ^ 64 := u64_lt m a.cursor
          rw [mW, h.u64_cursor_store, nv_toNat hlt]; rfl
        have hpn : p = BitVec.ofNat 64 (a.cursor + (p.toNat - a.cursor)) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hp.2; omega)]; have := hp.1; omega
        rw [hpn]
        exact byte_of_u64eq' hu _ (by have := hp.1; omega)
      · have nw : ¬Ssz.Contract.EncodeValue.writable m a p := by
          rintro (w | ⟨hw', w⟩)
          · unfold Ssz.Layout.Within at w; omega
          · have oc := h.out_cursor hw'
            have hp' : Ssz.Layout.Within a.cursor 16 p := hp
            unfold Ssz.Layout.Apart at oc; unfold Ssz.Layout.Within at w hp'; omega
        have ns : ¬stack e p := h.readable_not_stack (Or.inr (Or.inr (Or.inl hp)))
        rw [mW]
        exact (h.memOK_cursor Dn.base.mem (nv (out m a))).keep p ns nw
  | ok bytes =>
    have hbw : bytes = W0 m a := by
      have := Ssz.Proofs.Reference.EncodeWalk.encWalkC_ok (D m a) m (valueFuel (D m a)) (nodeIndex m a)
        (slotRef m a) ByteArray.empty bytes (by unfold encodeWalkC at hR; exact hR)
      rw [this]; exact h.walk_eq
    have Dn' : Done e m a t (W0 m a) := by erw [DoneC_ok] at Dn; exact Dn
    obtain ⟨tr2, W, P2, lW, pW, rW, sW, aW, mW, dW⟩ := h.post Dn'.base Dn'.rip
    have okM : MemOK e m a W.mem := by rw [mW]; exact Dn'.base.mem
    refine eq_finish h (P.append P2) lW pW rW sW dW (s := 0) (by decide) (by rw [aW]; rfl) okM ?_
      (fun hne => absurd rfl hne) (by omega)
    · rw [iff 0 W.mem.read, hR]
      have room := h.outRoom
      have le := h.len_eq
      rw [hbw, mW]
      exact ⟨rfl, ⟨by omega, Dn'.out.1⟩, Dn'.out.2⟩

/-- `Spec.Equal` of the induction machine, by strong induction on the levels. -/
theorem equalL_of_body (hB : BodyOK) : specL.Equal .x86_64 stepB machineL :=
  LocalCall.equal_of_induction specL .x86_64 stepB machineL lv (fun m a he ih =>
    equalAt_of_body hB m a he (fun m' a' lt ent' => ih m' a' lt ent'))

end Ssz.X86_64.ssz_encode_value
