import SszProofs.X86_64.ssz_decode_value.Final
import SszProofs.X86_64.ssz_decode_value.Lift
import SszProofs.X86_64.Df

/-! The closing argument of `ssz_decode_value`: from the body of one call to `equal`.

- `Out`: what the exit state at label 299 gives the contract of the induction: the
  result through the walk (status in RAX), no byte changed off `writableW` and the stack,
  and `cursor` as at entry on a refusal.
- `BodyOK SB`: from every entry of the induction machine whose smaller calls meet
  `EqualAt` (`IH`), a piece from the entry to label 299 with `Out`, within the step bound
  `SB` (8 steps left for LEAVE and `ret`). This is the step of the induction; the path
  lemmas prove it.
- `equalAt_of_body`: `BodyOK` gives `EqualAt` of the induction at one entry;
  `equalW_of_body`: the strong induction on `rank`; `equal_of_body`: the contract's
  `Spec.Equal` through `Lift.equal_lift`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- The contract part of an exit state. -/
structure Out (e : Env) (m : Bytes) (a : Args) (t : Cpu) : Prop where
  res : resultW m a (t.regs.get .rax).toNat t.mem.read
  keep : ∀ p, ¬writableW m a p → ¬stack e p → t.mem.read p = m p
  roll : (t.regs.get .rax).toNat ≠ 0 → ∀ p, Within a.cursor 16 p → t.mem.read p = m p

/-- The body of one call: the step of the induction. -/
def BodyOK (SB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, Setup e m a → IH SB m a →
    ∃ tr t n, DPiece e m a e.cpu t tr n ∧ Exit e t ∧ Out e m a t ∧ n + 8 ≤ SB m a

theorem equalAt_of_body {SB : Bytes → Args → Nat} (hB : BodyOK SB) (m : Bytes) (a : Args)
    (he : Ssz.Contract.DecodeValue.entry m a) (ih : IH SB m a) :
    LocalCall.EqualAt specW .x86_64 SB machineW m a := by
  intro e adm
  have h : Setup e m a := ⟨he, adm.1, adm.2⟩
  obtain ⟨tr, t, n, P, Ex, O, hn⟩ := hB e m a h ih
  obtain ⟨tr2, W, P2, lW, pW, dW, rW, sW, aW, mW⟩ := h.post Ex
  have room := h.room; have big := h.big
  have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [rW, mW, h.return_read Ex.saved]
  have stR : X86.step i2163 W = _ := ret_step W lW 1 (by rw [ra]; exact h.adm.returnCanonical)
  have tW : TextLoaded e.link W.mem := by rw [mW]; exact Ex.text
  have P12 := P.append P2
  have run : Ssz.X86_64.Run e.link e.cpu ((tr ++ tr2) ++ [(W.rip, i2163)]) (X86.step i2163 W) :=
    P12.run.append (one_run dv member e.link 2163 i2163 i2163_l W pW lW tW)
  have cl : closes 0 ((tr ++ tr2) ++ [(W.rip, i2163)]) = true := by rw [P12.closes 0 _]; rfl
  have finmem : (X86.step i2163 W).mem = t.mem := by rw [stR]; exact mW
  have finrax : (X86.step i2163 W).regs.get .rax = t.regs.get .rax := by
    rw [stR]; simp [Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ GPR.rax by decide), aW]
  have finret : Returned e (X86.step i2163 W) := by
    refine ⟨by rw [stR]; exact ra, by rw [stR]; simp [rW], fun g hg => ?_, run.df.trans h.adm.direction⟩
    have : g ≠ .rsp := by intro c; subst c; simp [calleeSaved] at hg
    rw [stR]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm this)]; exact sW g hg
  generalize X86.step i2163 W = fin at run finmem finrax finret
  generalize hT : (tr ++ tr2) ++ [(W.rip, i2163)] = T at run cl
  have obs : observe e.cpu (T.map Prod.snd) = observe e.cpu ((tr ++ tr2).map Prod.snd) ++ [(W, i2163)] := by
    rw [← hT, List.map_append, observe_append, Run.final P12.run]; rfl
  have retAcc : accessList [(W, i2163)] = [⟨false, W.regs.get .rsp, 8⟩] := by
    simp [accessList, accessOf_ret]
  have ret_none : ∀ w p, p ∉ dataBytes e w [(W, i2163)] := by
    intro w p hp
    obtain ⟨⟨acc, ha, _, j, hj, rfl⟩, ns, _⟩ := mem_dataBytes hp
    rw [retAcc] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    simp only at ns hj
    apply ns
    rw [h.stack_iff, rW, BitVec.toNat_add, toNat_ofNat_lt (show j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hlen : T.length ≤ SB m a := by
    rw [← hT, List.length_append, List.length_append, P.len, P2.len]; simp; omega
  have hst : (project e fin T).status = (t.regs.get .rax).toNat := by
    show (fin.regs.get .rax).toNat = _; rw [finrax]
  have haft : (project e fin T).after = t.mem.read := by show fin.mem.read = _; rw [finmem]
  have hwr : (project e fin T).writes = dataBytes e true (observe e.cpu (T.map Prod.snd)) := rfl
  have hrd : (project e fin T).reads = dataBytes e false (observe e.cpu (T.map Prod.snd)) := rfl
  have hca : (project e fin T).calls = Machine.calls e.link (observe e.cpu (T.map Prod.snd)) := rfl
  have hsu : (project e fin T).stack = stackUse e (observe e.cpu (T.map Prod.snd)) := rfl
  have hsp : (project e fin T).steps = T.length := rfl
  have G : specW.Guarantees .x86_64 SB (machineW.stack e) m a (project e fin T) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show resultW m a (project e fin T).status (project e fin T).after
      rw [hst, haft]; exact O.res
    · intro p hp
      rw [hwr, obs, dataBytes_append e true _ [(W, i2163)]] at hp
      rcases List.mem_append.mp hp with hp | hp
      · have := P12.safe true p hp; simp only [Allowed, if_true] at this; exact this
      · exact absurd hp (ret_none true p)
    · intro p hp
      rw [hrd, obs, dataBytes_append e false _ [(W, i2163)]] at hp
      rcases List.mem_append.mp hp with hp | hp
      · have := P12.safe false p hp; simp only [Allowed, Bool.false_eq_true, if_false] at this; exact this
      · exact absurd hp (ret_none false p)
    · intro p nw ns
      rw [haft]
      exact O.keep p nw ns
    · intro hs p hp
      rw [hst] at hs; rw [haft]
      exact O.roll hs p hp
    · intro c hc
      rw [hca, obs, calls_append] at hc
      rcases List.mem_append.mp hc with hc | hc
      · have : c = "ssz_decode_value" := P12.calls c hc
        rw [this]; simp [specW, spec]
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
        have := h.big; rw [h.bound] at this
        show (8 : Val).toNat ≤ _; exact Nat.le_trans (by decide) this
    · rw [hsp]; exact hlen
  refine ⟨⟨fin, _, ⟨T, run, cl, rfl⟩⟩, fun f' run' ex => ?_⟩
  obtain ⟨T', run'', cl', hr⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
  subst hr
  exact ⟨G, finret⟩

/-- `Spec.Equal` of the induction, by strong induction on `rank`. -/
theorem equalW_of_body {SB : Bytes → Args → Nat} (hB : BodyOK SB) : specW.Equal .x86_64 SB machineW :=
  LocalCall.equal_of_induction specW .x86_64 SB machineW rank (fun m a he ih =>
    equalAt_of_body hB m a he (fun m' a' lt ent' => ih m' a' lt ent'))

/-- **Closing argument.** The body of one call and the reference fact `StoresIn` give the
contract's `Spec.Equal` on x86-64 with step bound `SB`. -/
theorem equal_of_body {SB : Bytes → Args → Nat} (hR : StoresIn) (hB : BodyOK SB) :
    spec.Equal .x86_64 SB machine :=
  equal_lift hR (equalW_of_body hB)

end Ssz.X86_64.ssz_decode_value
