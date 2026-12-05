import SszProofs.X86_64.ssz_deserialize_size.Equal
import SszProofs.X86_64.ssz_decode_value.Paths

/-! The finished x86-64 run of `ssz_deserialize_size` and its baseline guarantees. -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DeserializeSize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add Saved retI)

/-- The caller executes at most 91 instructions beyond the decode walk. -/
def stepBound (_ : Bytes) (_ : Args) : Nat := 91 + 2 ^ (72 * 23)

/-- One finished run with the guarantees and the return ABI from an admissible entry. -/
theorem core {SB : Bytes → Ssz.Contract.DecodeValue.Args → Nat} (hE : DecodeFrame SB)
    (hSB : ∀ m a, ssz_decode_value.rank m a ≤ 22 → SB m a ≤ 2 ^ (72 * 23))
    (e : Env) (m : Bytes) (a : Args) (ent : spec.entry m a) (adm : machine.admissible e m a) :
    ∃ fin T', Ssz.X86_64.Run e.link e.cpu T' fin ∧ closes 0 T' = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e fin T') ∧ Returned e fin := by
  have h := setup_of ent adm
  obtain ⟨tr₁, g, n, st, sz, hn, pre, exit, h64, verdict⟩ := h.to_exit hE hSB
  obtain ⟨tr₂, W, post, lW, pW, dW, rW, sW, axW, memW⟩ := h.post_d exit
  let tr := tr₁ ++ tr₂
  have P := pre.append post
  have svW : Saved e W.mem := by rw [memW]; exact exit.saved
  have kW (p : Address) (ns : ¬stack e p) (nw : ¬writable m a p) : W.mem.read p = m p := by
    rw [memW]
    exact exit.keep p ns nw
  have resW : result m a (W.regs.get .rax).toNat W.mem.read := by
    rw [axW, memW]; exact h.res_of_exit ent exit h64 verdict
  have room := h.room
  have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [rW, h.return_read svW]
  have stR : X86.step retI W = _ := ret_step W lW 1 (by rw [ra]; exact h.adm.returnCanonical)
  have tW : TextLoaded e.link W.mem := h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    have ns : ¬stack e p := fun st => (h.adm.stackApart p st).1 c
    exact (kW p ns (fun w => h.adm.dataApart p w c)).trans (h.adm.memory p).symm)
  have run : Ssz.X86_64.Run e.link e.cpu (tr ++ [(W.rip, retI)]) (X86.step retI W) :=
    P.run.append (one_run dsz (by simp [routines]) e.link 0x197 retI l_ret_s W pW lW tW)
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
      dataBytes_append e true _ [(W, retI)]] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have := P.safe true p hp; simp only [Allowed, if_true] at this; exact this
    · exact absurd hp (ret_none true p)
  · intro p hp
    rw [show (project e fin T').reads = dataBytes e false (observe e.cpu (T'.map Prod.snd)) from rfl, obs,
      dataBytes_append e false _ [(W, retI)]] at hp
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
    · have := P.calls c hc
      show c ∈ ["ssz_decode_value"]
      rw [show c = "ssz_decode_value" from this]; simp
    · simp [Machine.calls, callName, retI] at hc
  · show stackUse e (observe e.cpu (T'.map Prod.snd)) ≤ 4000
    apply stackUse_le
    intro x hx
    rw [obs] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact P.depth x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      simp only
      rw [rW, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 by bv_omega]
      show (8 : Val).toNat ≤ 4000; decide
  · show T'.length ≤ stepBound m a
    rw [← hT', List.length_append, P.len]; simp only [List.length_singleton]; unfold stepBound
    omega

/-- The baseline guarantees follow from the decode theorem with the caller's stack grant. -/
theorem equal_of_callee {SB : Bytes → Ssz.Contract.DecodeValue.Args → Nat} (hE : DecodeFrame SB)
    (hSB : ∀ m a, ssz_decode_value.rank m a ≤ 22 → SB m a ≤ 2 ^ (72 * 23)) : spec.Equal .x86_64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨fin, T', run, cl, G, R⟩ := core hE hSB e m a ent adm
  refine ⟨⟨fin, _, T', run, cl, rfl⟩, fun f' run' ex => ?_⟩
  obtain ⟨T'', run'', cl', hr⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
  subst hr
  exact ⟨G, R⟩

/-- The decode walk's rank-indexed bound fits within the 22 frames available at the call. -/
theorem decode_step_bound (m : Bytes) (a : Ssz.Contract.DecodeValue.Args)
    (hr : ssz_decode_value.rank m a ≤ 22) :
    ssz_decode_value.stepBound m a ≤ 2 ^ (72 * 23) := by
  unfold ssz_decode_value.stepBound
  apply Nat.pow_le_pow_right (by decide)
  omega

/-- The baseline guarantees follow from the checked decode paths and the depth induction. -/
theorem equal_of_decode_paths (paths : ssz_decode_value.Paths ssz_decode_value.stepBound) :
    spec.Equal .x86_64 stepBound machine :=
  equal_of_callee
    (equalB_of_W ssz_decode_value.storesIn
      (ssz_decode_value.equalW_of_body (ssz_decode_value.body_of_paths paths)))
    decode_step_bound

end Ssz.X86_64.DeSer
