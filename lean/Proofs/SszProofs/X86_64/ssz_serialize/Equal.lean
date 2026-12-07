import SszProofs.X86_64.ssz_serialize.Fin
import SszProofs.Reference.EncodeComposes
import SszReference.Contract.ssz_serialize

/-! `ssz_serialize` on x86-64: the machine, the whole run, its guarantees and `equal`.

The run: ENTER 48 and the scratch size check, SETUP_CTX, TOP_SLOT, the measuring call of
`ssz_encode_value`, the output size check (`BUFFER_TOO_SMALL` when
`serialized.size < 24 + n`), the header words, `ctx.write = 1`, the writing call with
`cursor.out = serialized + 24`, LEAVE 48 and `ret`. Both calls go through
the callee's contract `equal` (the hypothesis `SerTop.CalleeEqual`); a refusing measure pass
(`RANGE`) leaves at once with its status. The result is closed through
`EncodeComposes.serialize_iff_walk`. -/
namespace Ssz.X86_64.ssz_serialize
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Serialize Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved retI)
open Ssz.X86_64.ssz_hash_tree_root (u64_of_read read_same)

def args (a : Args) : List Nat := [a.type, a.value, a.scratch, a.serialized]

/-- The x86-64 machine of `ssz_serialize`: the shared machine. -/
def machine : Ssz.Contract.Machine Args :=
  Machine.machine serialize args (spec.stackBound .x86_64) readable writable

/-- The shared arguments: the output buffer is `serialized`, `serialized.size` bytes. -/
def toG (m : Bytes) (a : Args) : SerTop.Args := ⟨a.type, a.value, a.scratch, a.serialized, outSize m a⟩

/-- The step bound: 80 instructions of its own and twice the bound of `ssz_encode_value` at
the encoding length and the nesting levels of the root type. -/
def stepBound (m : Bytes) (a : Args) : Nat :=
  80 + 2 * SerTop.SBF (SerTop.lenTop m (toG m a)) (SerTop.lvTop m (toG m a))

theorem setup_of {e : Env} {m : Bytes} {a : Args} (ent : spec.entry m a) (adm : machine.admissible e m a) :
    SerTop.Setup serialize e m (toG m a) (readable m a) := by
  obtain ⟨A, hb⟩ := adm
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := ent
  refine ⟨t1, t2, t3, ?_, t4, t6, t7, t8, t9, t10, fun p hp => ?_, A, hb⟩
  · show a.serialized + outSize m a ≤ 2 ^ 64; omega
  · rcases hp with q | q | q
    · exact Or.inl q
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr (Or.inl q))

section
variable {e : Env} {m : Bytes} {a : Args} (h : SerTop.Setup serialize e m (toG m a) (readable m a))
include h

/-- The whole run up to the `ret`. -/
theorem to_ret (hE : SerTop.CalleeEqual) (ent : spec.entry m a) :
    ∃ tr W n, SerTop.SPiece e m (toG m a) (readable m a) e.cpu W tr n ∧ n + 1 ≤ stepBound m a ∧
      W.ms = none ∧ W.rip = pcOf serialize e.link (262 + 19) ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧ Saved e W.mem ∧
      (∀ p, ¬stack e p → ¬writable m a p → W.mem.read p = m p) ∧
      result m a (W.regs.get .rax).toNat W.mem.read := by
  have rm := h.room
  have oF := h.outFit
  have e1 : (toG m a).out = a.serialized := rfl
  have e2 : (toG m a).scratch = a.scratch := rfl
  have e3 : (toG m a).outN = outSize m a := rfl
  have e4 : (toG m a).type = a.type := rfl
  obtain ⟨tr0, u, p0, mu⟩ := h.head serCode
  by_cases hs : scratchSize m a.scratch < (rootNode m a.type).scratch
  · rw [if_pos (show scratchSize m (toG m a).scratch < (rootNode m (toG m a).type).scratch from hs)] at mu
    obtain ⟨tr1, g, p1, ex, ga, gm⟩ := h.err serCode mu
    obtain ⟨tr2, W, p2, l, rp, d, sp, sv, ax, mm⟩ := h.post serCode ex
    refine ⟨_, W, _, (p0.append p1).append p2, by unfold stepBound; omega, l, rp, d, sp, sv,
      by rw [mm]; exact ex.saved, ?_, ?_⟩
    · intro p ns _; rw [mm, gm, mu.mem, h.keep0_M1 p ns, h.adm.memory]
    · rw [ax, ga]
      unfold result; rw [if_pos (by unfold scratchNeed; exact hs)]; rfl
  · rw [if_neg (show ¬scratchSize m (toG m a).scratch < (rootNode m (toG m a).type).scratch from hs)] at mu
    obtain ⟨tr1, v, p1, cv⟩ := h.ctx_part serCode mu hs
    obtain ⟨tr2, w, p2, cw⟩ := h.to_call serCode cv hs
    obtain ⟨bytes, ok, hbytes, hwalk, hwc, hext⟩ := CallSite.EncodeTop.top_enc m a.type a.value h.typed.1 h.typed.2
    have hlt : bytes.size ≤ 2 ^ 56 := by
      have hv : a.value + valueExtent m a.type a.value ≤ 2 ^ 56 := h.vend
      omega
    obtain ⟨tr3, f, k, hk, p3, cf⟩ := h.call_run serCode serCode.call hs w cw (Or.inl rfl) hE hbytes hwalk
      (fun h1 => absurd h1 (by decide)) (by omega) (fun h1 => absurd h1 (by decide))
    have hl : SerTop.lenTop m (toG m a) = bytes.size := by
      show (encodeWalk (descriptorAt m a.type) m (descriptorAt m a.type).root
        (Ssz.Reference.topSlot (descriptorAt m a.type) a.value)).size = bytes.size
      rw [hwalk]
    have hk' : k ≤ SerTop.SBF (SerTop.lenTop m (toG m a)) (SerTop.lvTop m (toG m a)) := by rw [hl]; exact hk
    have hn : nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root = rootNode m a.type := h.nodeRec_root
    have hs' : ¬scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch := by
      rw [hn]; exact hs
    obtain ⟨trc, g0, pc, gl, gm0, gr0, gd0, gz, gnz⟩ := h.chk serCode cf.live cf.text cf.df cf.rip cf.rsp
    by_cases hok : ok = true
    swap
    · -- the measuring pass refused
      have hok' : ok = false := by simpa using hok
      subst hok'
      have axn : f.regs.get .rax ≠ 0 := by
        intro z
        have := cf.status
        rw [z] at this
        simp [Status.RANGE] at this
      have svf : Saved e f.mem := fun p lo hi => by
        rw [cf.same p (Or.inl (by omega)) (by unfold SerTop.curN Within; omega) (fun h1 => absurd h1 (by decide))]
        exact cw.saved p lo hi
      have ex : SerTop.Exit serialize e (serCode.jE + 5) g0 :=
        ⟨gl, by rw [gm0]; exact cf.text, gd0, gnz axn, by rw [gr0]; exact cf.rsp, by rw [gm0]; exact svf⟩
      obtain ⟨tr6, W, p6, l, rp, d, sp, sv, ax, mm⟩ := h.post serCode ex
      refine ⟨_, W, _, (((((p0.append p1).append p2).append p3).append pc).append p6),
        by unfold stepBound; omega, l, rp, d, sp, sv, by rw [mm]; exact ex.saved, ?_, ?_⟩
      · intro p ns nw
        rw [mm, gm0, cf.same p (Or.inr ns) (fun q => ns (h.stack_frame p (by unfold SerTop.curN Within at q; omega)
          (by unfold SerTop.curN Within at q; omega))) (fun h1 => absurd h1 (by decide))]
        exact cw.keep p ns (fun x => nw (cw.xw p x))
      · rw [ax, gr0]
        show spec.result m a _ _
        rw [EncodeComposes.serialize_iff_walk m a ent]
        have := cf.status
        simp only [Bool.false_eq_true, if_false] at this
        simp only [serializeWalk, if_neg hs', hwc, EncodeComposes.verdict, Bool.false_eq_true, if_false]
        exact this
    subst hok
    have ax0 : f.regs.get .rax = 0 := by
      have := cf.status
      rw [if_pos rfl] at this
      exact BitVec.eq_of_toNat_eq (by rw [this]; rfl)
    have m2 := (Setup'.after1 h hs cw cf).shift gl gm0 gr0 gd0 (gz ax0)
    have hR8 : ∀ j < 8, readable m a (nv ((toG m a).out + j)) := fun j hj =>
      Or.inr (Or.inr (Or.inr (SerTop.within_nv (show a.serialized + 8 ≤ 2 ^ 64 by
        have := h.outN8; have := h.outFit; simp only [toG] at *; omega) hj)))
    have notCur : ∀ p, ¬stack e p → ¬Within (SerTop.curN e) 8 p := fun p ns q =>
      ns (h.stack_frame p (by unfold SerTop.curN Within at q; omega) (by unfold SerTop.curN Within at q; omega))
    rcases Setup'.mid h hs hR8 rfl (by omega) m2 with ⟨big, tr4, g, p4, gl, gp, gs, gd, gm, gt⟩ |
      ⟨fit, tr4, g, p4, m3, g13⟩
    · -- the output buffer is too small
      obtain ⟨tr5, g2, p5, ex, ga, gm2⟩ := Setup'.err_at h gl gt gd gp gs (by rw [gm]; exact m2.saved)
      obtain ⟨tr6, W, p6, l, rp, d, sp, sv, ax, mm⟩ := h.post serCode ex
      refine ⟨_, W, _, ((((((p0.append p1).append p2).append p3).append pc).append p4).append p5).append p6,
        by unfold stepBound; omega, l, rp, d, sp, sv, by rw [mm]; exact ex.saved, ?_, ?_⟩
      · intro p ns nw
        rw [mm, gm2, gm, m2.keep p ns (fun q => nw (h.ctx_w hs p q))]
      · rw [ax, ga]
        show spec.result m a _ _
        rw [EncodeComposes.serialize_iff_walk m a ent]
        have big' : outSize m a < 24 + bytes.size := by have := big; simp only [toG] at this; omega
        simp only [serializeWalk, if_neg hs', hwc, EncodeComposes.verdict, if_true, if_pos big']
        rfl
    · -- the writing call
      have fit' : bytes.size + 24 ≤ outSize m a := fit
      obtain ⟨tr5, w2, p5, cw2, w8, w16⟩ := Setup'.hdr h hs (by omega) fit m3 g13
      obtain ⟨tr6, f2, k2, hk2, p6, cf2⟩ := h.call_run serCode site2 hs w2 cw2 (Or.inr rfl) hE hbytes hwalk
        (fun _ => rfl) (by show a.serialized + 24 + bytes.size < 2 ^ 64; have := ent.2.2.2.2.1; omega)
        (fun _ => ⟨by show a.serialized ≤ a.serialized + 24; omega,
          by show a.serialized + 24 + bytes.size ≤ a.serialized + outSize m a; omega⟩)
      have outIn : ∀ p, Within (a.serialized + 24) bytes.size p → writable m a p := fun p q =>
        Or.inl (by unfold Within at q ⊢; omega)
      have sv2 : Saved e f2.mem := fun p lo hi => by
        have st := h.stack_frame p (by omega) hi
        rw [cf2.same p (Or.inl (by omega)) (by unfold SerTop.curN Within; omega)
          (fun _ q => h.writable_not_stack (outIn p q) st)]
        exact cw2.saved p lo hi
      obtain ⟨tr7, g3, p7, ex, ga, gm3⟩ := Setup'.fin2 h cf2.live cf2.text cf2.df cf2.rip cf2.rsp sv2
      obtain ⟨tr8, W, p8, l, rp, d, sp, sv, ax, mm⟩ := h.post serCode ex
      have hk2' : k2 ≤ SerTop.SBF (SerTop.lenTop m (toG m a)) (SerTop.lvTop m (toG m a)) := by
        rw [hl]; exact hk2
      -- bytes of `serialized` before the encoding: the callee left them as `w2` had them
      have pre (p : Val) (lo : a.serialized ≤ p.toNat) (hi : p.toNat < a.serialized + 24) :
          f2.mem.read p = w2.mem.read p := by
        have ns : ¬stack e p := fun st => h.writable_not_stack (Or.inl (by
          show a.serialized ≤ p.toNat ∧ p.toNat < a.serialized + outSize m a; omega)) st
        exact cf2.same p (Or.inr ns) (notCur p ns) (fun _ q => by unfold Within at q; omega)
      refine ⟨_, W, _, ((((((((p0.append p1).append p2).append p3).append pc).append p4).append p5).append p6).append p7).append p8,
        by unfold stepBound; omega, l, rp, d, sp, sv, by rw [mm]; exact ex.saved, ?_, ?_⟩
      · intro p ns nw
        rw [mm, gm3, cf2.same p (Or.inr ns) (notCur p ns) (fun _ q => nw (outIn p q))]
        exact cw2.keep p ns (fun q => nw (cw2.xw p q))
      · rw [ax, ga, mm, gm3]
        show spec.result m a _ _
        rw [EncodeComposes.serialize_iff_walk m a ent]
        have small' : ¬outSize m a < 24 + bytes.size := by omega
        simp only [serializeWalk, if_neg hs', hwc, EncodeComposes.verdict, if_true, if_neg small']
        have oN := h.outN8
        have apOS := h.apOS
        unfold Apart at apOS
        obtain ⟨s256, sfit, s8⟩ := h.scr_big hs
        have ft : a.serialized + outSize m a ≤ 2 ^ 64 := h.outFit
        have hw0 : ∀ i < 8, f2.mem.read (nv (a.serialized + i)) = m (nv (a.serialized + i)) := by
          intro i hi
          have lt : a.serialized + i < 2 ^ 64 := by omega
          have ns : ¬stack e (nv (a.serialized + i)) := fun st => h.writable_not_stack (Or.inl (by
            show a.serialized ≤ (nv (a.serialized + i)).toNat ∧ (nv (a.serialized + i)).toNat < a.serialized + outSize m a
            rw [toNat_ofNat_lt lt]; omega)) st
          rw [pre _ (by rw [toNat_ofNat_lt lt]; omega) (by rw [toNat_ofNat_lt lt]; omega)]
          apply cw2.keep _ ns
          intro q
          rcases q with q | q
          · unfold SerTop.CtxBytes Within at q; rw [toNat_ofNat_lt lt] at q; omega
          · unfold Within at q; rw [toNat_ofNat_lt lt] at q; omega
        have rf (x v : Nat) (lo : a.serialized ≤ x) (hi : x + 8 ≤ a.serialized + 24) (hv : v < 2 ^ 64)
            (hr : w2.mem.readSize .q (nv x) = nv v) : HoldsU64 (fun p => f2.mem.read p) x v := by
          refine ⟨hv, u64_of_read _ _ _ (by omega) hv ?_⟩
          rw [read_same x (by omega) (fun j hj => pre _ (by rw [toNat_ofNat_lt (by omega)]; omega)
            (by rw [toNat_ofNat_lt (by omega)]; omega))]
          exact hr
        refine ⟨rfl, ?_, rf _ _ (by omega) (by omega) (by decide) w8, rf _ _ (by omega) (by omega) (by omega) w16,
          cf2.out rfl rfl⟩
        show u64At (fun p => f2.mem.read p) a.serialized = u64At m a.serialized
        exact Frame.u64At_same (fun i hi => hw0 i hi)

end

/-- One finished run with the guarantees and the return ABI from an admissible entry. -/
theorem core (hE : SerTop.CalleeEqual) (e : Env) (m : Bytes) (a : Args) (ent : spec.entry m a) (adm : machine.admissible e m a) :
    ∃ fin T', Ssz.X86_64.Run e.link e.cpu T' fin ∧ closes 0 T' = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e fin T') ∧ Returned e fin := by
  have h := setup_of ent adm
  obtain ⟨tr, W, n, P, hn, lW, pW, dW, rW, sW, svW, kW, resW⟩ := to_ret h hE ent
  have room := h.room
  have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [rW, h.return_read svW]
  have stR : X86.step retI W = _ := ret_step W lW 1 (by rw [ra]; exact h.adm.returnCanonical)
  have tW : TextLoaded e.link W.mem := h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    have ns : ¬stack e p := fun st => (h.adm.stackApart p st).1 c
    exact (kW p ns (fun w => h.adm.dataApart p w c)).trans (h.adm.memory p).symm)
  have run : Ssz.X86_64.Run e.link e.cpu (tr ++ [(W.rip, retI)]) (X86.step retI W) :=
    P.run.append (one_run serialize serCode.member e.link (262 + 19) retI serCode.l_ret W pW lW tW)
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
    · have := P.safe true p hp; simp only [SerTop.Allowed, if_true] at this; exact this
    · exact absurd hp (ret_none true p)
  · intro p hp
    rw [show (project e fin T').reads = dataBytes e false (observe e.cpu (T'.map Prod.snd)) from rfl, obs,
      dataBytes_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have nc := (mem_dataBytes hp).2.2
      have := P.safe false p hp; simp only [SerTop.Allowed, Bool.false_eq_true, if_false] at this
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
      show c ∈ ["ssz_encode_value"]
      rw [show c = "ssz_encode_value" from this]; simp
    · simp [Machine.calls, callName, retI] at hc
  · show stackUse e (observe e.cpu (T'.map Prod.snd)) ≤ 1840
    apply stackUse_le
    intro x hx
    rw [obs] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact P.depth x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      simp only
      rw [rW, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 by bv_omega]
      show (8 : Val).toNat ≤ 1840; decide
  · show T'.length ≤ stepBound m a
    rw [← hT', List.length_append, P.len]; simp only [List.length_singleton]; exact hn

/-- **`ssz_serialize` meets its contract on x86-64**, given the `equal` statement of
`ssz_encode_value` (`SerTop.CalleeEqual`, which `ssz_encode_value.equal` states). -/
theorem equal_of_callee (hE : SerTop.CalleeEqual) : spec.Equal .x86_64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨fin, T', run, cl, G, R⟩ := core hE e m a ent adm
  refine ⟨⟨fin, _, T', run, cl, rfl⟩, fun f' run' ex => ?_⟩
  obtain ⟨T'', run'', cl', hr⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
  subst hr
  exact ⟨G, R⟩

end Ssz.X86_64.ssz_serialize
