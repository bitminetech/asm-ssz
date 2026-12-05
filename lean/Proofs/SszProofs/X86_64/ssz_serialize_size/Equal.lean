import SszProofs.X86_64.ssz_serialize_size.Tail
import SszProofs.Reference.EncodeComposes
import SszReference.Contract.ssz_serialize_size

/-! `ssz_serialize_size` on x86-64: the machine, the whole run, its guarantees and `equal`.

The run: ENTER 48 and the scratch size check (`BUFFER_TOO_SMALL` at label 80), SETUP_CTX,
TOP_SLOT, the cursor word 0, the measuring call of `ssz_encode_value` (through
`ssz_encode_value.equal`), the size word `24 + cursor.out`, LEAVE 48 and `ret`. The result
is closed through `EncodeComposes.serializeSize_iff_walk`. -/
namespace Ssz.X86_64.ssz_serialize_size
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SerializeSize Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved retI)
open Ssz.X86_64.ssz_hash_tree_root (u64_of_read)

def args (a : Args) : List Nat := [a.type, a.value, a.scratch, a.size]

/-- The x86-64 machine of `ssz_serialize_size`: the shared machine. -/
def machine : Ssz.Contract.Machine Args :=
  Machine.machine serialize_size args (spec.stackBound .x86_64) readable writable

/-- The shared arguments: the output buffer is `size`, 8 bytes. -/
def toG (a : Args) : SerTop.Args := ⟨a.type, a.value, a.scratch, a.size, 8⟩

/-- The step bound: 66 instructions of its own and the bound of `ssz_encode_value` at the
length of the walk's bytes and the nesting levels of the root type. -/
def stepBound (m : Bytes) (a : Args) : Nat :=
  66 + SerTop.SBF (SerTop.lenTop m (toG a)) (SerTop.lvTop m (toG a))

theorem setup_of {e : Env} {m : Bytes} {a : Args} (ent : spec.entry m a) (adm : machine.admissible e m a) :
    SerTop.Setup serialize_size e m (toG a) (readable m a) := by
  obtain ⟨A, hb⟩ := adm
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := ent
  exact ⟨t1, t2, t3, t4, Nat.le_refl 8, t5, t6, t7, t8, t9, fun p hp => hp, A, hb⟩

section
variable {e : Env} {m : Bytes} {a : Args} (h : SerTop.Setup serialize_size e m (toG a) (readable m a))
include h

/-- The whole run up to the `ret`. -/
theorem to_ret (hE : SerTop.CalleeEqual) (ent : spec.entry m a) :
    ∃ tr W n, SerTop.SPiece e m (toG a) (readable m a) e.cpu W tr n ∧ n + 1 ≤ stepBound m a ∧
      W.ms = none ∧ W.rip = pcOf serialize_size e.link (212 + 19) ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧ Saved e W.mem ∧
      (∀ p, ¬stack e p → ¬writable m a p → W.mem.read p = m p) ∧
      result m a (W.regs.get .rax).toNat W.mem.read := by
  have rm := h.room
  have e1 : (toG a).out = a.size := rfl
  have e2 : (toG a).scratch = a.scratch := rfl
  have e3 : (toG a).outN = 8 := rfl
  obtain ⟨tr0, u, p0, mu⟩ := h.head SerTop.sizeCode
  by_cases hs : scratchSize m a.scratch < (rootNode m a.type).scratch
  · rw [if_pos (show scratchSize m (toG a).scratch < (rootNode m (toG a).type).scratch from hs)] at mu
    obtain ⟨tr1, g, p1, ex, ga, gm⟩ := h.err SerTop.sizeCode mu
    obtain ⟨tr2, W, p2, l, rp, d, sp, sv, ax, mm⟩ := h.post SerTop.sizeCode ex
    refine ⟨_, W, _, (p0.append p1).append p2, by unfold stepBound; omega, l, rp, d, sp, sv,
      by rw [mm]; exact ex.saved, ?_, ?_⟩
    · intro p ns _; rw [mm, gm, mu.mem, h.keep0_M1 p ns, h.adm.memory]
    · rw [ax, ga]
      unfold result; rw [if_pos (by unfold scratchNeed; exact hs)]; rfl
  · rw [if_neg (show ¬scratchSize m (toG a).scratch < (rootNode m (toG a).type).scratch from hs)] at mu
    obtain ⟨tr1, v, p1, cv⟩ := h.ctx_part SerTop.sizeCode mu hs
    obtain ⟨tr2, w, p2, cw⟩ := h.to_call SerTop.sizeCode cv hs
    obtain ⟨bytes, ok, hbytes, hwalk, hwc, hext⟩ := CallSite.EncodeTop.top_enc m a.type a.value h.typed.1 h.typed.2
    have hlt : bytes.size ≤ 2 ^ 56 := by
      have hv : a.value + valueExtent m a.type a.value ≤ 2 ^ 56 := h.vend
      omega
    obtain ⟨tr3, f, k, hk, p3, cf⟩ := h.call_run SerTop.sizeCode SerTop.sizeCode.call hs w cw (Or.inl rfl) hE hbytes hwalk
      (fun h1 => absurd h1 (by decide)) (by omega) (fun h1 => absurd h1 (by decide))
    have svf : Saved e f.mem := fun p lo hi => by
      rw [cf.same p (Or.inl (by omega)) (by unfold SerTop.curN Within; omega) (fun h1 => absurd h1 (by decide))]
      exact cw.saved p lo hi
    have hl : SerTop.lenTop m (toG a) = bytes.size := by
      show (encodeWalk (descriptorAt m a.type) m (descriptorAt m a.type).root
        (Ssz.Reference.topSlot (descriptorAt m a.type) a.value)).size = bytes.size
      rw [hwalk]
    have hk' : k ≤ SerTop.SBF (SerTop.lenTop m (toG a)) (SerTop.lvTop m (toG a)) := by rw [hl]; exact hk
    obtain ⟨tr4, g0, p4, gl, gm, gr, gd, gz, gnz⟩ := h.chk SerTop.sizeCode cf.live cf.text cf.df cf.rip cf.rsp
    have hn : SerTop.lenTop m (toG a) = bytes.size := hl
    have hwalkR : serializeSizeWalk (descriptorAt m a.type) m a.value (scratchSize m a.scratch) =
        match EncodeComposes.verdict ok bytes with | .error c => .error c | .ok b => .ok (24 + b.size) := by
      have hn : nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root = rootNode m a.type := h.nodeRec_root
      unfold serializeSizeWalk
      rw [if_neg (by rw [hn]; exact hs), hwc]
      rfl
    have keep : ∀ p, ¬stack e p → ¬SerTop.W m (toG a) p → f.mem.read p = m p := by
      intro p ns nw
      rw [cf.same p (Or.inr ns) (fun q => ns (h.stack_frame p (by unfold SerTop.curN Within at q; omega)
          (by unfold SerTop.curN Within at q; omega))) (fun h1 => absurd h1 (by decide))]
      exact cw.keep p ns (fun x => nw (cw.xw p x))
    by_cases hok : ok = true
    · subst hok
      have ax0 : f.regs.get .rax = 0 := by
        have := cf.status
        rw [if_pos rfl] at this
        exact BitVec.eq_of_toNat_eq (by rw [this]; rfl)
      have c0 : HoldsU64 (fun p => g0.mem.read p) (SerTop.curN e) bytes.size := by
        have := cf.cur rfl; rw [Nat.zero_add] at this; rw [gm]; exact this
      obtain ⟨tr5, g, p5, ex, ga, gm'⟩ := h.size_tail bytes.size (by omega) gl (by rw [gm]; exact cf.text) gd
        (gz ax0) (by rw [gr]; exact cf.rsp) (by rw [gr, cf.regs .r15 (by simp [calleeSaved]), cw.r15]) c0
        (by rw [gm]; exact svf)
      obtain ⟨tr6, W, p6, l, rp, d, sp, sv, ax, mm⟩ := h.post SerTop.sizeCode ex
      refine ⟨_, W, _, ((((((p0.append p1).append p2).append p3).append p4).append p5).append p6),
        by unfold stepBound; omega, l, rp, d, sp, sv, by rw [mm]; exact ex.saved, ?_, ?_⟩
      · intro p ns nw
        have nw' : ¬Within a.size 8 p := fun q => nw (Or.inl q)
        unfold Within at nw'
        have o8 := h.outFit
        rw [mm, gm', gm, store_nat_outside _ _ (by exact o8) _ _ (by show p.toNat < a.size ∨ a.size + 8 ≤ p.toNat; omega)]
        exact keep p ns nw
      · rw [ax, ga, mm, gm', gm]
        show spec.result m a _ _
        rw [EncodeComposes.serializeSize_iff_walk m a ent, hwalkR]
        have o8 := h.outFit
        refine ⟨rfl, by omega, ?_⟩
        exact u64_of_read _ _ _ (by exact o8) (by omega) (by
          show (f.mem.writeSize .q (nv a.size) (nv (bytes.size + 24))).readSize .q (nv a.size) = _
          rw [load_store, Nat.add_comm])
    · have hok' : ok = false := by simpa using hok
      subst hok'
      have axn : f.regs.get .rax ≠ 0 := by
        intro z
        have := cf.status
        rw [z] at this
        simp [Status.RANGE] at this
      have ex : SerTop.Exit serialize_size e (SerTop.sizeCode.jE + 5) g0 :=
        ⟨gl, by rw [gm]; exact cf.text, gd, gnz axn, by rw [gr]; exact cf.rsp, by rw [gm]; exact svf⟩
      obtain ⟨tr6, W, p6, l, rp, d, sp, sv, ax, mm⟩ := h.post SerTop.sizeCode ex
      refine ⟨_, W, _, (((((p0.append p1).append p2).append p3).append p4).append p6),
        by unfold stepBound; omega, l, rp, d, sp, sv, by rw [mm]; exact ex.saved, ?_, ?_⟩
      · intro p ns nw
        rw [mm, gm]; exact keep p ns nw
      · rw [ax, gr]
        show spec.result m a _ _
        rw [EncodeComposes.serializeSize_iff_walk m a ent, hwalkR]
        have := cf.status
        simp only [Bool.false_eq_true, if_false] at this
        simp only [EncodeComposes.verdict, Bool.false_eq_true, if_false]
        exact this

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
    P.run.append (one_run serialize_size SerTop.sizeCode.member e.link (212 + 19) retI SerTop.sizeCode.l_ret W pW lW tW)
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

/-- **`ssz_serialize_size` meets its contract on x86-64**, given the `equal` statement of
`ssz_encode_value` (`SerTop.CalleeEqual`, which `ssz_encode_value.equal` states). -/
theorem equal_of_callee (hE : SerTop.CalleeEqual) : spec.Equal .x86_64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨fin, T', run, cl, G, R⟩ := core hE e m a ent adm
  refine ⟨⟨fin, _, T', run, cl, rfl⟩, fun f' run' ex => ?_⟩
  obtain ⟨T'', run'', cl', hr⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run cl run'' cl'
  subst hr
  exact ⟨G, R⟩

end Ssz.X86_64.ssz_serialize_size
