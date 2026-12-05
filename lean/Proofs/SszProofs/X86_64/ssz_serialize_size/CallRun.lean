import SszProofs.X86_64.ssz_serialize_size.CallMem

/-! A call of `ssz_encode_value` on the caller's value as a piece (`MerkleRec.call_piece`
with the callee's contract `equal`, taken as the hypothesis `CalleeEqual`), and the state
after it (`AfterCall`): the status the reference gives (`OK`, or `RANGE` on a refusal); when
it accepts, `cursor.out` moved by the encoding length and the encoding at `o` when
`ctx.write` is 1; every other byte of the frame and off the stack kept. The callee's step
bound is `SBF (encoded length) (levels of the root type)`. -/
namespace Ssz.X86_64.SerTop
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 MerkleRec Ssz.Reference Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same apart_of zero_table zero_end)

/-- The callee's step bound: 128 × (2 × levels × length + 1). -/
def SBF (len L : Nat) : Nat := 128 * (2 * L * len + 1)

/-- The hypothesis on the callee: the `equal` statement of `ssz_encode_value` on x86-64, with
the step bound `SBF (encoded length) (levels)`. `ssz_encode_value.equal` is this statement. -/
abbrev CalleeEqual : Prop :=
  Ssz.Contract.EncodeValue.spec.Equal .x86_64
    (fun m a => SBF (Ssz.Contract.EncodeValue.encodedLength m a) (ssz_encode_value.lv m a)) ssz_encode_value.machine

/-- The length of the walk's bytes of the caller's value (the encoding length when the
reference accepts). -/
def lenTop (m : Bytes) (a : Args) : Nat :=
  (encodeWalk (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlot (descriptorAt m a.type) a.value)).size

/-- The nesting levels of the root type. -/
def lvTop (m : Bytes) (a : Args) : Nat :=
  CallSite.Measure.levelsOf (descriptorAt m a.type) (descriptorAt m a.type).root

/-- The arguments of the call. -/
abbrev cargs (m : Bytes) (a : Args) (e : Env) : Ssz.Contract.EncodeValue.Args :=
  CallSite.EncodeTop.encArgs m a.type a.scratch (slN e) (curN e)

/-- The state after a call at `j` with `ctx.write = wr`, `cursor.out = o`, walk bytes `bytes`
and the reference's verdict `ok`. -/
structure AfterCall (r : Routine) (e : Env) (j wr o : Nat) (ok : Bool) (bytes : ByteArray) (u f : Cpu) : Prop where
  live : f.ms = none
  text : TextLoaded e.link f.mem
  df : f.flags.df = false
  rip : f.rip = pcOf r e.link (j + 5)
  rsp : f.regs.get .rsp = SP e
  regs : ∀ g ∈ calleeSaved, f.regs.get g = u.regs.get g
  cur : ok = true → HoldsU64 (fun p => f.mem.read p) (curN e) (o + bytes.size)
  out : ok = true → wr = 1 → HoldsBytes (fun p => f.mem.read p) o bytes
  same : ∀ p, ((e.cpu.regs.get .rsp).toNat - 104 ≤ p.toNat ∨ ¬stack e p) → ¬Within (curN e) 8 p →
    (wr = 1 → ¬Within o bytes.size p) → f.mem.read p = u.mem.read p
  /-- The callee's contract result at its call memory, for the status it returned. -/
  callee : ∃ (mc : Bytes) (ca : Ssz.Contract.EncodeValue.Args), Ssz.Contract.EncodeValue.entry mc ca ∧
    Ssz.Contract.EncodeValue.result mc ca (f.regs.get .rax).toNat (fun p => f.mem.read p)
  /-- The status: `OK` when the reference accepts, else `RANGE`. -/
  status : (f.regs.get .rax).toNat = if ok = true then Status.OK else Status.RANGE

/-- The callee's encoded length at the call memory is the length of the walk's bytes of the
caller's value. -/
theorem enc_len {m m' : Bytes} {type value scratch sl c : Nat} (hv : DescriptorValid m type)
    (hx : ∃ x, ValueValid m type value x) (hs : CallSite.EncodeTop.TopCall m m' type value scratch sl c)
    {bytes : ByteArray}
    (hwalk : encodeWalk (descriptorAt m type) m (descriptorAt m type).root
      (Ssz.Reference.topSlot (descriptorAt m type) value) = bytes) :
    Ssz.Contract.EncodeValue.encodedLength m' (CallSite.EncodeTop.encArgs m type scratch sl c) = bytes.size := by
  obtain ⟨x, hx⟩ := hx
  have hr : (descriptorAt m type).root < (descriptorAt m type).nodesCount := hv.2.2.2.2.2.2.2.1
  have hts := CallSite.EncodeTop.topSlot_eq m type value hr
  have hA := Frame.topAgree hs.valid hx hs.desc hs.val
  rw [← hts] at hA
  have hS := hA.same
  have hni : Ssz.Contract.EncodeValue.nodeIndex m' (CallSite.EncodeTop.encArgs m type scratch sl c) =
      (descriptorAt m type).root := by
    show (descriptorAt m' type).nodeIndex ((descriptorAt m type).nodeAddr (descriptorAt m type).root) = _
    rw [Frame.nodeIndex_same hS, MerkleLevels.nodeIndex_nodeAddr]
  have hsr : Ssz.Contract.EncodeValue.slotRef m' (CallSite.EncodeTop.encArgs m type scratch sl c) =
      topSlot (descriptorAt m type) value := hs.slot
  have hD : Ssz.Contract.EncodeValue.D m' (CallSite.EncodeTop.encArgs m type scratch sl c) = descriptorAt m' type := rfl
  unfold Ssz.Contract.EncodeValue.encodedLength
  rw [hni, hsr, hD, Frame.encodeWalk_frame hA, hwalk]

namespace Setup
variable {r : Routine} {e : Env} {m : Bytes} {a : Args} {R : Address → Prop} (h : Setup r e m a R)
include h

theorem mc_ctx {X : Address → Prop} {j wr o : Nat} (S : Site r j) (hb : Big m a) (w : Cpu) (c : AtCall r e m a X j wr o w) :
    CtxWords e m a wr (X86.step (callI S.dc) w).mem := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  exact c.ctx.transfer (by omega) (fun p cb => by
    have ns : ¬stack e p := fun s' => h.writable_not_stack (h.ctx_w hb p cb) s'
    exact h.mc_off S w c p ns)

theorem mc_write {X : Address → Prop} {j wr o : Nat} (S : Site r j) (hb : Big m a) (w : Cpu) (c : AtCall r e m a X j wr o w)
    (hw : wr = 0 ∨ wr = 1) : ctxWrite (mcOf S.dc w) (a.scratch + scrCtx) = wr := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  unfold ctxWrite scrCtx
  exact u64_of_read _ _ _ (by omega) (by rcases hw with rfl | rfl <;> decide) (h.mc_ctx S hb w c).write

theorem mc_zero {X : Address → Prop} {j wr o : Nat} (S : Site r j) (hb : Big m a) (w : Cpu) (c : AtCall r e m a X j wr o w) :
    ctxZero (mcOf S.dc w) (a.scratch + scrCtx) = e.link.base.toNat + zeroHashesOffset := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have t := h.adm.valid.text
  have ze := zero_end
  unfold ctxZero scrCtx
  exact u64_of_read _ _ _ (by omega) (by omega) (h.mc_ctx S hb w c).zero

theorem mc_cur {X : Address → Prop} {j wr o : Nat} (S : Site r j) (w : Cpu) (c : AtCall r e m a X j wr o w) (ho : o < 2 ^ 64) :
    HoldsU64 (mcOf S.dc w) (curN e) o := by
  have rm := h.room
  refine ⟨ho, u64_of_read _ _ _ (by unfold curN; omega) ho ?_⟩
  rw [h.call_step_eq S w c, rd_over _ (curN e) ((e.cpu.regs.get .rsp).toNat - 112) _ (by unfold curN; omega)
    (by omega) (by unfold curN; omega)]
  exact c.cur

set_option maxHeartbeats 800000 in
/-- The call at `j` as a piece, and the state after it, with the callee's run, admissible
entry and contract entry (for the public trace). -/
theorem call_run_x {X : Address → Prop} {j wr o : Nat} (C : TopCode r) (S : Site r j) (hb : Big m a) (w : Cpu) (c : AtCall r e m a X j wr o w)
    (hw : wr = 0 ∨ wr = 1) {bytes : ByteArray} {ok : Bool} (hE : CalleeEqual)
    (hbytes : encodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = Ssz.Proofs.Reference.EncodeComposes.verdict ok bytes)
    (hwalk : encodeWalk (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = bytes)
    (hwok : wr = 1 → ok = true) (room : o + bytes.size < 2 ^ 64)
    (hO : wr = 1 → a.out ≤ o ∧ o + bytes.size ≤ a.out + a.outN) :
    ∃ tr f k, k ≤ SBF bytes.size (lvTop m a) ∧ SPiece e m a R w f tr (1 + k) ∧
      AfterCall r e j wr o ok bytes w f ∧
      ∃ trace, tr = (w.rip, callI S.dc) :: trace ∧ trace.length = k ∧
        Exec (cenv e S.dc w) f (project (cenv e S.dc w) f trace) ∧
        ssz_encode_value.machine.admissible (cenv e S.dc w) (mcOf S.dc w) (cargs m a e) ∧
        Ssz.Contract.EncodeValue.entry (mcOf S.dc w) (cargs m a e) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  have al := h.aligned
  have st := h.call_step_eq S w c
  have hs := h.stack_setup S hb w c hw
  have T := CallSite.EncodeTop.topCall_of h.typed.1 h.typed.2 h.scr.1 hb hs
  have hwrite := h.mc_write S hb w c hw
  have hzero := h.mc_zero S hb w c
  have hcur := h.mc_cur S w c (by omega)
  have hwr1 : ctxWrite (mcOf S.dc w) (a.scratch + scrCtx) = 1 →
      Ssz.Contract.L0.ApartFromShared (mcOf S.dc w) (a.scratch + scrCtx) a.type o bytes.size ∧ Apart o bytes.size (slN e) 32 ∧
        Apart o bytes.size (curN e) 16 ∧ ∀ p, valueBytes m a.type a.value p → ¬Within o bytes.size p := fun h1 => by
    rw [hwrite] at h1
    obtain ⟨o1, o2⟩ := hO h1
    exact CallSite.EncodeTop.write_apart h.typed.1 h.scr.1 hb hs o1 o2 h.apOI.1 h.apOS h.apOI.2
  obtain ⟨ent, res, incl, inclW⟩ := CallSite.EncodeTop.encodeTop_call T hbytes hwalk hcur room (fun h1 => hwok (by rw [hwrite] at h1; exact h1)) hwr1
  have t := h.adm.valid.text
  have ze := zero_end
  have sN : slN e = (e.cpu.regs.get .rsp).toNat - 104 := rfl
  have cN : curN e = (e.cpu.regs.get .rsp).toNat - 72 := rfl
  have zc : ∀ p, Within (ctxZero (mcOf S.dc w) (a.scratch + scrCtx)) (65 * 32) p → code e.link p := by
    intro p hp
    rw [hzero] at hp
    unfold Within at hp
    left
    rw [BitVec.toNat_sub]
    have bl := e.link.base.isLt
    rw [show 2 ^ 64 - e.link.base.toNat + p.toNat = (p.toNat - e.link.base.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  -- the callee's readable and writable bytes, from the caller's
  have rdOk : ∀ p, Ssz.Contract.EncodeValue.readable (mcOf S.dc w) (cargs m a e) p →
      R p ∨ W m a p ∨ Within (slN e) 32 p ∨ Within (curN e) 16 p ∨ code e.link p := by
    intro p hp
    rcases incl p hp with q | q | q | q | q | q
    · exact Or.inl (h.hR _ (Or.inl q))
    · exact Or.inl (h.hR _ (Or.inr (Or.inl q)))
    · right; left; right; show Within a.scratch (scratchSize m a.scratch) p
      unfold scrSha at q; unfold Within at q ⊢; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (zc p q))))
    · exact Or.inr (Or.inr (Or.inl q))
    · exact Or.inr (Or.inr (Or.inr (Or.inl q)))
  have wrOk : ∀ p, Ssz.Contract.EncodeValue.writable (mcOf S.dc w) (cargs m a e) p → Within (curN e) 8 p ∨ W m a p := by
    intro p hp
    rcases inclW p hp with q | ⟨h1, q⟩
    · exact Or.inl q
    · rw [hwrite] at h1
      obtain ⟨o1, o2⟩ := hO h1
      right; left; unfold Within at q ⊢; omega
  have slotStack : ∀ p, Within (slN e) 32 p → stack e p := fun p q => by
    unfold Within at q; exact h.stack_frame p (by omega) (by omega)
  have curStack : ∀ p, Within (curN e) 16 p → stack e p := fun p q => by
    unfold Within at q; exact h.stack_frame p (by omega) (by omega)
  have g (q : GPR) (hq : q ≠ .rsp) : (cenv e S.dc w).cpu.regs.get q = w.regs.get q := by
    show (X86.step (callI S.dc) w).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
  have code_same : ∀ p, code e.link p → (X86.step (callI S.dc) w).mem.read p = e.cpu.mem.read p :=
    fun p hc => h.mc_code S w c p hc
  have adm : Admissible encode_value (ssz_encode_value.args (cargs m a e))
      (Ssz.Contract.EncodeValue.readable (mcOf S.dc w) (cargs m a e))
      (Ssz.Contract.EncodeValue.writable (mcOf S.dc w) (cargs m a e)) (cenv e S.dc w) (mcOf S.dc w) := {
      valid := h.adm.valid
      loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
      live := by show (X86.step (callI S.dc) w).ms = none; rw [st]; exact c.live
      pc := by show (X86.step (callI S.dc) w).rip = _; rw [st]; exact encode_pc e.link
      memory := fun _ => rfl
      argCount := by simp [ssz_encode_value.args]
      argFit := by
        have rl : rootAddr m a < 2 ^ 64 := by omega
        intro x hx
        simp only [ssz_encode_value.args, CallSite.EncodeTop.encArgs, scrCtx, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> omega
      argValues := by
        intro i hi
        match i, hi with
        | 0, _ => show (cenv e S.dc w).cpu.regs.get .rdi = nv (a.scratch + scrCtx); rw [g _ (by decide), c.rdi]; rfl
        | 1, _ => show (cenv e S.dc w).cpu.regs.get .rsi = nv (rootAddr m a); rw [g _ (by decide), c.rsi]
        | 2, _ => show (cenv e S.dc w).cpu.regs.get .rdx = nv (slN e); rw [g _ (by decide), c.rdx]; rfl
        | 3, _ => show (cenv e S.dc w).cpu.regs.get .rcx = nv (curN e); rw [g _ (by decide), c.rcx]
      direction := by show (X86.step (callI S.dc) w).flags.df = false; rw [st]; exact c.df
      aligned := by rw [h.cenv_rsp S w c, toNat_ofNat_lt (by omega)]; omega
      stackFits := by rw [h.cenv_rsp S w c, toNat_ofNat_lt (by omega)]; show 1728 ≤ _ ∧ _; omega
      returnCanonical := by
        show canonical ((X86.step (callI S.dc) w).mem.readSize .q ((X86.step (callI S.dc) w).regs.get .rsp)) = true
        rw [st]; simp only [Regs.get_set_same]; rw [load_store]
        exact pcOf_canonical r C.member e.link h.adm.valid _ S.lt
      stackApart := by
        intro p hp
        have cs' := h.cstack_sub S w c p hp
        have pr := (h.cstack_iff S w c p).mp hp
        refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => ?_⟩
        · rcases rdOk p rd with q | q | q | q | q
          · exact h.readable_not_stack q cs'
          · exact h.writable_not_stack q cs'
          · unfold Within at q; omega
          · unfold Within at q; omega
          · exact h.code_not_stack q cs'
        · rcases wrOk p wr with q | q
          · unfold Within at q; omega
          · exact h.writable_not_stack q cs'
      dataApart := fun p wr hc => by
        rcases wrOk p wr with q | q
        · exact h.code_not_stack hc (curStack p (by unfold Within at q ⊢; omega))
        · exact h.adm.dataApart p q hc
      codePerm := h.adm.codePerm
      stackPerm := fun p hp => h.adm.stackPerm p (h.cstack_sub S w c p hp)
      readPerm := fun p rd => by
        rcases rdOk p rd with q | q | q | q | q
        · exact h.adm.readPerm p q
        · exact (h.adm.writePerm p q).1
        · exact (h.adm.stackPerm p (slotStack p q)).1
        · exact (h.adm.stackPerm p (curStack p q)).1
        · exact (h.adm.codePerm p q).1
      writePerm := fun p hp => by
        rcases wrOk p hp with q | q
        · exact h.adm.stackPerm p (curStack p (by unfold Within at q ⊢; omega))
        · exact h.adm.writePerm p q }
  have eq := (LocalCall.equal_iff _ _ _ _).mp hE _ _ ent
  have text0 : TextLoaded e.link w.mem := h.adm.loaded.text.frame (fun p hp => by
    have cd : code e.link p := Or.inl hp
    rw [c.keep p (h.code_not_stack cd) (fun x => h.adm.dataApart p (c.xw p x) cd), h.adm.memory])
  have fetched := fetch_listed r C.member e.link j (callI S.dc) S.l_call w c.rip c.live text0
  have ra : (cenv e S.dc w).cpu.mem.readSize .q ((cenv e S.dc w).cpu.regs.get .rsp) = pcOf r e.link (j + 5) := by
    show (X86.step (callI S.dc) w).mem.readSize .q ((X86.step (callI S.dc) w).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenv e S.dc w).cpu.mem.readSize .q ((cenv e S.dc w).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ i, fetchLinked e.link t = some i → Crypto.X86_64.isReturn i = false := by
    intro t tr tt i fj
    have f2 := fetch_listed r C.member e.link (j + 5) S.nxt S.l_nxt {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; exact S.nr
  have sp112 : SP e - 8 = nv ((e.cpu.regs.get .rsp).toNat - 112) := by
    unfold SP; rw [← h.rsp_sub 104 (by omega), ← h.rsp_sub 112 (by omega)]; bv_omega
  have hR : ((cenv e S.dc w).cpu.regs.get .rsp).toNat + 8 + 112 = (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [h.cenv_rsp S w c, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link w (callI S.dc) = some "ssz_encode_value" := by
    simp only [callName, callI]
    rw [c.rip, call_target]; exact congrArg some (ssz_encode_value.calleeName_ev e.link h.adm.valid)
  obtain ⟨trace, f, run, P, hr, ex, G, Rt, fl', ft⟩ := call_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk)
    (spec := Ssz.Contract.EncodeValue.spec) eq c.live fetched rfl (cenv e S.dc w) rfl rfl ⟨adm, rfl⟩ notRet
    (by rw [callI, accessOf_call])
    (fun i hi => by
      rw [c.rsp, sp112, nv_add, toNat_ofNat_lt (by omega)]
      exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (by rw [c.rsp]; exact h.dsp)
    (h.cstack_sub S w c) (Nat.le_refl _)
    (depC_of hR (by rw [h.cenv_rsp S w c, toNat_ofNat_lt (by omega)]; show 1728 ≤ _; omega)
      (by show 112 + 1728 ≤ 1840; omega) rm.2)
    (fun p hp ns => by
      show R p ∨ W m a p ∨ code e.link p
      rcases rdOk p hp with q | q | q | q | q
      · exact Or.inl q
      · exact Or.inr (Or.inl q)
      · exact absurd (slotStack p q) ns
      · exact absurd (curStack p q) ns
      · exact Or.inr (Or.inr q))
    (fun p hp ns => by
      rcases wrOk p hp with q | q
      · exact absurd (curStack p (by unfold Within at q ⊢; omega)) ns
      · exact ⟨q, Or.inr (Or.inl q)⟩)
    (fun c' hc => by rw [hcn] at hc; cases hc; rfl)
    (fun c' hc => by simp [Ssz.Contract.EncodeValue.spec] at hc; exact hc)
  have gres := G.result
  rw [hr] at gres
  have r2 := res _ _ gres
  -- the callee's step bound at the caller's terms
  have hS := Frame.descSame_of_agree h.typed.1 hs.desc
  have hlen : Ssz.Contract.EncodeValue.encodedLength (mcOf S.dc w) (cargs m a e) = bytes.size :=
    enc_len h.typed.1 h.typed.2 T hwalk
  have hlv : ssz_encode_value.lv (mcOf S.dc w) (cargs m a e) = lvTop m a := by
    unfold ssz_encode_value.lv lvTop
    show CallSite.Measure.levelsOf (descriptorAt (mcOf S.dc w) a.type)
      ((descriptorAt (mcOf S.dc w) a.type).nodeIndex ((descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root)) = _
    rw [Frame.nodeIndex_same hS, MerkleLevels.nodeIndex_nodeAddr]
    unfold CallSite.Measure.levelsOf
    rw [Frame.info_same hS, Frame.fuel_same hS]
  have stepsle : trace.length ≤ SBF bytes.size (lvTop m a) := by
    have := G.steps; rw [hr] at this
    have e1 : SBF (Ssz.Contract.EncodeValue.encodedLength (mcOf S.dc w) (cargs m a e))
        (ssz_encode_value.lv (mcOf S.dc w) (cargs m a e)) = SBF bytes.size (lvTop m a) := by
      rw [hlen, hlv]
    rw [e1] at this; exact this
  have after_eq : ∀ p, ¬Ssz.Contract.EncodeValue.writable (mcOf S.dc w) (cargs m a e) p →
      ¬stack (cenv e S.dc w) p → f.mem.read p = mcOf S.dc w p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hr] at this; exact this
  refine ⟨_, f, trace.length, stepsle, P, ⟨fl', ft, Rt.2.2.2, by rw [Rt.1, ra], ?_, ?_,
    fun hok => (r2.1 hok).2.1, fun hok h1 => (r2.1 hok).2.2 (by rw [hwrite]; exact h1), ?_, ⟨_, _, ent, gres⟩, ?_⟩,
    trace, rfl, rfl, hr ▸ ex, ⟨adm, rfl⟩, ent⟩
  · rw [Rt.2.1, h.cenv_rsp S w c]; unfold SP; rw [nv_add]
    exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 112 + 8 = _; omega)
  · intro q hq
    rw [Rt.2.2.1 q hq]
    have : q ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
    exact g q this
  · intro p hp nc no
    have ns' : ¬stack (cenv e S.dc w) p := fun cs' => by
      rw [h.cstack_iff S w c] at cs'
      rcases hp with hp | hp
      · omega
      · exact hp (h.cstack_sub S w c p ((h.cstack_iff S w c p).mpr cs'))
    have nw : ¬Ssz.Contract.EncodeValue.writable (mcOf S.dc w) (cargs m a e) p := by
      intro q
      rcases inclW p q with q | ⟨h1, q⟩
      · exact nc q
      · rw [hwrite] at h1; exact no h1 q
    rw [after_eq p nw ns']
    have : p.toNat < (e.cpu.regs.get .rsp).toNat - 112 ∨ (e.cpu.regs.get .rsp).toNat - 104 ≤ p.toNat := by
      rcases hp with hp | hp
      · exact Or.inr hp
      · have := (h.stack_iff p).not.mp hp; omega
    exact h.mc_eq S w c p this
  · cases ok
    · exact r2.2 rfl
    · exact (r2.1 rfl).1

/-- The call at `j` as a piece, and the state after it. -/
theorem call_run {X : Address → Prop} {j wr o : Nat} (C : TopCode r) (S : Site r j) (hb : Big m a) (w : Cpu)
    (c : AtCall r e m a X j wr o w)
    (hw : wr = 0 ∨ wr = 1) {bytes : ByteArray} {ok : Bool} (hE : CalleeEqual)
    (hbytes : encodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = Ssz.Proofs.Reference.EncodeComposes.verdict ok bytes)
    (hwalk : encodeWalk (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = bytes)
    (hwok : wr = 1 → ok = true) (room : o + bytes.size < 2 ^ 64)
    (hO : wr = 1 → a.out ≤ o ∧ o + bytes.size ≤ a.out + a.outN) :
    ∃ tr f k, k ≤ SBF bytes.size (lvTop m a) ∧ SPiece e m a R w f tr (1 + k) ∧
      AfterCall r e j wr o ok bytes w f := by
  obtain ⟨tr, f, k, hk, P, A, -⟩ := h.call_run_x C S hb w c hw hE hbytes hwalk hwok room hO
  exact ⟨tr, f, k, hk, P, A⟩

end Setup

end Ssz.X86_64.SerTop
