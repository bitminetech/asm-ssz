import SszProofs.X86_64.ssz_build_proof.Mix
import SszProofs.X86_64.ssz_level_root.CallA
import SszProofs.X86_64.ssz_active_fields_word.Equal
import SszProofs.Reference.CallSiteBuildProof5

/-! The mixin 2 turn of `ssz_build_proof` (offsets 388 to 401): the arguments `(ctx, level.a, node)`,
the `call` of `ssz_active_fields_word` at 396 (`BuildProofCall.activeFieldsWord_call`, callee stack
bound 8: the region `[R - 208, R - 200)`; the callee writes the branch node `used`), then the `jmp` at 401
to label 35. The node is `walkMixinWord`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (ctxOf afArgs LevelState)

/-- The instruction bound of the call: `13 n + 12`, `n < 2 ^ 64`. -/
def afN : Nat := 13 * 2 ^ 64 + 12

/-- The callee environment of the call at 396. -/
def cenvF (e : Env) (w : Cpu) : Env := ⟨e.link, X86.step c396 w, e.authority, 8⟩

/-- The callee's contract memory. -/
abbrev mcF (w : Cpu) : Bytes := fun p => (X86.step c396 w).mem.read p

/-- The state at the `call` of `ssz_active_fields_word` (offset 396): the mixin state with the arguments. -/
structure AtF (e : Env) (m : Bytes) (a : Args) (lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (u : Cpu) : Prop where
  mx : Mx e m a 1 lv w i s used acc u
  rip : u.rip = pcAt e.link 396
  rdi : u.regs.get .rdi = nv (a.scratch + 96)
  rsi : u.regs.get .rsi = nv (levelAt (fun p => u.mem.read p) lv).a
  mixin : (refL m a i s).mixin = 2

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem callF_step_eq {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} (u : Cpu)
    (c : AtF e m a lv w i s used acc u) :
    X86.step c396 u = {u with regs := u.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 208)), mem := u.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 208)) (pcAt e.link 401), rip := e.link.base + BitVec.ofNat 64 active_fields_word.offset} := by
  have r := h.room
  have tgt := c396_target e.link
  have st := call_step u c.mx.live 0xfffffffffffffa4f 5 (by
    rw [c.rip, tgt]; exact h.adm.valid.canonicalText _ (by decide +kernel))
  have r8 : u.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 208) := by
    rw [c.mx.rsp]; unfold SP; rw [← h.rsp_sub 200 (by omega), ← h.rsp_sub 208 (by omega)]; bv_omega
  rw [c396, st, r8, c.rip, tgt, pcOf_next]

theorem cenvF_rsp {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} (u : Cpu)
    (c : AtF e m a lv w i s used acc u) :
    (cenvF e u).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 208) := by
  show (X86.step c396 u).regs.get .rsp = _
  rw [h.callF_step_eq u c]; simp

theorem cstackF_iff {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} (u : Cpu)
    (c : AtF e m a lv w i s used acc u) (p : Address) :
    stack (cenvF e u) p ↔ (e.cpu.regs.get .rsp).toNat - 208 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 200 := by
  have r := h.room
  have hr : ((cenvF e u).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 208 := by
    rw [h.cenvF_rsp u c, toNat_ofNat_lt (by omega)]
  rw [stack_iff_gen (cenvF e u) (by rw [hr]; show 8 ≤ _; omega) (by rw [hr]; omega), hr,
    show (cenvF e u).bound = 8 from rfl]
  constructor <;> intro q <;> omega

theorem cstackF_sub {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} (u : Cpu)
    (c : AtF e m a lv w i s used acc u) (p : Address) (hp : stack (cenvF e u) p) : stack e p := by
  have := h.room
  rw [h.cstackF_iff u c] at hp; exact h.stack_frame p (by omega) (by omega)

theorem mcF_eq {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} (u : Cpu)
    (c : AtF e m a lv w i s used acc u) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 208 ∨ (e.cpu.regs.get .rsp).toNat - 200 ≤ p.toNat) :
    mcF u p = u.mem.read p := by
  have r := h.room
  show (X86.step c396 u).mem.read p = _
  rw [h.callF_step_eq u c]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem mcF_off {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} (u : Cpu)
    (c : AtF e m a lv w i s used acc u) (p : Val) (ns : ¬stack e p) : mcF u p = u.mem.read p := by
  have r := h.room
  have hp := (h.stack_iff p).not.mp ns
  exact h.mcF_eq u c p (by omega)

/-- The call of `ssz_active_fields_word` at 396 and the state after it: node `used` holds
`walkMixinWord`, `used + 1` nodes are written. -/
theorem call_af (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch) (c : AtF e m a lv w i s used acc u) :
    ∃ tr f k, k ≤ afN ∧ BPiece e m a u f tr (1 + k) ∧ f.rip = pcAt e.link 401 ∧
      Cr e m a 1 lv w i s (used + 1) (acc ++ [Ssz.Reference.walkMixinWord (descriptorAt m a.type) (refL m a i s)]) f ∧
      ∃ trace, tr = (u.rip, c396) :: trace ∧ trace.length = k ∧
        Exec (cenvF e u) f (project (cenvF e u) f trace) ∧
        ssz_active_fields_word.machine.admissible (cenvF e u) (mcF u) (afArgs a (mcF u) lv (nodeAt m a used)) ∧
        Ssz.Contract.ActiveFieldsWord.spec.entry (mcF u) (afArgs a (mcF u) lv (nodeAt m a used)) ∧
        Inv e m a (X86.step c396 u).mem ∧
        SameBytes (fun p => u.mem.read p) (fun p => f.mem.read p) lv 80 := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  have sp := h.sp_toNat
  have al := h.aligned
  have st := h.callF_step_eq u c
  have mx := c.mx
  obtain ⟨_, _, _, ⟨b8, b24, bF⟩, apBS, _⟩ := h.entry
  unfold Fits at bF
  have ul := mx.usedLt
  obtain ⟨lo', wq, we⟩ := st_fit mx.st
  generalize hA : nodeAt m a used = A
  have hn : A = a.branch + 24 + 32 * (dOf m a - 1 - used) := by rw [← hA]
  have oLo : a.branch + 24 ≤ A := by omega
  have oHi : A + 32 ≤ a.branch + branchSize m a.branch := by
    rw [hn]
    have : 32 * (dOf m a - 1 - used) + 32 ≤ 32 * dOf m a := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have o8 : A % 8 = 0 := by omega
  have wg := Ssz.X86_64.ssz_build_proof.LevelState.work_ge h.entry mx.st
  have mod_w : SameOff (ScrMod e m a) u.mem (X86.step c396 u).mem := fun p hp => by
    by_cases q' : (e.cpu.regs.get .rsp).toNat - 208 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 200
    · exact absurd (Or.inr ⟨h.stack_frame p (by omega) (by omega), by omega⟩) hp
    · exact h.mcF_eq u c p (by omega)
  have inv1 : Inv e m a (X86.step c396 u).mem := h.inv_frame hb mx.inv mod_w
  have hs := h.bp_setup hb inv1
  have offS : ∀ x n, x + n ≤ 2 ^ 64 → (∀ j < n, writable m a (nv (x + j))) →
      SameBytes (fun p => u.mem.read p) (mcF u) x n := fun x n hx hw j hj =>
    h.mcF_off u c _ (h.writable_not_stack (hw j hj))
  have lvSame : SameBytes (fun p => u.mem.read p) (mcF u) lv 80 :=
    offS lv 80 (by omega) (fun j hj => h.scr_w _ (by omega) (by omega))
  have st1 : LevelState m (mcF u) a lv w i s := state_same mx.st lvSame
    (offS w 8 (by omega) (fun j hj => h.scr_w _ (by omega) (by omega)))
  have lvEq : levelAt (mcF u) lv = levelAt (fun p => u.mem.read p) lv := Frame.levelAt_same lvSame
  obtain ⟨_, _, ha0, _, _, hmx0, _⟩ := SubtreeContract.walkOf_same _ _ _ st1.level.2
  have hm2 : (levelAt (mcF u) lv).mixin = 2 := by rw [hmx0]; exact c.mixin
  obtain ⟨ent, res, incl, inclW⟩ := CallSite.BuildProofCall.activeFieldsWord_call (o := A) h.entry hs hb st1 o8 oLo oHi hm2
  have rdOk : ∀ p, Ssz.Contract.ActiveFieldsWord.readable (mcF u) (afArgs a (mcF u) lv A) p →
      readable m a p ∨ writable m a p := incl
  have g (r' : GPR) (hq : r' ≠ .rsp) : (cenvF e u).cpu.regs.get r' = u.regs.get r' := by
    show (X86.step c396 u).regs.get r' = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
  have code_same : ∀ p, code e.link p → (X86.step c396 u).mem.read p = e.cpu.mem.read p :=
    fun p hc => h.code_same inv1 p hc
  have rsiW : (levelAt (mcF u) lv).a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have adm : Admissible active_fields_word (ssz_active_fields_word.args (afArgs a (mcF u) lv A))
      (Ssz.Contract.ActiveFieldsWord.readable (mcF u) (afArgs a (mcF u) lv A))
      (Ssz.Contract.ActiveFieldsWord.writable (mcF u) (afArgs a (mcF u) lv A)) (cenvF e u) (mcF u) := by
    exact {
      valid := h.adm.valid
      loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
      live := by show (X86.step c396 u).ms = none; rw [st]; exact mx.live
      pc := by show (X86.step c396 u).rip = _; rw [st]; rfl
      memory := fun _ => rfl
      argCount := by simp [ssz_active_fields_word.args]
      argFit := by
        have sc : scrCtx = 96 := rfl
        intro x hx
        simp only [ssz_active_fields_word.args, afArgs, ctxOf, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with q' | q' | q'
        · rw [q']; omega
        · rw [q']; exact rsiW
        · rw [q']; omega
      argValues := by
        intro i' hi
        have hl : (ssz_active_fields_word.args (afArgs a (mcF u) lv A)).length = 3 := rfl
        rw [hl] at hi
        match i', hi with
        | 0, _ => show (cenvF e u).cpu.regs.get .rdi = nv (a.scratch + scrCtx); rw [g _ (by decide), c.rdi]; rfl
        | 1, _ => show (cenvF e u).cpu.regs.get .rsi = nv (levelAt (mcF u) lv).a; rw [g _ (by decide), c.rsi, lvEq]
        | 2, _ => show (cenvF e u).cpu.regs.get .rdx = nv A; rw [g _ (by decide), mx.rdx, hA]
      direction := by show (X86.step c396 u).flags.df = false; rw [st]; exact mx.df
      aligned := by rw [h.cenvF_rsp u c, toNat_ofNat_lt (by omega)]; omega
      stackFits := by rw [h.cenvF_rsp u c, toNat_ofNat_lt (by omega)]; show 8 ≤ _ ∧ _; omega
      returnCanonical := by
        show canonical ((X86.step c396 u).mem.readSize .q ((X86.step c396 u).regs.get .rsp)) = true
        rw [st]; simp only [Regs.get_set_same]; rw [load_store]
        exact pcOf_canonical bp member e.link h.adm.valid _ (by rw [size_eq]; omega)
      stackApart := by
        intro p hp
        have cs' := h.cstackF_sub u c p hp
        refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => h.writable_not_stack (inclW p wr) cs'⟩
        rcases rdOk p rd with q' | q'
        · exact h.readable_not_stack q' cs'
        · exact h.writable_not_stack q' cs'
      dataApart := fun p wr hc => h.adm.dataApart p (inclW p wr) hc
      codePerm := h.adm.codePerm
      stackPerm := fun p hp => h.adm.stackPerm p (h.cstackF_sub u c p hp)
      readPerm := fun p rd => by
        rcases rdOk p rd with q' | q'
        · exact h.adm.readPerm p q'
        · exact (h.adm.writePerm p q').1
      writePerm := fun p hp => h.adm.writePerm p (inclW p hp) }
  have eq := (LocalCall.equal_iff _ _ _ _).mp ssz_active_fields_word.equal _ _ ent
  have text0 : TextLoaded e.link u.mem := h.inv_text mx.inv
  have fetched := fetch_listed bp member e.link 396 c396 l_c396 u c.rip mx.live text0
  have ra : (cenvF e u).cpu.mem.readSize .q ((cenvF e u).cpu.regs.get .rsp) = pcAt e.link 401 := by
    show (X86.step c396 u).mem.readSize .q ((X86.step c396 u).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvF e u).cpu.mem.readSize .q ((cenvF e u).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ j, fetchLinked e.link t = some j → Crypto.X86_64.isReturn j = false := by
    intro t tr tt j fj
    have f2 := fetch_listed bp member e.link 401 _ l_j401 {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; rfl
  have sp192 : SP e - 8 = nv ((e.cpu.regs.get .rsp).toNat - 208) := by
    unfold SP; rw [← h.rsp_sub 200 (by omega), ← h.rsp_sub 208 (by omega)]; bv_omega
  have hR : ((cenvF e u).cpu.regs.get .rsp).toNat + 8 + 208 = (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [h.cenvF_rsp u c, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link u c396 = some "ssz_active_fields_word" := by
    simp only [callName, c396]
    rw [c.rip, c396_target, ssz_level_root.calleeName_af e.link h.adm.valid]
  obtain ⟨trace, f, run, Pc, hr, ex, G, R, fl', ft⟩ := call_piece (N := 5792) (Al := Allowed e m a) (C := CallOk)
    (spec := Ssz.Contract.ActiveFieldsWord.spec) eq mx.live fetched rfl (cenvF e u) rfl rfl ⟨adm, rfl⟩ notRet
    (by rw [c396, accessOf_call])
    (fun j hj => by
      rw [mx.rsp, sp192, nv_add, toNat_ofNat_lt (by omega)]
      exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (by rw [mx.rsp, h.depth_sp]; omega)
    (h.cstackF_sub u c) (Nat.le_refl _)
    (depC_of hR (by rw [h.cenvF_rsp u c, toNat_ofNat_lt (by omega)]; show 8 ≤ _; omega)
      (by show 208 + 8 ≤ 5792; omega) r.2)
    (fun p hp ns => by
      show readable m a p ∨ writable m a p ∨ code e.link p
      rcases rdOk p hp with q' | q'
      · exact Or.inl q'
      · exact Or.inr (Or.inl q'))
    (fun p hp _ => ⟨inclW p hp, Or.inr (Or.inl (inclW p hp))⟩)
    (fun c' hc => by rw [hcn] at hc; cases hc; show _ ∈ spec.callees; simp [spec])
    (fun c' hc => by simp [Ssz.Contract.ActiveFieldsWord.spec] at hc)
  have stepsle : trace.length ≤ afN := by
    have := G.steps; rw [hr] at this
    have e2 : ssz_active_fields_word.stepBound (mcF u) (afArgs a (mcF u) lv A) =
        13 * u64At (mcF u) ((levelAt (mcF u) lv).a + 8) + 12 := rfl
    rw [e2] at this
    have hu := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt (mcF u) ((levelAt (mcF u) lv).a + 8)
    have hl : (project (cenvF e u) f trace).steps = trace.length := rfl
    unfold afN
    omega
  have unch : ∀ p, ¬Within A 32 p → ¬(stack e p ∧ p.toNat < (SP e).toNat) → f.mem.read p = u.mem.read p := by
    intro p n1 n3
    have := G.unchanged p n1 (fun q' => n3 (by
      have := (h.cstackF_iff u c p).mp q'
      exact ⟨h.cstackF_sub u c p q', by omega⟩))
    rw [hr] at this
    refine this.trans (h.mcF_eq u c p ?_)
    exact (by
      by_contra q'
      exact n3 ⟨h.stack_frame p (by omega) (by omega), by omega⟩)
  have mod : SameOff (SubMod e m a A) u.mem f.mem := by
    intro p hp
    apply unch
    · exact fun q' => hp (Or.inr (Or.inl q'))
    · exact fun q' => hp (Or.inl (Or.inr q'))
  have gr (r' : GPR) (hq : r' ∈ calleeSaved) (v : Val) (hv : u.regs.get r' = v) : f.regs.get r' = v := by
    rw [R.2.2.1 r' hq]
    have : r' ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
    rw [g r' this, hv]
  have gres := G.result
  rw [hr] at gres
  obtain ⟨_, hroot⟩ := res _ _ gres
  have hroot' : rootAt (fun p => f.mem.read p) A = Ssz.Reference.walkMixinWord (descriptorAt m a.type) (refL m a i s) := hroot
  have offA : ∀ x n, a.scratch ≤ x → x + n ≤ a.scratch + scratchSize m a.scratch →
      SameBytes (fun p => u.mem.read p) (fun p => f.mem.read p) x n := fun x n lo hi t ht => by
    have ns : ¬Within A 32 (nv (x + t)) := fun q' => by
      unfold Within at q'; rw [toNat_ofNat_lt (by omega)] at q'
      unfold Apart at apBS; omega
    have nst : ¬stack e (nv (x + t)) := h.writable_not_stack (h.scr_w _ (by omega) (by omega))
    exact unch _ ns (fun q' => nst q'.1)
  have inv2 : Inv e m a f.mem := h.inv_sub hb A oLo oHi mx.inv mod
  have rsp2 : f.regs.get .rsp = SP e := by
    rw [R.2.1, h.cenvF_rsp u c]; unfold SP; rw [nv_add]
    exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 208 + 8 = _; omega)
  refine ⟨_, f, trace.length, stepsle, Pc, by rw [R.1, ra], ⟨fl', R.2.2.2, rsp2,
    gr .rbx (by simp [calleeSaved]) _ mx.rbx, gr .rbp (by simp [calleeSaved]) _ mx.rbp,
    gr .r15 (by simp [calleeSaved]) _ mx.r15, gr .r12 (by simp [calleeSaved]) _ mx.r12,
    gr .r13 (by simp [calleeSaved]) _ mx.r13, gr .r14 (by simp [calleeSaved]) _ mx.r14, inv2,
    by rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, h.sub_word hb A oLo oHi mod 56 (by omega)]; exact mx.pass,
    fun _ => ⟨(h.sub_branch_word hb A mod _ (by omega) (Or.inl (by omega)) (by omega)).trans (mx.head rfl).1,
      (h.sub_branch_word hb A mod _ (by omega) (Or.inl (by omega)) (by omega)).trans (mx.head rfl).2⟩,
    state_same mx.st (offA lv 80 (by omega) (by omega)) (offA w 8 (by omega) (by omega)),
    by omega, fun _ => by simp [mx.len rfl],
    fun _ => h.sub_written hb ul hbig (by rw [hA]; exact mod) (mx.len rfl) (mx.nodes rfl) _ (by rw [hA]; exact hroot')⟩,
    trace, rfl, rfl, by rw [hr] at ex; exact ex, ⟨adm, rfl⟩, ent, inv1, offA lv 80 (by omega) (by omega)⟩

end Setup

end Ssz.X86_64.ssz_build_proof
