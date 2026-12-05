import SszProofs.X86_64.ssz_build_proof.Mod
import SszProofs.X86_64.ssz_hash_tree_root.CallVRun
import SszProofs.Reference.CallSiteBuildProof2

/-! The `call` of `ssz_value_level` at 241: the callee environment (stack region the 8 byte
return slot `[R - 192, R - 184)`), the call-site facts of `BuildProofCall.valueLevel_call`, the
call as a piece (`call_piece` with `ssz_value_level.equal`), and the state after it (`AfterV`).

The callee writes only its `Level` (`scratch + 160`, 96 bytes) and its return slot: both in
`ScrMod`, so the memory after the call agrees with the memory before it off `ScrMod`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (ctxOf vlArgs)

/-- The callee environment of the call at 241. -/
def cenvV (e : Env) (w : Cpu) : Env := ⟨e.link, X86.step callV w, e.authority, 8⟩

/-- The callee's contract memory. -/
abbrev mcV (w : Cpu) : Bytes := fun p => (X86.step callV w).mem.read p

/-- The slot address `R - 184` (= `SP`). -/
abbrev slotN (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 184

/-- The `Level` of the caller's value. -/
abbrev topLv (m : Bytes) (a : Args) : Level :=
  valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value)

theorem l_work0 : listed bp 246 [⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x70}), 5⟩] = true := by
  decide +kernel

/-- The state after `ssz_value_level` returns (offset 246) in pass `P`. -/
structure AfterV (e : Env) (m : Bytes) (a : Args) (P : Nat) (f : Cpu) : Prop where
  live : f.ms = none
  text : TextLoaded e.link f.mem
  df : f.flags.df = false
  rip : f.rip = pcAt e.link 246
  rsp : f.regs.get .rsp = SP e
  rbx : f.regs.get .rbx = nv (a.scratch + 96)
  rbp : f.regs.get .rbp = nv (dOf m a)
  r15 : f.regs.get .r15 = nv (index m a)
  r12 : f.regs.get .r12 = nv (a.scratch + 160)
  inv : Inv e m a f.mem
  pass : f.mem.readSize .q (SP e + 0x38) = nv P
  head : P = 1 → f.mem.readSize .q (nv (a.branch + 8)) = nv 24 ∧
    f.mem.readSize .q (nv (a.branch + 16)) = nv (dOf m a)
  hold : HoldsLevel (fun p => f.mem.read p) (a.scratch + scrLevel) (topLv m a)

theorem topFormV_eq (m : Bytes) (a : Args) :
    topFormV m a = if (rootNode m a.type).sszSize ≠ 0 then formPlace else formTop := by
  unfold topFormV
  by_cases z : (rootNode m a.type).sszSize = 0 <;> simp [z, formPlace, formTop]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem callV_step_eq (w : Cpu) {P : Nat} (c : AtV e m a P w) :
    X86.step callV w = {w with regs := w.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 192)), mem := w.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 192)) (pcAt e.link 246), rip := e.link.base + BitVec.ofNat 64 value_level.offset} := by
  have r := h.room
  have tgt := callV_target e.link
  have st := call_step w c.live 0xfffffffffffff5ca 5 (by
    rw [c.rip, tgt]; exact h.adm.valid.canonicalText _ (by decide +kernel))
  have r8 : w.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 192) := by
    rw [c.rsp]; unfold SP; rw [← h.rsp_sub 184 (by omega), ← h.rsp_sub 192 (by omega)]; bv_omega
  rw [callV, st, r8, c.rip, tgt, pcOf_next]

theorem cenvV_rsp (w : Cpu) {P : Nat} (c : AtV e m a P w) :
    (cenvV e w).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 192) := by
  show (X86.step callV w).regs.get .rsp = _
  rw [h.callV_step_eq w c]; simp

theorem cstackV_iff (w : Cpu) {P : Nat} (c : AtV e m a P w) (p : Address) :
    stack (cenvV e w) p ↔ (e.cpu.regs.get .rsp).toNat - 192 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 184 := by
  have r := h.room
  have hr : ((cenvV e w).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 192 := by
    rw [h.cenvV_rsp w c, toNat_ofNat_lt (by omega)]
  rw [stack_iff_gen (cenvV e w) (by rw [hr]; show 8 ≤ _; omega) (by rw [hr]; omega), hr,
    show (cenvV e w).bound = 8 from rfl]
  constructor <;> intro q <;> omega

theorem cstackV_sub (w : Cpu) {P : Nat} (c : AtV e m a P w) (p : Address) (hp : stack (cenvV e w) p) : stack e p := by
  have := h.room
  rw [h.cstackV_iff w c] at hp; exact h.stack_frame p (by omega) (by omega)

theorem cstackV_mod (w : Cpu) {P : Nat} (c : AtV e m a P w) (p : Address) (hp : stack (cenvV e w) p) :
    ScrMod e m a p := by
  have sp := h.sp_toNat
  have := (h.cstackV_iff w c p).mp hp
  exact Or.inr ⟨h.cstackV_sub w c p hp, by omega⟩

/-- The call memory off the pushed return slot. -/
theorem mcV_eq (w : Cpu) {P : Nat} (c : AtV e m a P w) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 192 ∨ (e.cpu.regs.get .rsp).toNat - 184 ≤ p.toNat) :
    mcV w p = w.mem.read p := by
  have r := h.room
  show (X86.step callV w).mem.read p = _
  rw [h.callV_step_eq w c]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem mcV_off (w : Cpu) {P : Nat} (c : AtV e m a P w) (p : Val) (ns : ¬stack e p) : mcV w p = w.mem.read p := by
  have r := h.room
  have hp := (h.stack_iff p).not.mp ns
  exact h.mcV_eq w c p (by omega)

/-- The value_level `Level` is in `ScrMod`. -/
theorem level_mod (hb : Big m a) (p : Val) (hp : Within (a.scratch + scrLevel) levelSize p) : ScrMod e m a p := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  left; unfold Within at hp ⊢; unfold scrLevel levelSize at hp; omega

theorem call_value (hb : Big m a) (w : Cpu) {P : Nat} (c : AtV e m a P w) :
    ∃ tr f k, k ≤ 64 ∧ BPiece e m a w f tr (1 + k) ∧ AfterV e m a P f ∧ SameOff (ScrMod e m a) w.mem f.mem ∧
      ∃ trace, tr = (w.rip, callV) :: trace ∧ trace.length = k ∧ Exec (cenvV e w) f (project (cenvV e w) f trace) ∧
        ssz_value_level.machine.admissible (cenvV e w) (mcV w) (vlArgs m a (slotN e)) ∧
        Ssz.Contract.ValueLevel.spec.entry (mcV w) (vlArgs m a (slotN e)) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  have st := h.callV_step_eq w c
  have inv := c.inv
  have mod_w : SameOff (ScrMod e m a) w.mem (X86.step callV w).mem := fun p hp => by
    have sp := h.sp_toNat
    by_cases q : (e.cpu.regs.get .rsp).toNat - 192 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 184
    · exact absurd (Or.inr ⟨h.stack_frame p (by omega) (by omega), by omega⟩) hp
    · exact h.mcV_eq w c p (by omega)
  have inv1 : Inv e m a (X86.step callV w).mem := h.inv_frame hb inv mod_w
  have hs := h.bp_setup hb inv1
  have sp := h.sp_toNat
  have sN : (SP e).toNat = slotN e := sp
  have rdm : ∀ k, k ≤ 16 → (X86.step callV w).mem.readSize .q (SP e + BitVec.ofNat 64 k) =
      w.mem.readSize .q (SP e + BitVec.ofNat 64 k) := fun k hk => h.frame_word mod_w k (by omega)
  have hslot : slotAt (mcV w) (slotN e) = topSlotRef m a.type a.value := by
    have vf : a.value < 2 ^ 64 := h.adm.argFit _ (by simp [args])
    have tf : topFormV m a < 2 ^ 64 := by unfold topFormV; split <;> omega
    have q0 : nv (slotN e) = SP e + BitVec.ofNat 64 0 := by rw [h.sp_add 0 (by omega), Nat.add_zero]
    have q8 : nv (slotN e + 8) = SP e + BitVec.ofNat 64 8 := by rw [h.sp_add 8 (by omega)]
    have q16 : nv (slotN e + 16) = SP e + BitVec.ofNat 64 16 := by rw [h.sp_add 16 (by omega)]
    unfold slotAt slotP Layout.slotB slotForm topSlotRef
    rw [ssz_hash_tree_root.u64_of_read _ _ _ (by omega) vf (by rw [q0]; exact (rdm 0 (by omega)).trans c.slotP),
      ssz_hash_tree_root.u64_of_read _ _ _ (by omega) vf (by rw [q8]; exact (rdm 8 (by omega)).trans c.slotB),
      ssz_hash_tree_root.u64_of_read _ _ _ (by omega) tf (by rw [q16]; exact (rdm 16 (by omega)).trans c.slotF),
      topFormV_eq]
    rfl
  have slotApart : Apart (slotN e) 32 a.scratch (scratchSize m a.scratch) :=
    ssz_hash_tree_root.apart_of (slotN e) 32 a.scratch (scratchSize m a.scratch) (by decide) (by omega) (by omega)
      (by omega) (stack e) (writable m a)
      (fun i hi => h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
      (fun i hi => h.scr_w _ (by omega) (by omega)) (fun p st w => h.writable_not_stack w st)
  have al := h.aligned
  obtain ⟨ent, res, incl, inclW⟩ := CallSite.BuildProofCall.valueLevel_call h.entry hs hb
    (by show ((e.cpu.regs.get .rsp).toNat - 184) % 8 = 0; omega)
    (by show (e.cpu.regs.get .rsp).toNat - 184 + 32 ≤ 2 ^ 64; omega) slotApart hslot
  have hzero := h.zero_word hb inv1
  have t := h.adm.valid.text
  have ze := ssz_hash_tree_root.zero_end
  have zcode : ∀ p, Within (ctxZero (mcV w) (ctxOf a)) (65 * 32) p → code e.link p := by
    intro p hp
    rw [hzero] at hp
    unfold Within at hp
    left
    rw [BitVec.toNat_sub]
    have bl := e.link.base.isLt
    rw [show 2 ^ 64 - e.link.base.toNat + p.toNat = (p.toNat - e.link.base.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have rdOk : ∀ p, Ssz.Contract.ValueLevel.readable (mcV w) (vlArgs m a (slotN e)) p →
      readable m a p ∨ writable m a p ∨ Within (slotN e) 32 p ∨ code e.link p := by
    intro p hp
    rcases incl p hp with q | q | q | q
    · exact Or.inl q
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr (Or.inl q))
    · exact Or.inr (Or.inr (Or.inr (zcode p q)))
  have slotStack : ∀ p, Within (slotN e) 32 p → stack e p := fun p q => by
    unfold Within at q; exact h.stack_frame p (by omega) (by omega)
  have g (q : GPR) (hq : q ≠ .rsp) : (cenvV e w).cpu.regs.get q = w.regs.get q := by
    show (X86.step callV w).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
  have code_same : ∀ p, code e.link p → (X86.step callV w).mem.read p = e.cpu.mem.read p :=
    fun p hc => h.code_same inv1 p hc
  have adm : Admissible value_level (ssz_value_level.args (vlArgs m a (slotN e)))
      (Ssz.Contract.ValueLevel.readable (mcV w) (vlArgs m a (slotN e)))
      (Ssz.Contract.ValueLevel.writable (mcV w) (vlArgs m a (slotN e))) (cenvV e w) (mcV w) := by
    obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
    exact {
      valid := h.adm.valid
      loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
      live := by show (X86.step callV w).ms = none; rw [st]; exact c.live
      pc := by show (X86.step callV w).rip = _; rw [st]; rfl
      memory := fun _ => rfl
      argCount := by simp [ssz_value_level.args]
      argFit := by
        have rl : (descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root < 2 ^ 64 := by
          have := rA; unfold rootAddr at this; omega
        intro x hx
        simp only [ssz_value_level.args, vlArgs, ctxOf, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        have sc : scrCtx = 96 := rfl
        have sl : scrLevel = 160 := rfl
        rcases hx with q | q | q | q <;> rw [q] <;> omega
      argValues := by
        intro i hi
        match i, hi with
        | 0, _ => show (cenvV e w).cpu.regs.get .rdi = nv (a.scratch + scrCtx); rw [g _ (by decide), c.rdi]; rfl
        | 1, _ => show (cenvV e w).cpu.regs.get .rsi = nv (rootAddr m a); rw [g _ (by decide), c.rsi]
        | 2, _ => show (cenvV e w).cpu.regs.get .rdx = nv (slotN e); rw [g _ (by decide), c.rdx]; rfl
        | 3, _ => show (cenvV e w).cpu.regs.get .rcx = nv (a.scratch + scrLevel); rw [g _ (by decide), c.rcx]; rfl
      direction := by show (X86.step callV w).flags.df = false; rw [st]; exact c.df
      aligned := by rw [h.cenvV_rsp w c, toNat_ofNat_lt (by omega)]; omega
      stackFits := by rw [h.cenvV_rsp w c, toNat_ofNat_lt (by omega)]; show 8 ≤ _ ∧ _; omega
      returnCanonical := by
        show canonical ((X86.step callV w).mem.readSize .q ((X86.step callV w).regs.get .rsp)) = true
        rw [st]; simp only [Regs.get_set_same]; rw [load_store]
        exact pcOf_canonical bp member e.link h.adm.valid _ (by rw [size_eq]; decide)
      stackApart := by
        intro p hp
        have cs' := h.cstackV_sub w c p hp
        have pr := (h.cstackV_iff w c p).mp hp
        refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => h.writable_not_stack (inclW p wr) cs'⟩
        rcases rdOk p rd with q | q | q | q
        · exact h.readable_not_stack q cs'
        · exact h.writable_not_stack q cs'
        · unfold Within at q; omega
        · exact h.code_not_stack q cs'
      dataApart := fun p wr hc => h.adm.dataApart p (inclW p wr) hc
      codePerm := h.adm.codePerm
      stackPerm := fun p hp => h.adm.stackPerm p (h.cstackV_sub w c p hp)
      readPerm := fun p rd => by
        rcases rdOk p rd with q | q | q | q
        · exact h.adm.readPerm p q
        · exact (h.adm.writePerm p q).1
        · exact (h.adm.stackPerm p (slotStack p q)).1
        · exact (h.adm.codePerm p q).1
      writePerm := fun p hp => h.adm.writePerm p (inclW p hp) }
  have eq := (LocalCall.equal_iff _ _ _ _).mp ssz_value_level.equal _ _ ent
  have text0 : TextLoaded e.link w.mem := h.inv_text inv
  have fetched := fetch_listed bp member e.link 241 callV l_callV w c.rip c.live text0
  have ra : (cenvV e w).cpu.mem.readSize .q ((cenvV e w).cpu.regs.get .rsp) = pcAt e.link 246 := by
    show (X86.step callV w).mem.readSize .q ((X86.step callV w).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvV e w).cpu.mem.readSize .q ((cenvV e w).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ j, fetchLinked e.link t = some j → Crypto.X86_64.isReturn j = false := by
    intro t tr tt j fj
    have f2 := fetch_listed bp member e.link 246 _ l_work0 {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; rfl
  have sp192 : SP e - 8 = nv ((e.cpu.regs.get .rsp).toNat - 192) := by
    unfold SP; rw [← h.rsp_sub 184 (by omega), ← h.rsp_sub 192 (by omega)]; bv_omega
  have hR : ((cenvV e w).cpu.regs.get .rsp).toNat + 8 + 192 = (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [h.cenvV_rsp w c, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link w callV = some "ssz_value_level" := by
    simp only [callName, callV]
    rw [c.rip, callV_target]; exact congrArg some (ssz_child_level.calleeName_vl e.link h.adm.valid)
  obtain ⟨trace, f, run, Pc, hr, ex, G, R, fl', ft⟩ := call_piece (N := 4240) (Al := Allowed e m a) (C := CallOk)
    (spec := Ssz.Contract.ValueLevel.spec) eq c.live fetched rfl (cenvV e w) rfl rfl ⟨adm, rfl⟩ notRet
    (by rw [callV, accessOf_call])
    (fun j hj => by
      rw [c.rsp, sp192, nv_add, toNat_ofNat_lt (by omega)]
      exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (by rw [c.rsp, h.depth_sp]; omega)
    (h.cstackV_sub w c) (Nat.le_refl _)
    (depC_of hR (by rw [h.cenvV_rsp w c, toNat_ofNat_lt (by omega)]; show 8 ≤ _; omega) (by show 192 + 8 ≤ 4240; omega) r.2)
    (fun p hp ns => by
      show readable m a p ∨ writable m a p ∨ code e.link p
      rcases rdOk p hp with q | q | q | q
      · exact Or.inl q
      · exact Or.inr (Or.inl q)
      · exact absurd (slotStack p q) ns
      · exact Or.inr (Or.inr q))
    (fun p hp _ => ⟨inclW p hp, Or.inr (Or.inl (inclW p hp))⟩)
    (fun c' hc => by rw [hcn] at hc; cases hc; show _ ∈ spec.callees; simp [spec])
    (fun c' hc => by simp [Ssz.Contract.ValueLevel.spec] at hc)
  have stepsle : trace.length ≤ 64 := by
    have := G.steps; rw [hr] at this; exact this
  have mod_f : SameOff (ScrMod e m a) (X86.step callV w).mem f.mem := by
    intro p hp
    have := G.unchanged p (fun q => hp (h.level_mod hb p q)) (fun q => hp (h.cstackV_mod w c p q))
    rw [hr] at this; exact this
  have mod : SameOff (ScrMod e m a) w.mem f.mem := mod_w.trans mod_f
  have gr (q : GPR) (hq : q ∈ calleeSaved) (v : Val) (hv : w.regs.get q = v) : f.regs.get q = v := by
    rw [R.2.2.1 q hq]
    have : q ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
    rw [g q this, hv]
  have gres := G.result
  rw [hr] at gres
  obtain ⟨_, hhold⟩ := res _ _ gres
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  refine ⟨_, f, trace.length, stepsle, Pc, ⟨fl', ft, R.2.2.2, by rw [R.1, ra], ?_,
    gr .rbx (by simp [calleeSaved]) _ c.rbx, gr .rbp (by simp [calleeSaved]) _ c.rbp,
    gr .r15 (by simp [calleeSaved]) _ c.r15, gr .r12 (by simp [calleeSaved]) _ c.r12, h.inv_frame hb inv mod, ?_, ?_, hhold⟩, mod, trace, rfl, rfl, by rw [hr] at ex; exact ex, ⟨adm, rfl⟩, ent⟩
  · rw [R.2.1, h.cenvV_rsp w c]; unfold SP; rw [nv_add]
    exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 192 + 8 = _; omega)
  · rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, h.frame_word mod 56 (by omega)]; exact c.pass
  · intro hP
    obtain ⟨w8, w16⟩ := c.head hP
    exact ⟨(h.branch_same mod _ (by omega) (by omega)).trans w8, (h.branch_same mod _ (by omega) (by omega)).trans w16⟩

end Setup

end Ssz.X86_64.ssz_build_proof
