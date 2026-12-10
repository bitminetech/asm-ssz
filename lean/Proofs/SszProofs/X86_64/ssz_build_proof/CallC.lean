import SszProofs.X86_64.ssz_build_proof.Loop1
import SszProofs.X86_64.ssz_level_leaf.CallCRun

/-! The `call` of `ssz_child_level` at 853 (`BuildProofCall.childLevel_call`, the index word at
`SP + 48`): the callee environment (return slot `[R − 208, R − 200)`, bound 104), the call as a
piece, and the state after it (`AfterC`). The callee writes the child `Level` at `w + 8` and
the walk fields of the parent `Level`: both in `ScrMod`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (ctxOf clArgs LevelState)

/-- The callee environment of the call at 680. -/
def cenvC (e : Env) (w : Cpu) : Env := ⟨e.link, X86.step c853 w, e.authority, 104⟩

/-- The callee's contract memory. -/
abbrev mcC (w : Cpu) : Bytes := fun p => (X86.step c853 w).mem.read p

/-- The index word address `R − 200 + 48`. -/
abbrev idxN (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 200 + 48

theorem l_next0 : listed bp 858 [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] = true := by decide +kernel

/-- The state at the `call` of `ssz_child_level` (offset 853): leaf `q` of the level. -/
structure AtC (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (q : Nat) (u : Cpu) : Prop where
  cr : Cr e m a P lv w i s used acc u
  rip : u.rip = pcAt e.link 853
  rdi : u.regs.get .rdi = nv (a.scratch + 96)
  rsi : u.regs.get .rsi = nv lv
  rdx : u.regs.get .rdx = nv (idxN e)
  rcx : u.regs.get .rcx = nv (w + 8)
  qw : u.mem.readSize .q (nv (idxN e)) = nv q
  qf : q < 2 ^ 64
  mode : (refL m a i s).mode ≠ modePacked
  qlt : q < (refL m a i s).count

/-- The state after `ssz_child_level` returns (offset 858); `M0` the memory before the call. -/
structure AfterC (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (q j : Nat) (M0 : Mem) (f : Cpu) : Prop where
  live : f.ms = none
  text : TextLoaded e.link f.mem
  df : f.flags.df = false
  rip : f.rip = pcAt e.link j
  rsp : f.regs.get .rsp = SP e
  rbx : f.regs.get .rbx = nv (a.scratch + 96)
  rbp : f.regs.get .rbp = nv (dOf m a)
  r15 : f.regs.get .r15 = nv (index m a)
  r12 : f.regs.get .r12 = nv lv
  r13 : f.regs.get .r13 = nv w
  r14 : f.regs.get .r14 = nv used
  st0 : LevelState m (fun p => M0.read p) a lv w i s
  same : SameOff (ScrMod e m a) M0 f.mem
  same' : ∀ p, ¬Within (w + 8) levelSize p → ¬Ssz.Contract.L0.walkBytes lv p → ¬(stack e p ∧ p.toNat < (SP e).toNat) →
    f.mem.read p = M0.read p
  gapRax : childGap (descriptorAt m a.type) (levelAt (fun p => M0.read p) lv) q = true →
    (f.regs.get .rax).toNat = Status.PATH_INTO_GAP
  okRax : childGap (descriptorAt m a.type) (levelAt (fun p => M0.read p) lv) q = false → f.regs.get .rax = 0
  hold : childGap (descriptorAt m a.type) (levelAt (fun p => M0.read p) lv) q = false →
    HoldsLevel (fun p => f.mem.read p) (w + 8)
      (childLevel (descriptorAt m a.type) m (levelAt (fun p => M0.read p) lv) q).1

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem callC_step_eq {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q : Nat} (u : Cpu)
    (c : AtC e m a P lv w i s used acc q u) :
    X86.step c853 u = {u with regs := u.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 208)), mem := u.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 208)) (pcAt e.link 858), rip := e.link.base + BitVec.ofNat 64 child_level.offset} := by
  have r := h.room
  have tgt := c853_target e.link
  have st := call_step u c.cr.live 0xfffffffffffff266 5 (by
    rw [c.rip, tgt]; exact h.adm.valid.canonicalText _ (by decide +kernel))
  have r8 : u.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 208) := by
    rw [c.cr.rsp]; unfold SP; rw [← h.rsp_sub 200 (by omega), ← h.rsp_sub 208 (by omega)]; bv_omega
  rw [c853, st, r8, c.rip, tgt, pcOf_next]

theorem cenvC_rsp {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q : Nat} (u : Cpu)
    (c : AtC e m a P lv w i s used acc q u) :
    (cenvC e u).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 208) := by
  show (X86.step c853 u).regs.get .rsp = _
  rw [h.callC_step_eq u c]; simp

theorem cstackC_iff {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q : Nat} (u : Cpu)
    (c : AtC e m a P lv w i s used acc q u) (p : Address) :
    stack (cenvC e u) p ↔ (e.cpu.regs.get .rsp).toNat - 304 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 200 := by
  have r := h.room
  have hr : ((cenvC e u).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 208 := by
    rw [h.cenvC_rsp u c, toNat_ofNat_lt (by omega)]
  rw [stack_iff_gen (cenvC e u) (by rw [hr]; show 104 ≤ _; omega) (by rw [hr]; omega), hr,
    show (cenvC e u).bound = 104 from rfl]
  constructor <;> intro q <;> omega

theorem cstackC_sub {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q : Nat} (u : Cpu)
    (c : AtC e m a P lv w i s used acc q u) (p : Address) (hp : stack (cenvC e u) p) : stack e p := by
  have := h.room
  rw [h.cstackC_iff u c] at hp; exact h.stack_frame p (by omega) (by omega)

theorem mcC_eq {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q : Nat} (u : Cpu)
    (c : AtC e m a P lv w i s used acc q u) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 208 ∨ (e.cpu.regs.get .rsp).toNat - 200 ≤ p.toNat) :
    mcC u p = u.mem.read p := by
  have r := h.room
  show (X86.step c853 u).mem.read p = _
  rw [h.callC_step_eq u c]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem mcC_off {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q : Nat} (u : Cpu)
    (c : AtC e m a P lv w i s used acc q u) (p : Val) (ns : ¬stack e p) : mcC u p = u.mem.read p := by
  have r := h.room
  have hp := (h.stack_iff p).not.mp ns
  exact h.mcC_eq u c p (by omega)

theorem call_child (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q : Nat}
    (u : Cpu) (c : AtC e m a P lv w i s used acc q u) :
    ∃ tr f k, k ≤ 120 + 5 * q + 9 * 2 ^ 64 ∧ BPiece e m a u f tr (1 + k) ∧ AfterC e m a P lv w i s used acc q 858 u.mem f ∧
      ∃ trace, tr = (u.rip, c853) :: trace ∧ trace.length = k ∧ Exec (cenvC e u) f (project (cenvC e u) f trace) ∧
        ssz_child_level.machine.admissible (cenvC e u) (mcC u) (clArgs a lv w (idxN e) i s) ∧
        Ssz.Contract.ChildLevel.spec.entry (mcC u) (clArgs a lv w (idxN e) i s) ∧
        Inv e m a (X86.step c853 u).mem ∧ Frame.SlotAgree m (mcC u) a.type i s ∧
        (X86.step c853 u).mem.readSize .q (nv (idxN e)) = nv q := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  have sp := h.sp_toNat
  have al := h.aligned
  have st := h.callC_step_eq u c
  have cr := c.cr
  obtain ⟨lo, wq, we⟩ := st_fit cr.st
  have mod_w : SameOff (ScrMod e m a) u.mem (X86.step c853 u).mem := fun p hp => by
    by_cases q' : (e.cpu.regs.get .rsp).toNat - 208 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 200
    · exact absurd (Or.inr ⟨h.stack_frame p (by omega) (by omega), by omega⟩) hp
    · exact h.mcC_eq u c p (by omega)
  have inv1 : Inv e m a (X86.step c853 u).mem := h.inv_frame hb cr.inv mod_w
  have hs := h.bp_setup hb inv1
  have offS : ∀ x n, x + n ≤ 2 ^ 64 → (∀ j < n, writable m a (nv (x + j))) →
      SameBytes (fun p => u.mem.read p) (mcC u) x n := fun x n hx hw j hj =>
    h.mcC_off u c _ (h.writable_not_stack (hw j hj))
  have lvSame : SameBytes (fun p => u.mem.read p) (mcC u) lv 80 :=
    offS lv 80 (by omega) (fun j hj => h.scr_w _ (by omega) (by omega))
  have wg := Ssz.X86_64.ssz_build_proof.LevelState.work_ge h.entry cr.st
  have st1 : LevelState m (mcC u) a lv w i s := state_same cr.st lvSame
    (offS w 8 (by omega) (fun j hj => h.scr_w _ (by omega) (by omega)))
  have lvEq : levelAt (mcC u) lv = levelAt (fun p => u.mem.read p) lv := Frame.levelAt_same lvSame
  obtain ⟨m0, c0, _, _, _, _, _⟩ := SubtreeContract.walkOf_same _ _ _ st1.level.2
  have hmode : (levelAt (mcC u) lv).mode ≠ modePacked := by rw [m0]; exact c.mode
  have hq : q < (levelAt (mcC u) lv).count := by rw [c0]; exact c.qlt
  have hroom : 104 ≤ workSize (mcC u) w := by
    have hlr := ChildShape.leaf_room m a.type i s (refL m a i s) q h.entry.1.1 ⟨cr.st.level.1, Or.inl rfl⟩ c.mode c.qlt
    have hn := st1.need
    have := Ssz.X86_64.ssz_build_proof.work_need_ge (m := m) (d := a.type) (i := i) h.entry.1.1 st1.level.1.1
    unfold Ssz.Contract.L0.leafWorkNeed at hlr
    unfold levelSize at hlr
    omega
  have we1 := (st_fit st1).2.2
  have iN : idxN e = (e.cpu.regs.get .rsp).toNat - 200 + 48 := rfl
  have qword : (X86.step c853 u).mem.readSize .q (nv (idxN e)) = nv q := by
    have e48 : nv (idxN e) = SP e + BitVec.ofNat 64 48 := (h.sp_add 48 (by omega)).symm
    rw [e48, h.frame_word mod_w 48 (by omega), ← e48]; exact c.qw
  have hx : HoldsU64 (mcC u) (idxN e) q := ⟨c.qf, ssz_hash_tree_root.u64_of_read _ _ _ (by omega) c.qf qword⟩
  have xApart : Apart (idxN e) 8 a.scratch (scratchSize m a.scratch) :=
    ssz_hash_tree_root.apart_of (idxN e) 8 a.scratch (scratchSize m a.scratch) (by decide) (by omega) (by omega)
      (by omega) (stack e) (writable m a)
      (fun i hi => h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
      (fun i hi => h.scr_w _ (by omega) (by omega)) (fun p st w => h.writable_not_stack w st)
  obtain ⟨ent, res, incl, inclW⟩ := CallSite.BuildProofCall.childLevel_call (x := idxN e) h.entry hs hb st1
    (by omega) (by unfold Fits; omega) xApart hx hmode hq hroom
  have hzero := h.zero_word hb inv1
  have t := h.adm.valid.text
  have ze := ssz_hash_tree_root.zero_end
  have zcode : ∀ p, Within (ctxZero (mcC u) (ctxOf a)) (65 * 32) p → code e.link p := by
    intro p hp
    rw [hzero] at hp
    unfold Within at hp
    left
    rw [BitVec.toNat_sub]
    have bl := e.link.base.isLt
    rw [show 2 ^ 64 - e.link.base.toNat + p.toNat = (p.toNat - e.link.base.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have xStack : ∀ p, Within (idxN e) 8 p → stack e p := fun p q' => by
    unfold Within at q'; exact h.stack_frame p (by omega) (by omega)
  have rdOk : ∀ p, Ssz.Contract.ChildLevel.readable (mcC u) (clArgs a lv w (idxN e) i s) p →
      readable m a p ∨ writable m a p ∨ Within (idxN e) 8 p ∨ code e.link p := by
    intro p hp
    rcases incl p hp with q' | q' | q' | q'
    · exact Or.inl q'
    · exact Or.inr (Or.inl q')
    · exact Or.inr (Or.inr (Or.inl q'))
    · exact Or.inr (Or.inr (Or.inr (zcode p q')))
  have g (r' : GPR) (hq : r' ≠ .rsp) : (cenvC e u).cpu.regs.get r' = u.regs.get r' := by
    show (X86.step c853 u).regs.get r' = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
  have code_same : ∀ p, code e.link p → (X86.step c853 u).mem.read p = e.cpu.mem.read p :=
    fun p hc => h.code_same inv1 p hc
  have adm : Admissible child_level (ssz_child_level.args (clArgs a lv w (idxN e) i s))
      (Ssz.Contract.ChildLevel.readable (mcC u) (clArgs a lv w (idxN e) i s))
      (Ssz.Contract.ChildLevel.writable (mcC u) (clArgs a lv w (idxN e) i s)) (cenvC e u) (mcC u) := by
    exact {
      valid := h.adm.valid
      loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
      live := by show (X86.step c853 u).ms = none; rw [st]; exact cr.live
      pc := by show (X86.step c853 u).rip = _; rw [st]; rfl
      memory := fun _ => rfl
      argCount := by simp [ssz_child_level.args]
      argFit := by
        have sc : scrCtx = 96 := rfl
        intro x hx
        simp only [ssz_child_level.args, clArgs, ctxOf, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with q' | q' | q' | q' <;> rw [q'] <;> omega
      argValues := by
        intro i hi
        match i, hi with
        | 0, _ => show (cenvC e u).cpu.regs.get .rdi = nv (a.scratch + scrCtx); rw [g _ (by decide), c.rdi]; rfl
        | 1, _ => show (cenvC e u).cpu.regs.get .rsi = nv lv; rw [g _ (by decide), c.rsi]
        | 2, _ => show (cenvC e u).cpu.regs.get .rdx = nv (idxN e); rw [g _ (by decide), c.rdx]
        | 3, _ => show (cenvC e u).cpu.regs.get .rcx = nv (w + 8); rw [g _ (by decide), c.rcx]
      direction := by show (X86.step c853 u).flags.df = false; rw [st]; exact cr.df
      aligned := by rw [h.cenvC_rsp u c, toNat_ofNat_lt (by omega)]; omega
      stackFits := by rw [h.cenvC_rsp u c, toNat_ofNat_lt (by omega)]; show 104 ≤ _ ∧ _; omega
      returnCanonical := by
        show canonical ((X86.step c853 u).mem.readSize .q ((X86.step c853 u).regs.get .rsp)) = true
        rw [st]; simp only [Regs.get_set_same]; rw [load_store]
        exact pcOf_canonical bp member e.link h.adm.valid _ (by rw [size_eq]; omega)
      stackApart := by
        intro p hp
        have cs' := h.cstackC_sub u c p hp
        have pr := (h.cstackC_iff u c p).mp hp
        refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => h.writable_not_stack (inclW p wr) cs'⟩
        rcases rdOk p rd with q' | q' | q' | q'
        · exact h.readable_not_stack q' cs'
        · exact h.writable_not_stack q' cs'
        · unfold Within at q'; omega
        · exact h.code_not_stack q' cs'
      dataApart := fun p wr hc => h.adm.dataApart p (inclW p wr) hc
      codePerm := h.adm.codePerm
      stackPerm := fun p hp => h.adm.stackPerm p (h.cstackC_sub u c p hp)
      readPerm := fun p rd => by
        rcases rdOk p rd with q' | q' | q' | q'
        · exact h.adm.readPerm p q'
        · exact (h.adm.writePerm p q').1
        · exact (h.adm.stackPerm p (xStack p q')).1
        · exact (h.adm.codePerm p q').1
      writePerm := fun p hp => h.adm.writePerm p (inclW p hp) }
  have eq := (LocalCall.equal_iff _ _ _ _).mp ssz_child_level.equal _ _ ent
  have text0 : TextLoaded e.link u.mem := h.inv_text cr.inv
  have fetched := fetch_listed bp member e.link 853 c853 l_c853 u c.rip cr.live text0
  have ra : (cenvC e u).cpu.mem.readSize .q ((cenvC e u).cpu.regs.get .rsp) = pcAt e.link 858 := by
    show (X86.step c853 u).mem.readSize .q ((X86.step c853 u).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvC e u).cpu.mem.readSize .q ((cenvC e u).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ j, fetchLinked e.link t = some j → Crypto.X86_64.isReturn j = false := by
    intro t tr tt j fj
    have f2 := fetch_listed bp member e.link 858 _ l_next0 {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; rfl
  have sp192 : SP e - 8 = nv ((e.cpu.regs.get .rsp).toNat - 208) := by
    unfold SP; rw [← h.rsp_sub 200 (by omega), ← h.rsp_sub 208 (by omega)]; bv_omega
  have hR : ((cenvC e u).cpu.regs.get .rsp).toNat + 8 + 208 = (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [h.cenvC_rsp u c, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link u c853 = some "ssz_child_level" := by
    simp only [callName, c853]
    rw [c.rip, c853_target, ssz_level_leaf.calleeName_cl e.link h.adm.valid]
  obtain ⟨trace, f, run, Pc, hr, ex, G, R, fl', ft⟩ := call_piece (N := 5792) (Al := Allowed e m a) (C := CallOk)
    (spec := Ssz.Contract.ChildLevel.spec) eq cr.live fetched rfl (cenvC e u) rfl rfl ⟨adm, rfl⟩ notRet
    (by rw [c853, accessOf_call])
    (fun j hj => by
      rw [cr.rsp, sp192, nv_add, toNat_ofNat_lt (by omega)]
      exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (by rw [cr.rsp, h.depth_sp]; omega)
    (h.cstackC_sub u c) (Nat.le_refl _)
    (depC_of hR (by rw [h.cenvC_rsp u c, toNat_ofNat_lt (by omega)]; show 104 ≤ _; omega)
      (by show 208 + 104 ≤ 5792; omega) r.2)
    (fun p hp ns => by
      show readable m a p ∨ writable m a p ∨ code e.link p
      rcases rdOk p hp with q' | q' | q' | q'
      · exact Or.inl q'
      · exact Or.inr (Or.inl q')
      · exact absurd (xStack p q') ns
      · exact Or.inr (Or.inr q'))
    (fun p hp _ => ⟨inclW p hp, Or.inr (Or.inl (inclW p hp))⟩)
    (fun c' hc => by rw [hcn] at hc; cases hc; show _ ∈ spec.callees; simp [spec])
    (fun c' hc => by
      simp [Ssz.Contract.ChildLevel.spec] at hc
      subst hc; show _ ∈ spec.callees; simp [spec])
  have idxEq : Ssz.Contract.ChildLevel.idx (mcC u) (clArgs a lv w (idxN e) i s) = q := hx.2
  have stepsle : trace.length ≤ 120 + 5 * q + 9 * 2 ^ 64 := by
    have := G.steps; rw [hr] at this
    have hu := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt (mcC u)
      ((Ssz.Contract.ChildLevel.L (mcC u) (clArgs a lv w (idxN e) i s)).a + 8)
    have e2 : ssz_child_level.stepBound (mcC u) (clArgs a lv w (idxN e) i s) = 120 + 5 * Ssz.Contract.ChildLevel.idx (mcC u) (clArgs a lv w (idxN e) i s) +
        9 * u64At (mcC u) ((Ssz.Contract.ChildLevel.L (mcC u) (clArgs a lv w (idxN e) i s)).a + 8) := rfl
    rw [e2, idxEq] at this
    have hl : (project (cenvC e u) f trace).steps = trace.length := rfl
    omega
  have cmod : ∀ p, stack (cenvC e u) p → stack e p ∧ p.toNat < (SP e).toNat := fun p hp => by
    have := (h.cstackC_iff u c p).mp hp
    exact ⟨h.cstackC_sub u c p hp, by omega⟩
  have unch : ∀ p, ¬Within (w + 8) levelSize p → ¬Ssz.Contract.L0.walkBytes lv p → ¬(stack e p ∧ p.toNat < (SP e).toNat) →
      f.mem.read p = u.mem.read p := by
    intro p n1 n2 n3
    have := G.unchanged p (fun q' => q'.elim n1 n2) (fun q' => n3 (cmod p q'))
    rw [hr] at this
    refine this.trans (h.mcC_eq u c p ?_)
    exact (by
      by_contra q'
      exact n3 ⟨h.stack_frame p (by omega) (by omega), by omega⟩)
  have mod : SameOff (ScrMod e m a) u.mem f.mem := by
    intro p hp
    apply unch
    · intro q'; exact hp (Or.inl (by unfold Within at q' ⊢; unfold levelSize at q'; omega))
    · intro q'; exact hp (Or.inl (by unfold Ssz.Contract.L0.walkBytes Within at q'; unfold Within; omega))
    · exact fun q' => hp (Or.inr q')
  have gr (r' : GPR) (hq : r' ∈ calleeSaved) (v : Val) (hv : u.regs.get r' = v) : f.regs.get r' = v := by
    rw [R.2.2.1 r' hq]
    have : r' ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
    rw [g r' this, hv]
  have gres := G.result
  rw [hr] at gres
  obtain ⟨hgp, hok⟩ := res _ _ gres
  rw [lvEq] at hgp hok
  have hA := CallSite.BuildProofCall.slotAgree h.entry hs st1.level.1 st1.sub
  refine ⟨_, f, trace.length, stepsle, Pc, ⟨fl', ft, R.2.2.2, by rw [R.1, ra], ?_,
    gr .rbx (by simp [calleeSaved]) _ cr.rbx, gr .rbp (by simp [calleeSaved]) _ cr.rbp,
    gr .r15 (by simp [calleeSaved]) _ cr.r15, gr .r12 (by simp [calleeSaved]) _ cr.r12,
    gr .r13 (by simp [calleeSaved]) _ cr.r13, gr .r14 (by simp [calleeSaved]) _ cr.r14, cr.st, mod, unch,
    fun hg => by have s : (f.regs.get .rax).toNat = Status.PATH_INTO_GAP := (hgp hg).1; exact s,
    fun hg => BitVec.eq_of_toNat_eq (by have s : (f.regs.get .rax).toNat = Status.OK := (hok hg).1; rw [s]; rfl),
    fun hg => (hok hg).2.1⟩,
    trace, rfl, rfl, by rw [hr] at ex; exact ex, ⟨adm, rfl⟩, ent, inv1, hA, qword⟩
  rw [R.2.1, h.cenvC_rsp u c]; unfold SP; rw [nv_add]
  exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 208 + 8 = _; omega)

end Setup

end Ssz.X86_64.ssz_build_proof
