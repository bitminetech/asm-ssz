import SszProofs.X86_64.ssz_decode_value.Main
import SszProofs.X86_64.ssz_deserialize.WriteEntry
import SszProofs.X86_64.ssz_deserialize.DecodeKeep
import SszProofs.X86_64.ssz_deserialize.WriteBytes
import SszProofs.X86_64.ssz_deserialize_size.Final

namespace Ssz.X86_64.ssz_deserialize

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add Saved)
open Ssz.X86_64.ssz_hash_tree_root (read_same u64_of_read)
open Ssz.X86_64.DeSer (DecSite cenvD mcD slN curN callI call_target calleeName_dvd)
open Ssz.X86_64.ssz_decode_value (specW machineW readableW writableW writableW_sub storesIn admissible_sub)
open Ssz.Proofs.Reference.CallSite.DecodeTop
open Ssz.Proofs.Reference.DecodePadding (resultKeep)

set_option maxRecDepth 100000
set_option maxHeartbeats 1200000

structure WriteReturned (r : Routine) (e : Env) (m : Bytes) (a : Args) (X : Address → Prop) (j size : Nat)
    (dc : Val) (w f : Cpu) (st : DState) : Prop where
  live : f.ms = none
  df : f.flags.df = false
  rip : f.rip = pcOf r e.link (j + 5)
  rsp : f.regs.get .rsp = SP e
  regs : ∀ g ∈ calleeSaved, f.regs.get g = w.regs.get g
  mm : Mm e m a 1 X f.mem
  fin : f.mem.readSize .q (nv (a.scratch + 120)) = nv (startOf m a + countOf m a)
  same : ∀ p, ((e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat ∨ ¬stack e p) → ¬Within (curN e) 16 p →
    ¬Within a.value size p → f.mem.read p = w.mem.read p
  result : resultKeep (mcD dc w) (writeArgs m a e size) (f.regs.get .rax).toNat f.mem.read
  mode : Ssz.Contract.DecodeValue.writes (mcD dc w) (writeArgs m a e size) = true
  top : TopSetup m (mcD dc w) a.type (a.scratch + 96) (slN e) (curN e) (startOf m a) (countOf m a) a.value
    (u64At (mcD dc w) (curN e + 8))
  entry : Ssz.Contract.DecodeValue.entry (mcD dc w) (writeArgs m a e size)
  status : f.regs.get .rax = 0
  pos : HoldsU64 f.mem.read (curN e) st.pos
  next : HoldsU64 f.mem.read (curN e + 8) st.next

/-- The decoded instruction trace and its admissible entry in the writing pass. -/
def WriteCallObserved (e : Env) (m : Bytes) (a : Args) (size : Nat) (dc : Val)
    (w f : Cpu) (tr : List (Val × Instr)) : Prop :=
  ∃ B trace, tr = (w.rip, callI dc) :: trace ∧ B ≤ 3872 ∧
    machineW.admissible (cenvD e dc w B) (mcD dc w) (writeArgs m a e size) ∧
    Exec (cenvD e dc w B) f (project (cenvD e dc w B) f trace)

private theorem valueWritableAt {m : Bytes} {a : Ssz.Contract.DecodeValue.Args} {p : Address}
    (mode : Ssz.Contract.DecodeValue.writes m a = true)
    (hp : Ssz.Contract.DecodeValue.valueRegion m a p) :
    Ssz.Contract.DecodeValue.writable m a p := by
  apply (ssz_decode_value.writable_iff m a p).mpr
  exact Or.inr ⟨mode, (ssz_decode_value.inRegion_iff m a p).mpr hp⟩

private theorem valueOffStack {m : Bytes} {a : Ssz.Contract.DecodeValue.Args} {ce : Env}
    (ent : Ssz.Contract.DecodeValue.entry m a)
    (disj : ∀ p, stack ce p → ¬Ssz.Contract.DecodeValue.writable m a p)
    (mode : Ssz.Contract.DecodeValue.writes m a = true) :
    ∀ p, Ssz.Contract.DecodeValue.valueRegion m a p → ¬stack ce p ∧ ¬Within a.cursor 16 p := by
  intro p hp
  have hw := valueWritableAt (m := m) (a := a) (p := p) mode hp
  have sep := (Ssz.Contract.DecodeValue.writeRegion_iff m a).mp ent.2.2.2.2.2.2.2.2.2.2.2.2.2.1 mode
  exact ⟨fun hs => disj p hs hw, (sep.2.1 p hp).1⟩

namespace Setup
variable {r : Routine} {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem write_call_observed {X : Address → Prop} {j form size : Nat}
    (S : DecSite r j) (hb : Big m a) (w : Cpu) (c : AtCall r e m a 1 X a.value j form w)
    (hform : form = (deSlot (descriptorAt m a.type) a.value).form)
    (extent : writtenExtent m a = size) (includeValue : ∀ p, Within a.value size p → X p)
    (hfit : a.value + size < 2 ^ 64)
    (hmem : (rootNode m a.type).sszSize ≠ 0 → size = (rootNode m a.type).memSize)
    {st' : DState} (hwalk : deTopWalk (descriptorAt m a.type) m a.value (startOf m a) (countOf m a) = .ok (st', size)) :
    ∃ tr f k, k ≤ 2 ^ (72 * 23) ∧ SPiece e m a w f tr (1 + k) ∧ WriteReturned r e m a X j size S.dc w f st' ∧
      WriteCallObserved e m a size S.dc w f tr := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  have dsp := h.dsp
  have st := h.call_step_eq S w c
  have cN : curN e = (e.cpu.regs.get .rsp).toNat - 88 := rfl
  have sN : slN e = (e.cpu.regs.get .rsp).toNat - 120 := rfl
  obtain ⟨B, hBd, B3872, ent, adm', res, rdOk, wrb, top⟩ := h.write_entry S hb w c hform extent hfit hmem hwalk
  have rank22 : ssz_decode_value.rank (mcD S.dc w) (writeArgs m a e size) ≤ 22 := by
    have size := ssz_decode_value.boundW_eq (mcD S.dc w) (writeArgs m a e size)
    omega
  have slotStack : ∀ p, Within (slN e) 32 p → stack e p := fun p q => by
    unfold Within at q; exact h.stack_frame p (by omega) (by omega)
  have curStack : ∀ p, Within (curN e) 16 p → stack e p := fun p q => by
    unfold Within at q; exact h.stack_frame p (by omega) (by omega)
  have g (q : GPR) (hq : q ≠ .rsp) : (cenvD e S.dc w B).cpu.regs.get q = w.regs.get q := by
    show (X86.step (callI S.dc) w).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
  have rspc := h.cenv_rsp S w c B
  have cs := h.cstack_sub S w c B3872
  have eq : LocalCall.EqualAt specW .x86_64 ssz_decode_value.stepBound machineW (mcD S.dc w) (writeArgs m a e size) := by
    intro c' hadm
    exact ssz_decode_value.equalW_of_body (ssz_decode_value.body_of_paths ssz_decode_value.paths)
      c' _ _ ent hadm
  have subR : ∀ p, readableW (mcD S.dc w) (writeArgs m a e size) p →
      Ssz.Contract.DecodeValue.readable (mcD S.dc w) (writeArgs m a e size) p ∨
        Ssz.Contract.DecodeValue.writable (mcD S.dc w) (writeArgs m a e size) p := by
    intro p hp
    rcases hp with hr | ⟨mode, hv⟩
    · exact Or.inl hr
    · exact Or.inr ((ssz_decode_value.writable_iff _ _ _).mpr (Or.inr ⟨mode, hv⟩))
  have subW := writableW_sub storesIn ent
  have admW : machineW.admissible (cenvD e S.dc w B) (mcD S.dc w) (writeArgs m a e size) :=
    ⟨admissible_sub subR subW adm'.1, adm'.2⟩
  have text0 : TextLoaded e.link w.mem := h.mm_text c.mm
  have fetched := fetch_listed r S.member e.link j (callI S.dc) S.l_call w c.rip c.live text0
  have ra : (cenvD e S.dc w B).cpu.mem.readSize .q ((cenvD e S.dc w B).cpu.regs.get .rsp) = pcOf r e.link (j + 5) := by
    show (X86.step (callI S.dc) w).mem.readSize .q ((X86.step (callI S.dc) w).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvD e S.dc w B).cpu.mem.readSize .q ((cenvD e S.dc w B).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ i, fetchLinked e.link t = some i → Crypto.X86_64.isReturn i = false := by
    intro t tr tt i fj
    have f2 := fetch_listed r S.member e.link (j + 5) S.nxt S.l_nxt {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; exact S.nr
  have sp128 : SP e - 8 = nv ((e.cpu.regs.get .rsp).toNat - 128) := by
    unfold SP; rw [← h.rsp_sub 120 (by omega), ← h.rsp_sub 128 (by omega)]; bv_omega
  have hR : ((cenvD e S.dc w B).cpu.regs.get .rsp).toNat + 8 + 128 = (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [rspc, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link w (callI S.dc) = some "ssz_decode_value" := by
    simp only [callName, callI]
    rw [c.rip, call_target S]; exact congrArg some (calleeName_dvd e.link h.adm.valid)
  obtain ⟨trace, f, run, P, hr, ex, G, Rt, fl', _ft⟩ := call_piece (N := 4000) (Al := Allowed e m a) (C := CallOk)
    (spec := specW) (stepBound := ssz_decode_value.stepBound) (r := ssz_decode_value.dv) (argsOf := ssz_decode_value.args)
    (boundOf := ssz_decode_value.boundW) (mc := mcD S.dc w) (a := writeArgs m a e size)
    eq c.live fetched rfl (cenvD e S.dc w B) rfl rfl admW notRet
    (by rw [callI, accessOf_call])
    (fun i hi => by
      rw [c.rsp, sp128, nv_add, toNat_ofNat_lt (by omega)]
      exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (by rw [c.rsp]; exact dsp)
    cs (le_of_eq hBd.symm)
    (depC_of hR (by rw [rspc, toNat_ofNat_lt (by omega)]; show B ≤ _; omega)
      (by show 128 + B ≤ 4000; omega) rm.2)
    (fun p hp ns => by
      show readable m a p ∨ writable m a p ∨ code e.link p
      rcases subR p hp with r | wr
      · rcases rdOk p r with q | q | q | q | q
        · exact Or.inl q
        · exact Or.inr (Or.inl q)
        · exact absurd (slotStack p q) ns
        · exact absurd (curStack p q) ns
        · exact Or.inr (Or.inr q)
      · rcases wrb p wr with q | q
        · exact absurd (curStack p q) ns
        · exact Or.inr (Or.inl (Or.inl (extent.symm ▸ q))))
    (fun p hp ns => by
      rcases wrb p (subW p hp) with q | q
      · exact absurd (curStack p q) ns
      · exact ⟨Or.inl (extent.symm ▸ q), Or.inr (Or.inl (Or.inl (extent.symm ▸ q)))⟩)
    (fun c' hc => by rw [hcn] at hc; cases hc; rfl)
    (fun c' hc => by simp [specW, Ssz.Contract.DecodeValue.spec] at hc; exact hc)
  have mode : Ssz.Contract.DecodeValue.writes (mcD S.dc w) (writeArgs m a e size) = true := by
    have cw := h.mc_ctx S hb w c
    have wr : ctxWrite (mcD S.dc w) (a.scratch + 96) = 1 := by
      unfold ctxWrite
      exact u64_of_read _ _ _ (by omega) (by decide) (by
        rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact cw.write)
    show decide (ctxWrite (mcD S.dc w) (a.scratch + 96) = 1) = true
    rw [wr]; rfl
  have off := valueOffStack (m := mcD S.dc w) (a := writeArgs m a e size)
    (ce := cenvD e S.dc w B) ent (fun p hs => (adm'.1.stackApart p hs).2.2) mode
  have keeps := decodeResultKeep (m := mcD S.dc w) (a := writeArgs m a e size)
    (e := cenvD e S.dc w B) (run := run) ent G off
  rw [hr] at keeps
  have hver := res _ _ keeps.1
  unfold Verdict at hver
  rw [topWalk_ok hwalk] at hver
  have ax : f.regs.get .rax = 0 := BitVec.eq_of_toNat_eq (show (project (cenvD e S.dc w B) f trace).status = 0 from hver.1)
  have stepsle : trace.length ≤ 2 ^ (72 * 23) := by
    have := G.steps; rw [hr] at this
    exact Nat.le_trans this (Ssz.X86_64.DeSer.decode_step_bound _ _ rank22)
  have after_eq : ∀ p, ¬Ssz.Contract.DecodeValue.writable (mcD S.dc w) (writeArgs m a e size) p →
      ¬stack (cenvD e S.dc w B) p → f.mem.read p = mcD S.dc w p := by
    intro p n1 n2
    have := G.unchanged p (fun hw => n1 (subW p hw)) n2
    rw [hr] at this; exact this
  have same : ∀ p, ((e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat ∨ ¬stack e p) → ¬Within (curN e) 16 p → ¬Within a.value size p →
      f.mem.read p = w.mem.read p := by
    intro p hp nc nval
    have ns' : ¬stack (cenvD e S.dc w B) p := fun cs' => by
      rw [h.cstack_iff S w c B3872] at cs'
      rcases hp with hp | hp
      · omega
      · exact hp (cs p ((h.cstack_iff S w c B3872 p).mpr cs'))
    have nw : ¬Ssz.Contract.DecodeValue.writable (mcD S.dc w) (writeArgs m a e size) p := fun q => (wrb p q).elim nc nval
    rw [after_eq p nw ns']
    have : p.toNat < (e.cpu.regs.get .rsp).toNat - 128 ∨ (e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat := by
      rcases hp with hp | hp
      · exact Or.inr hp
      · have := (h.stack_iff p).not.mp hp; omega
    exact h.mc_eq S w c p this
  have nocur (p : Val) (ns : ¬stack e p) : ¬Within (curN e) 16 p := fun q => ns (curStack p q)
  have nw (p : Val) (hp : Within a.value size p) : writable m a p := Or.inl (extent.symm ▸ hp)
  have hvs (p : Val) (hp : stack e p) : ¬Within a.value size p := fun q => h.writable_not_stack (nw p q) hp
  have hvc (p : Val) (hp : CtxBytes a p) : ¬Within a.value size p := by
    intro hv
    have disj := h.entry.2.2.2.2.2.2.1
    have ext := writtenExtent_le m a
    rw [extent] at ext
    unfold Apart at disj
    unfold CtxBytes at hp
    rcases hp with hp | hp <;> unfold Within at hp hv <;> omega
  refine ⟨_, f, trace.length, stepsle, P, ⟨fl', Rt.2.2.2, by rw [Rt.1, ra], ?_, ?_, ?_, ?_, same,
    keeps, mode, top, ent, ax, hver.2.1, hver.2.2.1⟩, ?_⟩
  · rw [Rt.2.1, rspc]; unfold SP; rw [nv_add]
    exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 128 + 8 = _; omega)
  · intro q hq
    rw [Rt.2.2.1 q hq]
    have : q ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
    exact g q this
  · refine ⟨c.mm.xw, c.mm.hX, fun p ns nx => ?_, fun p lo hi => ?_, ?_⟩
    · rw [same p (Or.inr ns) (nocur p ns) (fun hval => nx (includeValue p hval))]
      exact c.mm.keep p ns nx
    · have hs := h.stack_frame p (by omega) (by omega)
      rw [same p (Or.inl (by omega)) (by unfold Within; omega) (hvs p hs)]
      exact c.mm.saved p lo hi
    · apply c.mm.ctx.transfer (by omega)
      intro p cb
      have ns : ¬stack e p := h.writable_not_stack (h.ctx_w hb p cb)
      exact same p (Or.inr ns) (nocur p ns) (hvc p cb)
  · have o : a.scratch + 120 + 8 ≤ 2 ^ 64 := by omega
    rw [← c.words.fin]
    apply read_same _ o
    intro k hk
    have ns : ¬stack e (nv (a.scratch + 120 + k)) :=
      h.writable_not_stack (h.scr_w _ (by omega) (by omega))
    have cb : CtxBytes a (nv (a.scratch + 120 + k)) := by
      right; unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    exact same _ (Or.inr ns) (nocur _ ns) (hvc _ cb)

  · exact ⟨B, trace, rfl, B3872, admW, hr ▸ ex⟩

theorem write_call {X : Address → Prop} {j form size : Nat}
    (S : DecSite r j) (hb : Big m a) (w : Cpu) (c : AtCall r e m a 1 X a.value j form w)
    (hform : form = (deSlot (descriptorAt m a.type) a.value).form)
    (extent : writtenExtent m a = size) (includeValue : ∀ p, Within a.value size p → X p)
    (hfit : a.value + size < 2 ^ 64)
    (hmem : (rootNode m a.type).sszSize ≠ 0 → size = (rootNode m a.type).memSize)
    {st' : DState} (hwalk : deTopWalk (descriptorAt m a.type) m a.value (startOf m a) (countOf m a) = .ok (st', size)) :
    ∃ tr f k, k ≤ 2 ^ (72 * 23) ∧ SPiece e m a w f tr (1 + k) ∧ WriteReturned r e m a X j size S.dc w f st' := by
  obtain ⟨tr, f, k, kb, run, returned, _⟩ :=
    h.write_call_observed S hb w c hform extent includeValue hfit hmem hwalk
  exact ⟨tr, f, k, kb, run, returned⟩

end Setup
end Ssz.X86_64.ssz_deserialize
