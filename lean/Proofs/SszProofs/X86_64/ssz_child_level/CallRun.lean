import SszProofs.X86_64.ssz_child_level.CallAdm
import SszProofs.X86_64.ssz_hash_pair.Witness

/-! The `call` at offset 0x11c through `LocalCall.call` with `ssz_value_level.equal`: a piece
from the `call` to the instruction after it, and the state there (`After`). -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The state after the callee returns. -/
structure After (e : Env) (m : Bytes) (a : Args) (f : Cpu) : Prop where
  live : f.ms = none
  text : TextLoaded e.link f.mem
  rip : f.rip = pcAt e.link 0x121
  rsp : f.regs.get .rsp = SP e
  saved : Saved e f.mem
  hold : HoldsLevel f.mem.read a.child (childLevel (D m a) m (L m a) (idx m a)).1
  walkI : u64At f.mem.read (a.level + 64) = (cw m a).1
  walkV : u64At f.mem.read (a.level + 72) = (cw m a).2
  keep : ∀ p, ¬stack e p → ¬walkBytes a.level p → ¬Within a.child levelSize p → f.mem.read p = m p

theorem calleeName_vl (link : Link) (valid : link.Valid) :
    calleeName link (link.base + BitVec.ofNat 64 ssz_value_level.vl.offset) = "ssz_value_level" := by
  unfold calleeName
  have ne : link.base + BitVec.ofNat 64 ssz_value_level.vl.offset ≠ link.sha := by
    intro c
    have t := valid.text
    have ap := valid.apart
    have := congrArg BitVec.toNat c
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 ssz_value_level.vl.offset).toNat = 0x80 from rfl] at this
    have ts : textSize = 0x2e40 := rfl
    have is : Crypto.X86_64.image.size = 1200 := ssz_hash_pair.Witness.image_size
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [if_neg ne]
  have hf : (fun r : Routine => link.base + BitVec.ofNat 64 r.offset == link.base + BitVec.ofNat 64 ssz_value_level.vl.offset) =
      (fun r : Routine => BitVec.ofNat 64 r.offset == BitVec.ofNat 64 ssz_value_level.vl.offset) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => by have := congrArg (· - link.base) h; simpa using this, fun h => by rw [h]⟩
  rw [hf]
  decide +kernel

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem level_out2 (d : Nat) (hd : d + 8 ≤ 96) :
    a.level + d + 8 ≤ (e.cpu.regs.get .rsp).toNat - 96 ∨ (e.cpu.regs.get .rsp).toNat + 8 ≤ a.level + d := by
  have lf := h.levelFits
  have r := h.room
  by_contra hc
  have q := h.level_not_stack (nv (max (a.level + d) ((e.cpu.regs.get .rsp).toNat - 96)))
    ⟨by rw [toNat_ofNat_lt (by omega)]; omega, by rw [toNat_ofNat_lt (by omega)]; omega⟩
  apply q
  rw [h.stack_iff, toNat_ofNat_lt (by omega)]; omega

theorem call_run (s : Cpu) (c : AtCall e m a s) :
    ∃ tr f k, k ≤ 64 ∧ Piece e m a s f tr (1 + k) ∧ After e m a f := by
  have r := h.room
  have lf := h.levelFits
  have st := h.call_step_eq s c
  obtain ⟨ent, vleq, incl, unch⟩ := h.call_frame s c
  have adm := h.call_admissible s c
  have eq := (LocalCall.equal_iff _ _ _ _).mp ssz_value_level.equal _ _ ent
  have text0 : TextLoaded e.link s.mem := h.keep_text c.keep
  have fetched := fetch_listed e.link 0x11c callI l284 s c.rip c.live text0
  have ra : (cenv e s).cpu.mem.readSize .q ((cenv e s).cpu.regs.get .rsp) = pcAt e.link 0x121 := by
    show (X86.step callI s).mem.readSize .q ((X86.step callI s).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenv e s).cpu.mem.readSize .q ((cenv e s).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ j, fetchLinked e.link t = some j → Crypto.X86_64.isReturn j = false := by
    intro t tr tt j fj
    have f2 := fetch_listed e.link 0x121 (zeroD .rax) l289 {t with ms := none} (by rw [← ra]; exact tr) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; rfl
  obtain ⟨trace, f, run, full, bal, rn, hcl, hr, ex, G, R, fl, ft⟩ :=
    LocalCall.call eq c.live fetched rfl (cenv e s) rfl rfl adm notRet
  have stepsle : trace.length ≤ 64 := by
    have := G.steps; rw [hr] at this; exact this
  -- the memory after the callee
  have after_eq : ∀ p, ¬Within a.child levelSize p → ¬stack (cenv e s) p →
      f.mem.read p = (X86.step callI s).mem.read p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hr] at this; exact this
  have mem_call : ∀ p, ¬((e.cpu.regs.get .rsp).toNat - 96 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 88) →
      (X86.step callI s).mem.read p = s.mem.read p := by
    intro p hp; rw [st]; show (s.mem.writeSize .q _ _).read p = _
    rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
  have child_ns : ∀ p, Within a.child levelSize p → ¬stack e p := fun p w => h.writable_not_stack (Or.inl w)
  have cs_ns : ∀ p, ¬stack e p → ¬stack (cenv e s) p := fun p n c' => n (h.cstack_sub s c p c')
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  have rsp96 : e.cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 96) + 96 := by
    rw [← h.rsp_sub 96 (by omega)]; bv_omega
  refine ⟨(s.rip, callI) :: trace, f, trace.length, stepsle, ⟨full, by simp [Nat.add_comm], bal, ?dep, ?safe, ?calls⟩, ?after⟩
  case dep =>
    intro x hx
    simp only [List.map_cons, observe, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [c.rsp]; exact dsp
    · have l := LocalCall.le_stackUse (cenv e s) (observe (cenv e s).cpu (trace.map Prod.snd)) x hx
      have gs := G.stack; rw [hr] at gs
      have z : ((cenv e s).cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8 :=
        Nat.le_trans l (by simpa [project, Ssz.Contract.ValueLevel.spec] using gs)
      rw [h.cenv_rsp s c] at z
      rw [rsp96, show nv ((e.cpu.regs.get .rsp).toNat - 96) + 96 + 8 - x.1.regs.get .rsp =
        (nv ((e.cpu.regs.get .rsp).toNat - 96) + 8 - x.1.regs.get .rsp) + 96 by bv_omega, BitVec.toNat_add]
      rw [show (96 : Val).toNat = 96 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  case safe =>
    intro w p hp
    have obs : observe s (((s.rip, callI) :: trace).map Prod.snd) =
        [(s, callI)] ++ observe (X86.step callI s) (trace.map Prod.snd) := rfl
    rw [obs, dataBytes_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨⟨acc, ha, _, j, hj, rfl⟩, ns, _⟩ := mem_dataBytes hp
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, callI, accessOf_call,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      simp only at ns hj
      have hs : stack e (s.regs.get .rsp - 8 + BitVec.ofNat 64 j) := by
        rw [c.rsp, show SP e - 8 = e.cpu.regs.get .rsp - 96 by unfold SP; rw [← h.rsp_sub 88 (by omega)]; bv_omega]
        exact h.stack_sub 96 (by decide) j hj
      exact absurd hs ns
    · obtain ⟨⟨acc, ha, hw, j, hj, rfl⟩, ns, nc⟩ := mem_dataBytes hp
      rcases LocalCall.byte_cases (cenv e s) w _ acc ha hw j hj with s1 | s1 | s1
      · exact absurd (h.cstack_sub s c _ s1) ns
      · exact absurd s1 nc
      · cases w <;> simp only [Allowed, if_true, Bool.false_eq_true, if_false]
        · have gr := G.reads _ (by rw [hr]; exact s1)
          rcases gr with rd | wr
          · rcases incl _ rd with r1 | r2
            · exact Or.inl r1
            · exact absurd (by rw [h.stack_iff]; unfold Within at r2; omega) ns
          · exact Or.inr (Or.inl wr)
        · have gw := G.writes _ (by rw [hr]; exact s1)
          exact Or.inl gw
  case calls =>
    intro nm hn
    have obs : observe s (((s.rip, callI) :: trace).map Prod.snd) =
        (s, callI) :: observe (X86.step callI s) (trace.map Prod.snd) := rfl
    rw [obs] at hn
    simp only [Machine.calls, List.filterMap_cons] at hn
    have cn : callName e.link s callI = some "ssz_value_level" := by
      simp only [callName, callI]
      rw [c.rip, call_target, calleeName_vl e.link h.adm.valid]
    rw [cn] at hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl | hn
    · rfl
    · have gc := G.calls nm (by rw [hr]; exact hn)
      simp [Ssz.Contract.ValueLevel.spec] at gc
  case after =>
    refine ⟨fl, ft, by rw [R.1, ra], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [R.2.1, h.cenv_rsp s c]; unfold SP; rw [nv_add]
      exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 96 + 8 = _; omega)
    · intro p lo hi
      have ns' : ¬stack (cenv e s) p := fun cs' => by rw [h.cstack_iff s c] at cs'; omega
      have nc : ¬Within a.child levelSize p := fun w => child_ns p w (by rw [h.stack_iff]; omega)
      rw [after_eq p nc ns', mem_call p (by omega)]; exact c.saved p lo hi
    · have gr := G.result
      rw [hr] at gr
      obtain ⟨_, hl⟩ := gr
      rw [vleq] at hl
      exact hl
    · rw [← c.walkI]
      apply u64_congr
      intro i hi
      have lt : a.level + 64 + i < 2 ^ 64 := by omega
      have ns : ¬stack e (nv (a.level + 64 + i)) := h.level_not_stack _ (by
        show _ ≤ (nv _).toNat ∧ _; rw [toNat_ofNat_lt lt]; omega)
      have nc : ¬Within a.child levelSize (nv (a.level + 64 + i)) := by
        have acl := h.entry.2.2.2.2.2.2.2.2.2.2.1
        unfold Within levelSize; unfold Apart levelSize at acl; rw [toNat_ofNat_lt lt]; omega
      rw [after_eq _ nc (cs_ns _ ns), mem_call _ (fun x => ns (by rw [h.stack_iff]; omega))]
    · rw [← c.walkV]
      apply u64_congr
      intro i hi
      have lt : a.level + 72 + i < 2 ^ 64 := by omega
      have ns : ¬stack e (nv (a.level + 72 + i)) := h.level_not_stack _ (by
        show _ ≤ (nv _).toNat ∧ _; rw [toNat_ofNat_lt lt]; omega)
      have nc : ¬Within a.child levelSize (nv (a.level + 72 + i)) := by
        have acl := h.entry.2.2.2.2.2.2.2.2.2.2.1
        unfold Within levelSize; unfold Apart levelSize at acl; rw [toNat_ofNat_lt lt]; omega
      rw [after_eq _ nc (cs_ns _ ns), mem_call _ (fun x => ns (by rw [h.stack_iff]; omega))]
    · intro p ns nw nc
      rw [after_eq p nc (cs_ns p ns)]
      exact unch p ns nw

end Setup

end Ssz.X86_64.ssz_child_level
