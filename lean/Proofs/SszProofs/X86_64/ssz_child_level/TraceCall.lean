import SszProofs.X86_64.ssz_child_level.TraceVar2

/-! The call of `ssz_value_level` with the callee's exact access list and length
(`ssz_value_level.Setup.final`), and the status and LEAVE with their exact access list. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The callee's access list and length, from its memory at the call `mc`. -/
abbrev calleeTr (mc : Bytes) (b : Ssz.Contract.ValueLevel.Args) (sp : Val) : Nat × List DataAccess :=
  ssz_value_level.trTop (u64At mc) b.ctx b.node b.slot b.level sp

/-- The pops of LEAVE; `S` is the frame base. -/
def accPost (S : Val) : List DataAccess :=
  [⟨false, S + 0x28, 8⟩, ⟨false, S + 0x28 + 8, 8⟩, ⟨false, S + 0x28 + 16, 8⟩, ⟨false, S + 0x28 + 24, 8⟩,
    ⟨false, S + 0x28 + 32, 8⟩, ⟨false, S + 0x28 + 40, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem callT (s : Cpu) (c : AtCall e m a s) :
    ∃ trace f, PT e s f ((s.rip, callI) :: trace)
      (1 + (calleeTr (fun p => (X86.step callI s).mem.read p) (cargs e m a) (nv ((e.cpu.regs.get .rsp).toNat - 96))).1)
      (⟨true, SP e - 8, 8⟩ ::
        (calleeTr (fun p => (X86.step callI s).mem.read p) (cargs e m a) (nv ((e.cpu.regs.get .rsp).toNat - 96))).2)
      ["ssz_value_level"] ∧
      f.ms = none ∧ TextLoaded e.link f.mem ∧ f.rip = pcAt e.link 0x121 ∧ f.regs.get .rsp = SP e := by
  have r := h.room
  have st := h.call_step_eq s c
  obtain ⟨ent, -, -, -⟩ := h.call_frame s c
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
  have vh := ssz_value_level.setup_of ent adm
  obtain ⟨t', f', -, run', cl', -, -, -, -, acc', len', -, nc', -⟩ := vh.final
  obtain ⟨rfl, rfl⟩ := finished_unique rn hcl run' cl'
  have csp := h.cenv_rsp s c
  rw [csp] at acc' len'
  have obs : observe s (((s.rip, callI) :: trace).map Prod.snd) =
      (s, callI) :: observe (X86.step callI s) (trace.map Prod.snd) := rfl
  have cn : callName e.link s callI = some "ssz_value_level" := by
    simp only [callName, callI]
    rw [c.rip, call_target, calleeName_vl e.link h.adm.valid]
  refine ⟨trace, f, ⟨full, ?_, bal, ?_, ?_⟩, fl, ft, by rw [R.1, ra], ?_⟩
  · rw [List.length_cons, len', Nat.add_comm]
  · rw [obs]
    show accessOf callI s ++ accessList (observe (cenv e s).cpu (trace.map Prod.snd)) = _
    rw [acc', callI, accessOf_call, c.rsp]; rfl
  · rw [obs]
    simp only [Machine.calls, List.filterMap_cons]
    rw [cn]
    have : Machine.calls (cenv e s).link (observe (cenv e s).cpu (trace.map Prod.snd)) = [] := nc'
    simp only [Machine.calls] at this
    exact congrArg _ this
  · rw [R.2.1, csp]; unfold SP; rw [nv_add]
    exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 96 + 8 = _; omega)

theorem postT {f : Cpu} (lf : f.ms = none) (tf : TextLoaded e.link f.mem) (pf : f.rip = pcAt e.link 0x121)
    (rf : f.regs.get .rsp = SP e) :
    ∃ tr W, PT e f W tr 8 (accPost (SP e)) [] ∧ W.ms = none ∧ W.rip = pcAt e.link 0x131 ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ W.mem = f.mem := by
  have room := h.room
  have p1 := one_pt e 0x121 (zeroD .rax) l289 f pf lf tf rfl rfl
  have st := zeroD_step f lf .rax 2
  set Z := X86.step (zeroD .rax) f with hZ
  have lZ : Z.ms = none := by rw [hZ, zeroD, st]; exact lf
  have pZ : Z.rip = pcAt e.link 0x123 := by rw [hZ, zeroD, st]; show f.rip + _ = _; rw [pf, pc_next]
  have rZ : Z.regs.get .rsp = SP e := by rw [hZ, zeroD, st]; show (f.regs.set .rax 0).get .rsp = _; simp [rf]
  have mZ : Z.mem = f.mem := by rw [hZ, zeroD, st]
  obtain ⟨lw, pw, rw', -⟩ := leave_final Z lZ 0x28 4
  obtain ⟨tr2, p2⟩ := block_pt e 0x123 (leaveCode 0x28 4) l_leave Z pZ
    (leave_straight Z lZ _ _ _ (by rw [mZ]; exact tf)) (leave_plain _ _)
  rw [leave_access Z lZ, rZ] at p2
  have mw := (leave_final Z lZ 0x28 4).2.2.2.2.2.2.2.2.2.2
  refine ⟨_, _, (p1.append p2).congr rfl rfl (by simp [zeroD, accessOf_binRegReg, accPost]) rfl, lw,
    by rw [pw, pZ, pc_next], ?_, by rw [mw, mZ]⟩
  rw [rw', rZ]; unfold SP
  rw [show (0x28 : Val) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_add,
    show (48 : Val) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt (by omega)]; omega

end Setup

end Ssz.X86_64.ssz_child_level
