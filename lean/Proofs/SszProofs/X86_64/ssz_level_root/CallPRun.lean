import SszProofs.X86_64.ssz_level_root.CallPAdm
import SszProofs.X86_64.ssz_child_level.CallRun

/-! The `call` of `ssz_progressive_root` at offset 0x53 through `LocalCall.call`, with the
callee's `EqualAt` (contract `withBC`, bound `bS`) and `DfClear` as hypotheses: a piece from
the `call` to the instruction after it, and the state there (`AfterP`). -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LevelRootCall Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The state after `ssz_progressive_root` returns. -/
structure AfterP (e : Env) (m : Bytes) (a : Args) (f : Cpu) : Prop where
  live : f.ms = none
  text : TextLoaded e.link f.mem
  df : f.flags.df = false
  rip : f.rip = pcAt e.link 0x58
  rsp : f.regs.get .rsp = SP e
  rbx : f.regs.get .rbx = nv a.ctx
  r12 : f.regs.get .r12 = nv a.level
  r13 : f.regs.get .r13 = nv a.work
  r14 : f.regs.get .r14 = nv a.out
  saved : Saved e f.mem
  keep : ∀ p, ¬stack e p → ¬writable m a p → f.mem.read p = m p
  out : rootAt f.mem.read a.out = dataRoot (D m a) m (valueFuel (D m a)) (L m a)
  work : workSize f.mem.read a.work = workSize m a.work
  walk : WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt f.mem.read a.level)
  noMix : (L m a).mixin = 0 → result m a Status.OK f.mem.read

theorem calleeName_pr (link : Link) (valid : link.Valid) :
    calleeName link (link.base + BitVec.ofNat 64 progressive_root.offset) = "ssz_progressive_root" := by
  unfold calleeName
  have ne : link.base + BitVec.ofNat 64 progressive_root.offset ≠ link.sha := by
    intro c
    have t := valid.text
    have ap := valid.apart
    have := congrArg BitVec.toNat c
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 progressive_root.offset).toNat = 0x790 from rfl] at this
    have ts : textSize = 0x2e40 := rfl
    have is : Crypto.X86_64.image.size = 1200 := ssz_hash_pair.Witness.image_size
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [if_neg ne]
  have hf : (fun r : Routine => link.base + BitVec.ofNat 64 r.offset == link.base + BitVec.ofNat 64 progressive_root.offset) =
      (fun r : Routine => BitVec.ofNat 64 r.offset == BitVec.ofNat 64 progressive_root.offset) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => by have := congrArg (· - link.base) h; simpa using this, fun h => by rw [h]⟩
  rw [hf]
  decide +kernel

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem callP_run (u : Cpu) (c : AtS e m a u 0x53 0) (hsp : (L m a).depth = depthSpine) (bS : Bytes → Ssz.Contract.ProgressiveRoot.Args → Nat)
    (sbS : Bytes → Ssz.Contract.ProgressiveRoot.Args → Nat) (T : Nat)
    (hS : LocalCall.EqualAt (withBC Ssz.Contract.ProgressiveRoot.spec bS) .x86_64 sbS (Prog.machineAt bS) (mcP u)
      (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e)))
    (hb : bS (mcP u) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e)) + 112 ≤ N) (hT : sbS (mcP u) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e)) ≤ T) :
    ∃ tr f k, k ≤ T ∧ RPiece e m a N u f tr (1 + k) ∧ AfterP e m a f := by
  have r := h.room
  have := h.big
  have lf := h.levelFits
  have st := h.callP_step_eq u c
  obtain ⟨ent, res, incl, inclW⟩ := progressiveRoot_call h.entry (h.prog_setup u c) hsp
  set b := bS (mcP u) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e)) with hbdef
  have adm := h.callP_admissible u c b hb incl inclW
  have text0 : TextLoaded e.link u.mem := h.keep0_text c.keep
  have fetched := fetch_listed lr member e.link 0x53 callP l_callP u c.rip c.live text0
  have ra : (cenvP e u b).cpu.mem.readSize .q ((cenvP e u b).cpu.regs.get .rsp) = pcAt e.link 0x58 := by
    show (X86.step callP u).mem.readSize .q ((X86.step callP u).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvP e u b).cpu.mem.readSize .q ((cenvP e u b).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ j, fetchLinked e.link t = some j → Crypto.X86_64.isReturn j = false := by
    intro t tr tt j fj
    have f2 := fetch_listed lr member e.link 0x58 (ld .rax .r12 0x30 5) l_mixld1 {t with ms := none}
      (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; rfl
  obtain ⟨trace, f, run, full, bal, rn, hcl, hr, ex, G, R, fl, ft⟩ :=
    LocalCall.call (spec := withBC Ssz.Contract.ProgressiveRoot.spec bS) hS c.live fetched rfl (cenvP e u b) rfl rfl
      ⟨adm, rfl⟩ notRet
  have dff : f.flags.df = false := R.2.2.2
  have stepsle : trace.length ≤ T := by
    have := G.steps; rw [hr] at this; exact Nat.le_trans this hT
  have after_eq : ∀ p, ¬Ssz.Contract.ProgressiveRoot.writable (mcP u) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e)) p → ¬stack (cenvP e u b) p →
      f.mem.read p = mcP u p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hr] at this; exact this
  have cs_ns : ∀ p, ¬stack e p → ¬stack (cenvP e u b) p := fun p n c' => n (h.cstackP_sub u c b hb p c')
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; omega
  have rsp104 : e.cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 112) + 112 := by
    rw [← h.rsp_sub 112 (by omega)]; bv_omega
  refine ⟨(u.rip, callP) :: trace, f, trace.length, stepsle, ⟨full, by simp [Nat.add_comm], bal, ?dep, ?safe, ?calls⟩,
    ?after⟩
  case dep =>
    intro x hx
    simp only [List.map_cons, observe, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [c.rsp]; exact dsp
    · have l := LocalCall.le_stackUse (cenvP e u b) (observe (cenvP e u b).cpu (trace.map Prod.snd)) x hx
      have gs := G.stack; rw [hr] at gs
      have z : ((cenvP e u b).cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ b := Nat.le_trans l gs
      rw [h.cenvP_rsp u c b] at z
      rw [rsp104, show nv ((e.cpu.regs.get .rsp).toNat - 112) + 112 + 8 - x.1.regs.get .rsp =
        (nv ((e.cpu.regs.get .rsp).toNat - 112) + 8 - x.1.regs.get .rsp) + 112 by bv_omega, BitVec.toNat_add]
      rw [show (112 : Val).toNat = 112 from rfl]; exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  case safe =>
    intro w p hp
    have obs : observe u (((u.rip, callP) :: trace).map Prod.snd) =
        [(u, callP)] ++ observe (X86.step callP u) (trace.map Prod.snd) := rfl
    rw [obs, dataBytes_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨⟨acc, ha, _, j, hj, rfl⟩, ns, _⟩ := mem_dataBytes hp
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, callP, accessOf_call,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      simp only at ns hj
      have hs : stack e (u.regs.get .rsp - 8 + BitVec.ofNat 64 j) := by
        rw [c.rsp, show SP e - 8 = e.cpu.regs.get .rsp - 112 by unfold SP; rw [← h.rsp_sub 104 (by omega)]; bv_omega]
        exact h.stack_sub 112 (by decide) j hj
      exact absurd hs ns
    · obtain ⟨⟨acc, ha, hw, j, hj, rfl⟩, ns, nc⟩ := mem_dataBytes hp
      rcases LocalCall.byte_cases (cenvP e u b) w _ acc ha hw j hj with s1 | s1 | s1
      · exact absurd (h.cstackP_sub u c b hb _ s1) ns
      · exact absurd s1 nc
      · cases w <;> simp only [Allowed, if_true, Bool.false_eq_true, if_false]
        · have gr := G.reads _ (by rw [hr]; exact s1)
          rcases gr with rd | wr
          · rcases incl _ rd with r1 | r2
            · exact Or.inl r1
            · exact absurd (by unfold Within rP at r2; exact h.stack_frame _ (by omega) (by omega)) ns
          · exact Or.inr (inclW _ wr)
        · exact inclW _ (G.writes _ (by rw [hr]; exact s1))
  case calls =>
    intro nm hn
    have obs : observe u (((u.rip, callP) :: trace).map Prod.snd) =
        (u, callP) :: observe (X86.step callP u) (trace.map Prod.snd) := rfl
    rw [obs] at hn
    simp only [Machine.calls, List.filterMap_cons] at hn
    have cn : callName e.link u callP = some "ssz_progressive_root" := by
      simp only [callName, callP]
      rw [c.rip, callP_target, calleeName_pr e.link h.adm.valid]
    rw [cn] at hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl | hn
    · show _ ∈ closure; simp [closure]
    · have gc := G.calls nm (by rw [hr]; exact hn)
      exact gc
  case after =>
    have gr := G.result
    rw [hr] at gr
    obtain ⟨s0, hout, hwalk, hws, hnm⟩ := res _ _ gr
    have g (q : GPR) (hq : q ∈ calleeSaved) (v : Val) (hv : u.regs.get q = v) : f.regs.get q = v := by
      rw [R.2.2.1 q hq]
      show (X86.step callP u).regs.get q = v
      have : q ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
      rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm this), hv]
    refine ⟨fl, ft, dff, by rw [R.1, ra], ?_, g .rbx (by simp [calleeSaved]) _ c.rbx,
      g .r12 (by simp [calleeSaved]) _ c.r12, g .r13 (by simp [calleeSaved]) _ c.r13,
      g .r14 (by simp [calleeSaved]) _ c.r14, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [R.2.1, h.cenvP_rsp u c b]; unfold SP; rw [nv_add]
      exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 112 + 8 = _; omega)
    · intro p lo hi
      have ns' : ¬stack (cenvP e u b) p := fun cs' => by rw [h.cstackP_iff u c b hb] at cs'; omega
      have nw : ¬Ssz.Contract.ProgressiveRoot.writable (mcP u) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (rP e)) p := fun w =>
        h.writable_not_stack (inclW p w) (h.stack_frame p (by omega) hi)
      rw [after_eq p nw ns', h.mcP_eq u c p (by omega)]; exact c.saved p lo hi
    · intro p ns nw
      rw [after_eq p (fun w => nw (inclW p w)) (cs_ns p ns)]
      exact h.mcP_off u c p ns
    · exact hout
    · exact hws
    · exact hwalk
    · exact hnm

end Setup

end Ssz.X86_64.ssz_level_root
