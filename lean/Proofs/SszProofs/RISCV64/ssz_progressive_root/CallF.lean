import SszProofs.RISCV64.ssz_progressive_root.Keep

/-! A local call whose callee may also write bytes of the caller's frame (a buffer on the stack):
`callStepF` is `MerkleRec.callStepWith` with `wr : callee writable → W ∨ Frame`, and its exact trace
(the access list and step count of the call, as `MerkleRecPub.callTrace` states them). Only the
frame bytes the callee may write change: `PostF.fkeep` keeps every other frame byte. -/

namespace Ssz.RISCV64.MerkleRec

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Ssz.RISCV64 (Op Routine localAt routineBase Event runCall)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Machine (Env Final Bytes Address stack project accesses dataBytes calleeName calleeSaved)
open Ssz.RISCV64.MachineL (Admissible EqualAt)

local notation "ofN" => BitVec.ofNat 64

/-- The state after a call returns, for a callee that may write frame bytes. -/
structure PostF {Args : Type} (spec : Ssz.Contract.Spec Args) (b : Nat) (e : Env) (W : Address → Prop) (m : Bytes)
    (F bc : Nat) (mc : Bytes) (ac : Args) (s out : CPU) : Prop where
  pc : out.pc = s.pc + 4#64
  sp : out.reg 2 = s.reg 2
  saved : ∀ x ∈ calleeSaved, out.reg x = s.reg x
  res : spec.result mc ac (out.reg 10).toNat (fun p => out.mem.read8 p)
  keep : ∀ p, ¬spec.writable mc ac p → ¬CStack e F bc p → out.mem.read8 p = mc p
  auth : Auth e.cpu.mem out.mem
  placed : Placed e.base out.mem
  chg : Chg b e W m out.mem
  fkeep : ∀ p, Frame e F p → ¬spec.writable mc ac p → out.mem.read8 p = mc p

section
variable {Args : Type}

theorem callStepF {spec : Ssz.Contract.Spec Args} {sb : Bytes → Args → Nat} {r : Routine}
    {argsOf : Args → List Nat} {bc : Nat} {mc : Bytes} {ac : Args}
    (eq : EqualAt spec .riscv64 sb (MachineL.machine r argsOf bc spec.readable spec.writable) mc ac)
    {rC : Routine} {argsC : List Nat} {b : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}
    (adm : Admissible rC argsC b R W e m)
    {s : CPU} {N : Nat} {rel : Addr}
    (auth : Auth e.cpu.mem s.mem) (pc : s.pc = e.base + ofN N)
    (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan) (even : N % 2 = 0)
    (target : ofN N + rel = ofN r.offset)
    (mem : ∀ p, s.mem.read8 p = mc p) (chg : Chg b e W m s.mem)
    {F : Nat} (sp : s.reg 2 = e.cpu.reg 2 - ofN F) (hF : bc + F ≤ b) (hF16 : F % 16 = 0)
    (args : ∀ i (h : i < (argsOf ac).length), s.reg (BitVec.ofNat 5 (10 + i)) = ofN (argsOf ac)[i])
    (fit : ∀ x ∈ argsOf ac, x < 2 ^ 64) (hlen : (argsOf ac).length ≤ 8)
    (rd : ∀ p, spec.readable mc ac p → R p ∨ W p ∨ Frame e F p)
    (wr : ∀ p, spec.writable mc ac p → W p ∨ Frame e F p) :
    ∃ (out : CPU) (ec : Env) (trace : List Event), ec.cpu = (Op.base (.jal 1 rel)).step s ∧ ec.base = e.base ∧
      Admissible r (argsOf ac) bc (spec.readable mc ac) (spec.writable mc ac) ec mc ∧
      runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧
      Seg e.base e.cpu.mem s 0 out 0 ([.fetch s.pc 4] ++ accesses trace) (1 + trace.length)
        (calleeName e.base (routineBase e.base r) :: Machine.calls e.base trace) ∧
      (∀ x ∈ [Access.fetch s.pc 4] ++ accesses trace, Footprint.Ok b e R W x) ∧
      trace.length ≤ sb mc ac ∧ (∀ c ∈ Machine.calls e.base trace, c ∈ spec.callees) ∧
      PostF spec b e W m F bc mc ac s out := by
  have placed : Placed e.base e.cpu.mem := adm.placed
  have spR := adm.stackRAM
  have spA := adm.spAligned
  have sp0 : (s.reg 2).toNat = (e.cpu.reg 2).toNat - F := by
    rw [sp]; exact sp_frame_toNat spR.1 (by omega)
  -- Bytes of the callee's stack are bytes of the caller's, below the frame.
  have cst : ∀ (e2 : Env), e2.cpu = (Op.base (.jal 1 rel)).step s → ∀ p, stack bc e2 p → CStack e F bc p := by
    intro e2 he2 p hp
    unfold stack at hp
    rw [he2] at hp
    unfold CStack
    rw [jal_reg' rel s (by decide) (by decide), sp] at hp
    exact cstack_of (by have := spR.1; omega) (by have := (e.cpu.reg 2).isLt; omega) hp.1 hp.2
  have notImg : ∀ p, stack b e p ∨ W p → ¬Machine.image e p := by
    intro p h
    rcases h with h | h
    · exact (adm.stackApart p h).1
    · exact adm.dataApart p h
  have listed' : localAt (s.pc - e.base).toNat = some (.base (.jal 1 rel)) := by
    rw [pc, Ssz.RISCV64.Ops.off_toNat _ (by have := Ssz.RISCV64.Ops.span_small placed; omega)]; exact listed
  have perms : ((Op.base (.jal 1 rel)).accesses s).all (Access.permitted e.cpu.mem) = true := by
    show [Access.fetch s.pc 4].all _ = true
    rw [pc]
    simp [Ssz.RISCV64.Ops.fetch_ok placed (N := N) (w := 4) hN even]
  have hpc : ((Op.base (.jal 1 rel)).step s).pc = routineBase e.base r := by
    rw [jal_pc, pc, BitVec.add_assoc, target]; rfl
  have admF : ∀ sail : Crypto.RISCV64.SailPort.Machine, ScalarBoard sail → StateAgrees sail ((Op.base (.jal 1 rel)).step s) →
      Admissible r (argsOf ac) bc (spec.readable mc ac) (spec.writable mc ac)
        ⟨sail, (Op.base (.jal 1 rel)).step s, e.base⟩ mc := by
    intro sail board view
    have cst' : ∀ p, stack bc ⟨sail, (Op.base (.jal 1 rel)).step s, e.base⟩ p → CStack e F bc p := cst _ rfl
    refine ⟨board, view, ?_, ?_, ?_, hpc, ?_, fit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Placed e.base s.mem
      refine LocalCallL.placed_of placed auth fun k hk => ?_
      by_contra hne
      rw [adm.memory] at hne
      have := notImg _ (chg _ hne)
      apply this
      unfold Machine.image
      rw [Ssz.RISCV64.Bytes.offset_toNat _ (by have := placed.window.2; omega)]
      exact hk
    · show s.mem.canRead e.base imageSpan = true
      exact auth.read _ _ adm.imageRead
    · exact mem
    · intro i hi
      rw [jal_reg' rel s (reg_ne (i := 10 + i) (j := 0) (by omega)) (reg_ne (i := 10 + i) (j := 1) (by omega))]
      exact args i hi
    · show (((Op.base (.jal 1 rel)).step s).reg 2).toNat % 16 = 0
      rw [jal_reg' rel s (by decide) (by decide), sp0]
      have := spR.1
      omega
    · show 0x80000000 + bc ≤ (((Op.base (.jal 1 rel)).step s).reg 2).toNat ∧
        (((Op.base (.jal 1 rel)).step s).reg 2).toNat ≤ 0x100000000
      rw [jal_reg' rel s (by decide) (by decide), sp0]
      omega
    · show (((Op.base (.jal 1 rel)).step s).reg 1).toNat % 2 = 0
      rw [jal_reg, if_neg (by decide), if_pos rfl, pc, show (4#64 : Addr) = ofN 4 from rfl,
        Ssz.RISCV64.Ops.pc_add, Ssz.RISCV64.Ops.addr_toNat placed (N := N + 4) hN]
      have := placed.aligned; omega
    · intro p hp
      have hc := cst' p hp
      have hs := cstack_stack hF hc
      obtain ⟨i1, i2, i3⟩ := adm.stackApart p hs
      refine ⟨by unfold Machine.image at i1 ⊢; exact i1, fun h => ?_, fun h => ?_⟩
      swap
      · rcases wr p h with h | h
        · exact i3 h
        · unfold Frame at h; unfold CStack at hc; omega
      rcases rd p h with h | h | h
      · exact i2 h
      · exact i3 h
      · unfold Frame at h; unfold CStack at hc; omega
    · intro p hp
      have : ¬Machine.image e p := by
        rcases wr p hp with h | h
        · exact adm.dataApart p h
        · exact (adm.stackApart p (frame_stack (by omega) h)).1
      unfold Machine.image at this ⊢; exact this
    · intro p hp
      obtain ⟨h1, h2⟩ := adm.stackPerm p (cstack_stack hF (cst' p hp))
      exact ⟨auth.read _ _ h1, (Ssz.RISCV64.Bytes.canWrite_of_auth auth _ _).trans h2⟩
    · intro p hp
      apply auth.read
      rcases rd p hp with h | h | h
      · exact adm.readPerm p h
      · exact (adm.writePerm p h).1
      · exact (adm.stackPerm p (frame_stack (by omega) h)).1
    · intro p hp
      have hp2 : e.cpu.mem.canRead p 1 = true ∧ e.cpu.mem.canWrite p 1 = true := by
        rcases wr p hp with h | h
        · exact adm.writePerm p h
        · exact adm.stackPerm p (frame_stack (by omega) h)
      exact ⟨auth.read _ _ hp2.1, (Ssz.RISCV64.Bytes.canWrite_of_auth auth _ _).trans hp2.2⟩
  obtain ⟨e', out, trace, he'c, he'b, adm', hrun, seg, G, opc, osp, osaved, oplaced⟩ :=
    LocalCallL.call eq adm.view.ram 0 auth listed' perms rfl admF
  have cstE : ∀ p, stack bc e' p → CStack e F bc p := by
    exact cst e' he'c
  have imgE : ∀ p, Machine.image e' p ↔ Machine.image e p := by intro p; unfold Machine.image; rw [he'b]
  have kp : ∀ p, ¬spec.writable mc ac p → ¬CStack e F bc p → out.mem.read8 p = mc p := by
    intro p hw hc
    exact G.unchanged p hw (fun h => hc (cstE p h))
  have ea : (Op.base (.jal 1 rel)).accesses s = [.fetch s.pc 4] := rfl
  rw [ea, hpc] at seg
  refine ⟨out, e', trace, he'c, he'b, adm', by rw [he'c]; exact hrun, seg, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.mem_singleton] at hx
      subst hx; exact Footprint.ok_fetch _ _
    · intro p hp hs hi
      have hs' : ¬stack bc e' p := fun h => hs (cstack_stack hF (cstE p h))
      have hi' : ¬Machine.image e' p := fun h => hi ((imgE p).mp h)
      refine ⟨fun hw => ?_, fun hr => ?_⟩
      · have hd : p ∈ dataBytes bc e' Machine.Access.isWrite trace := by
          unfold dataBytes
          simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨x, ⟨hx, hw⟩, hp⟩, hs', hi'⟩
        rcases wr p (G.writes p hd) with h | h
        · exact h
        · exact absurd (frame_stack (by omega) h) hs
      · have hd : p ∈ dataBytes bc e' Machine.Access.isRead trace := by
          unfold dataBytes
          simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨x, ⟨hx, hr⟩, hp⟩, hs', hi'⟩
        rcases G.reads p hd with h | h
        · rcases rd p h with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (frame_stack (by omega) h) hs
        · rcases wr p h with h | h
          · exact Or.inr h
          · exact absurd (frame_stack (by omega) h) hs
  · have := G.steps
    have : (project bc e' out trace).steps = trace.length := rfl
    omega
  · intro c hc
    apply G.calls
    show c ∈ Machine.calls e'.base trace
    rw [he'b]; exact hc
  · refine ⟨?_, ?_, ?_, G.result, kp, seg.auth, oplaced, ?_, ?_⟩
    · rw [opc, jal_reg, if_neg (by decide), if_pos rfl]
    · rw [osp, jal_reg' rel s (by decide) (by decide)]
    · intro x hx
      rw [osaved x hx, jal_reg' rel s (by rintro rfl; revert hx; decide) (by rintro rfl; revert hx; decide)]
    · intro p hp
      by_cases hw : spec.writable mc ac p
      · rcases wr p hw with h | h
        · exact Or.inr h
        · exact Or.inl (frame_stack (by omega) h)
      · by_cases hc : CStack e F bc p
        · exact Or.inl (cstack_stack hF hc)
        · rw [kp p hw hc, ← mem p] at hp
          exact chg p hp
    · intro p hp hw
      refine kp p hw ?_
      intro hc; unfold Frame at hp; unfold CStack at hc; omega

end

end Ssz.RISCV64.MerkleRec
