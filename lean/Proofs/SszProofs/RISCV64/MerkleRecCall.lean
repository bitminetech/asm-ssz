import SszProofs.RISCV64.LocalCallL
import SszProofs.RISCV64.Footprint
import SszProofs.RISCV64.ssz_value_level.Core

/-! A local call from one of the recursive Merkle helpers, in one lemma (`callStep`).

The caller runs under the general machine with stack bound `b`, readable bytes `R` and
writable bytes `W`, from the entry `e` with memory `m`. At a `jal ra` at image offset `N`
its `sp` is `F` bytes below the entry `sp` (its frame). The callee runs under the general
machine with stack bound `bc`, `bc + F ≤ b`, so its stack region lies in the caller's,
below the frame.

From the callee's `EqualAt` at the call memory `mc`, `callStep` gives the caller a segment
over the whole callee, every access of it allowed for the caller (`Footprint.Ok`), the
step count, the calls, and the state after the return (`Post`).

`Chg b e W m t`: every byte of `t` that differs from the entry memory `m` is a stack byte
or a writable byte. -/

namespace Ssz.RISCV64.MerkleRec

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Ssz.RISCV64 (Op Routine localAt routineBase Event runCall)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Machine (Env Final Bytes Address stack project accesses dataBytes calleeName calleeSaved)
open Ssz.RISCV64.MachineL (Admissible EqualAt)

local notation "ofN" => BitVec.ofNat 64

/-- A segment under the authority of a later memory is one under an earlier one. -/
theorem Seg.lift {base : Addr} {m0 m1 : Memory} {s t : CPU} {d d' n : Nat} {A : List Access}
    {cs : List String} (h : Auth m0 m1) (g : Seg base m1 s d t d' A n cs) : Seg base m0 s d t d' A n cs :=
  ⟨g.run, LocalCallL.Auth.trans h g.auth⟩

/-- The top `F` bytes of the caller's stack region: its frame. -/
def Frame (e : Env) (F : Nat) (p : Address) : Prop := 0 < (e.cpu.reg 2 - p).toNat ∧ (e.cpu.reg 2 - p).toNat ≤ F

/-- The callee's stack region: `bc` bytes below the caller's frame. -/
def CStack (e : Env) (F bc : Nat) (p : Address) : Prop :=
  F < (e.cpu.reg 2 - p).toNat ∧ (e.cpu.reg 2 - p).toNat ≤ F + bc

/-- Every changed byte is a stack byte or a writable byte. -/
def Chg (b : Nat) (e : Env) (W : Address → Prop) (m : Bytes) (t : Memory) : Prop :=
  ∀ p, t.read8 p ≠ m p → stack b e p ∨ W p

theorem Chg.entry {r : Routine} {args : List Nat} {b : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}
    (adm : Admissible r args b R W e m) : Chg b e W m e.cpu.mem := by
  intro p h; exact absurd (adm.memory p) h

theorem frame_stack {b F : Nat} {e : Env} {p : Address} (hF : F ≤ b) (h : Frame e F p) : stack b e p :=
  ⟨h.1, Nat.le_trans h.2 hF⟩

theorem cstack_stack {b F bc : Nat} {e : Env} {p : Address} (hF : bc + F ≤ b) (h : CStack e F bc p) :
    stack b e p := ⟨by have := h.1; omega, by have := h.2; omega⟩

/-- The state after a call returns. -/
structure Post {Args : Type} (spec : Ssz.Contract.Spec Args) (b : Nat) (e : Env) (W : Address → Prop) (m : Bytes)
    (F bc : Nat) (mc : Bytes) (ac : Args) (s out : CPU) : Prop where
  pc : out.pc = s.pc + 4#64
  sp : out.reg 2 = s.reg 2
  saved : ∀ x ∈ calleeSaved, out.reg x = s.reg x
  res : spec.result mc ac (out.reg 10).toNat (fun p => out.mem.read8 p)
  keep : ∀ p, ¬spec.writable mc ac p → ¬CStack e F bc p → out.mem.read8 p = mc p
  auth : Auth e.cpu.mem out.mem
  placed : Placed e.base out.mem
  chg : Chg b e W m out.mem
  fkeep : ∀ p, Frame e F p → out.mem.read8 p = mc p

/-- The state after a call that may write a buffer in the caller's frame returns. -/
structure PostW {Args : Type} (spec : Ssz.Contract.Spec Args) (b : Nat) (e : Env) (W : Address → Prop) (m : Bytes)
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

theorem jal_reg (rel : Addr) (s : CPU) (x : Reg) :
    ((Op.base (.jal 1 rel)).step s).reg x = if x = 0 then 0 else if x = 1 then s.pc + 4#64 else s.reg x := by
  show (s.put 1 (s.pc + 4#64)).reg x = _
  simp only [reg_put]

theorem jal_reg' (rel : Addr) (s : CPU) {x : Reg} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ((Op.base (.jal 1 rel)).step s).reg x = s.reg x := by
  rw [jal_reg, if_neg h0, if_neg h1]

theorem jal_mem (rel : Addr) (s : CPU) : ((Op.base (.jal 1 rel)).step s).mem = s.mem := rfl
theorem jal_pc (rel : Addr) (s : CPU) : ((Op.base (.jal 1 rel)).step s).pc = s.pc + rel := rfl

theorem sp_frame_toNat {sp : Addr} {F b : Nat} (hb : 0x80000000 + b ≤ sp.toNat) (hF : F ≤ b) :
    (sp - ofN F).toNat = sp.toNat - F := by
  have : F < 2 ^ 64 := by have := sp.isLt; omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; omega

theorem cstack_of {S p : Addr} {F bc : Nat} (hF : F ≤ S.toNat) (hb : bc + F < 2 ^ 64)
    (h1 : 0 < (S - ofN F - p).toNat) (h2 : (S - ofN F - p).toNat ≤ bc) :
    F < (S - p).toNat ∧ (S - p).toNat ≤ F + bc := by
  have e : S - p = (S - ofN F - p) + ofN F := by clear h1 h2 hF hb; bv_omega
  have hx := (S - ofN F - p).isLt
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show F < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem reg_ne {i j : Nat} (h : i < 32 ∧ j < 32 ∧ i ≠ j) : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 j := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- **The call step**, for a callee that may also write bytes of the caller's frame (a buffer on the
stack); `fkeep` then excludes the callee's writable bytes. -/
theorem callStepCore {spec : Ssz.Contract.Spec Args} {sb : Bytes → Args → Nat} {r : Routine}
    {argsOf : Args → List Nat} {bc : Nat} {mc : Bytes} {ac : Args}
    (eq : EqualAt spec .riscv64 sb (MachineL.machine r argsOf bc spec.readable spec.writable) mc ac)
    {extra : Env → Memory → Prop}
    (proveExtra : ∀ ec, Admissible r (argsOf ac) bc (spec.readable mc ac) (spec.writable mc ac) ec mc →
      ∀ f run, Machine.Exec bc ec f run → extra ec f.cpu.mem)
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
    ∃ out A n cs, Seg e.base e.cpu.mem s 0 out 0 A n cs ∧ (∀ x ∈ A, Footprint.Ok b e R W x) ∧
      n ≤ 1 + sb mc ac ∧ (∀ c ∈ cs, c = calleeName e.base (routineBase e.base r) ∨ c ∈ spec.callees) ∧
      PostW spec b e W m F bc mc ac s out ∧
      ∃ ec, ec.cpu = (Op.base (.jal 1 rel)).step s ∧ extra ec out.mem := by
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
      · rcases wr p h with h' | h'
        · exact i3 h'
        · unfold Frame at h'; unfold CStack at hc; omega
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
      obtain ⟨h1, h2⟩ : e.cpu.mem.canRead p 1 = true ∧ e.cpu.mem.canWrite p 1 = true := by
        rcases wr p hp with h | h
        · exact adm.writePerm p h
        · exact adm.stackPerm p (frame_stack (by omega) h)
      exact ⟨auth.read _ _ h1, (Ssz.RISCV64.Bytes.canWrite_of_auth auth _ _).trans h2⟩
  obtain ⟨e', out, trace, he'c, he'b, adm', hrun, seg, G, opc, osp, osaved, oplaced⟩ :=
    LocalCallL.call eq adm.view.ram 0 auth listed' perms rfl admF
  have cstE : ∀ p, stack bc e' p → CStack e F bc p := by
    exact cst e' he'c
  have imgE : ∀ p, Machine.image e' p ↔ Machine.image e p := by intro p; unfold Machine.image; rw [he'b]
  refine ⟨out, _, _, _, seg, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have ea : (Op.base (.jal 1 rel)).accesses s = [.fetch s.pc 4] := rfl
      rw [ea, List.mem_singleton] at hx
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
        · rcases wr p h with h' | h'
          · exact Or.inr h'
          · exact absurd (frame_stack (by omega) h') hs
  · have := G.steps
    show 1 + trace.length ≤ 1 + sb mc ac
    have : (project bc e' out trace).steps = trace.length := rfl
    omega
  · intro c hc
    rcases List.mem_cons.mp hc with h | h
    · left; rw [h, hpc]
    · right
      apply G.calls
      show c ∈ Machine.calls e'.base trace
      rw [he'b]; exact h
  · have kp : ∀ p, ¬spec.writable mc ac p → ¬CStack e F bc p → out.mem.read8 p = mc p := by
      intro p hw hc
      exact G.unchanged p hw (fun h => hc (cstE p h))
    refine ⟨?_, ?_, ?_, G.result, kp, seg.auth, oplaced, ?_, ?_⟩
    · rw [opc, jal_reg, if_neg (by decide), if_pos rfl]
    · rw [osp, jal_reg' rel s (by decide) (by decide)]
    · intro x hx
      rw [osaved x hx, jal_reg' rel s (by rintro rfl; revert hx; decide) (by rintro rfl; revert hx; decide)]
    · intro p hp
      by_cases hw : spec.writable mc ac p
      · rcases wr p hw with h' | h'
        · exact Or.inr h'
        · exact Or.inl (frame_stack (by omega) h')
      · by_cases hc : CStack e F bc p
        · exact Or.inl (cstack_stack hF hc)
        · rw [kp p hw hc, ← mem p] at hp
          exact chg p hp
    · intro p hp hw
      refine kp p hw ?_
      intro hc; unfold Frame at hp; unfold CStack at hc; omega
  · have hrun' : runCall e'.base e'.cpu 0 trace.length = some (out, trace) := by
      rw [he'b, he'c]
      exact hrun
    obtain ⟨f, ex, hfinal⟩ := MachineL.exec_of_runCall adm' hrun'
    have hx := proveExtra e' adm' f _ ex
    rw [hfinal] at hx
    exact ⟨e', he'c, hx⟩


/-- **The call step.** -/
theorem callStepWith {spec : Ssz.Contract.Spec Args} {sb : Bytes → Args → Nat} {r : Routine}
    {argsOf : Args → List Nat} {bc : Nat} {mc : Bytes} {ac : Args}
    (eq : EqualAt spec .riscv64 sb (MachineL.machine r argsOf bc spec.readable spec.writable) mc ac)
    {extra : Env → Memory → Prop}
    (proveExtra : ∀ ec, Admissible r (argsOf ac) bc (spec.readable mc ac) (spec.writable mc ac) ec mc →
      ∀ f run, Machine.Exec bc ec f run → extra ec f.cpu.mem)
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
    (wr : ∀ p, spec.writable mc ac p → W p) :
    ∃ out A n cs, Seg e.base e.cpu.mem s 0 out 0 A n cs ∧ (∀ x ∈ A, Footprint.Ok b e R W x) ∧
      n ≤ 1 + sb mc ac ∧ (∀ c ∈ cs, c = calleeName e.base (routineBase e.base r) ∨ c ∈ spec.callees) ∧
      Post spec b e W m F bc mc ac s out ∧
      ∃ ec, ec.cpu = (Op.base (.jal 1 rel)).step s ∧ extra ec out.mem := by
  obtain ⟨out, A, n, cs, seg, hq, hn, hcs, P, ex⟩ :=
    callStepCore eq proveExtra adm auth pc listed hN even target mem chg sp hF hF16 args fit hlen rd
      (fun p h => Or.inl (wr p h))
  exact ⟨out, A, n, cs, seg, hq, hn, hcs, ⟨P.pc, P.sp, P.saved, P.res, P.keep, P.auth, P.placed, P.chg,
    fun p hp => P.fkeep p hp (fun hw => (adm.stackApart p (frame_stack (by omega) hp)).2.2 (wr p hw))⟩, ex⟩

/-- Compose a call with its ordinary contract postcondition. -/
theorem callStep {spec : Ssz.Contract.Spec Args} {sb : Bytes → Args → Nat} {r : Routine}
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
    (wr : ∀ p, spec.writable mc ac p → W p) :
    ∃ out A n cs, Seg e.base e.cpu.mem s 0 out 0 A n cs ∧ (∀ x ∈ A, Footprint.Ok b e R W x) ∧
      n ≤ 1 + sb mc ac ∧ (∀ c ∈ cs, c = calleeName e.base (routineBase e.base r) ∨ c ∈ spec.callees) ∧
      Post spec b e W m F bc mc ac s out := by
  obtain ⟨out, A, n, cs, seg, hq, hn, hcs, post, _⟩ :=
    callStepWith (extra := fun _ _ => True) eq (fun _ _ _ _ _ => trivial)
      adm auth pc listed hN even target mem chg sp hF hF16 args fit hlen rd wr
  exact ⟨out, A, n, cs, seg, hq, hn, hcs, post⟩

/-- Compose a call with its contract postcondition, for a callee that writes a buffer in the
caller's frame. -/
theorem callStepW {spec : Ssz.Contract.Spec Args} {sb : Bytes → Args → Nat} {r : Routine}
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
    ∃ out A n cs, Seg e.base e.cpu.mem s 0 out 0 A n cs ∧ (∀ x ∈ A, Footprint.Ok b e R W x) ∧
      n ≤ 1 + sb mc ac ∧ (∀ c ∈ cs, c = calleeName e.base (routineBase e.base r) ∨ c ∈ spec.callees) ∧
      PostW spec b e W m F bc mc ac s out := by
  obtain ⟨out, A, n, cs, seg, hq, hn, hcs, post, _⟩ :=
    callStepCore (extra := fun _ _ => True) eq (fun _ _ _ _ _ => trivial)
      adm auth pc listed hN even target mem chg sp hF hF16 args fit hlen rd wr
  exact ⟨out, A, n, cs, seg, hq, hn, hcs, post⟩

end

section
variable {Args : Type}

/-- **One entry's `EqualAt` from its whole run.** -/
theorem equalAt_of_done {spec : Ssz.Contract.Spec Args} {sb : Bytes → Args → Nat} {r : Routine}
    {argsOf : Args → List Nat} {b : Nat} {m : Bytes} {a : Args} {e : Env}
    (adm : Admissible r (argsOf a) b (spec.readable m a) (spec.writable m a) e m)
    {t : CPU} {A : List Access} {n : Nat} {cs : List String} (d : Done e.base e.cpu t A n cs)
    (q : ∀ x ∈ A, Footprint.Ok b e (spec.readable m a) (spec.writable m a) x) (hn : n ≤ sb m a)
    (hc : ∀ c ∈ cs, c ∈ spec.callees) (hres : spec.result m a (t.reg 10).toNat (fun p => t.mem.read8 p))
    (h0 : (t.reg 10).toNat = 0) (chg : Chg b e (spec.writable m a) m t.mem)
    (hst : b ≤ spec.stackBound .riscv64 m a)
    (ret : t.pc = e.cpu.reg 1 ∧ t.reg 2 = e.cpu.reg 2 ∧ ∀ x ∈ calleeSaved, t.reg x = e.cpu.reg x) :
    (∃ f run, (MachineL.machine r argsOf b spec.readable spec.writable).exec e f run) ∧
      ∀ f run, (MachineL.machine r argsOf b spec.readable spec.writable).exec e f run →
        spec.Guarantees .riscv64 sb ((MachineL.machine r argsOf b spec.readable spec.writable).stack e) m a run ∧
          (MachineL.machine r argsOf b spec.readable spec.writable).returned e f := by
  obtain ⟨evs, hrun, hacc, hlen, hcalls⟩ := d
  refine ⟨?_, ?_⟩
  · obtain ⟨fn, ex, -⟩ := MachineL.exec_of_runCall adm hrun
    exact ⟨fn, _, ex⟩
  · intro fn run ex
    obtain ⟨hf, hr⟩ := Machine.exec_unique ex hrun
    subst hr
    have fp : ∀ x ∈ Machine.accesses evs, Footprint.Ok b e (spec.readable m a) (spec.writable m a) x := by
      intro x hx; exact q x (by rw [← hacc]; exact hx)
    refine ⟨⟨hres, Footprint.writes_of fp, Footprint.reads_of fp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p hw hs
      show t.mem.read8 p = m p
      by_contra hne
      rcases chg p hne with h | h
      · exact hs h
      · exact hw h
    · intro h; exact absurd h0 h
    · intro c hc'
      have hc'' : c ∈ Machine.calls e.base evs := hc'
      rw [hcalls] at hc''
      exact hc c hc''
    · exact Nat.le_trans (Machine.stackUse_le _ _ _) hst
    · show evs.length ≤ sb m a
      rw [hlen]; exact hn
    · show fn.cpu.pc = _ ∧ _
      rw [hf]; exact ret

end

end Ssz.RISCV64.MerkleRec
