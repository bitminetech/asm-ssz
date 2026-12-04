import SszProofs.RISCV64.MachineL
import SszProofs.RISCV64.ssz_child_level.LocalCall

/-! A local call of an asm-ssz function, against the general machine (`MachineL`).

A caller at call depth `d` executes `jal ra, f`. `call` gives the caller a segment from the
`jal` to the instruction after it (depth `d` back to `d`), with the callee's `Guarantees`
and the ABI at its return, from the callee's `EqualAt` at the callee's contract memory and
arguments. `EqualAt` is `Spec.Equal` at one entry, so a recursive function proves its own
`EqualAt` by strong induction on a measure (`MachineL.equal_of_induction`) and passes the
induction hypothesis here for the inner call.

The two open problems of a local call:

1. The callee's admissible entry needs a Sail state that agrees with the CPU at the call.
   `sailAt` builds one from any Sail machine whose RAM agrees with the caller's entry
   memory (the caller's own admissible entry gives it): the scalar board registers with
   the PC and the integer registers of the CPU, and the caller's Sail RAM map with each
   byte replaced by the CPU's byte. Every mapped byte of the CPU memory is mapped at the
   caller's entry (`Auth`), so the RAM agrees. The caller's own Sail run still comes from
   `sail_of_runCall` on the caller's whole symbolic run; the callee's `Exec` is used only
   through `exec_unique`, for its symbolic run.
2. Memory authority for the callee's final memory: every permitted step changes memory
   only by a permitted store, so `Auth` and `Placed` hold along every symbolic run
   (`runCall_mem`). -/

namespace Ssz.RISCV64.LocalCallL

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open Ssz.RISCV64 (Op Routine localAt routineBase shaBase Kind nextDepth Event runCall runWith)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Machine (Env Final Bytes Address image stack project accesses dataBytes calleeName calleeSaved)
open Ssz.RISCV64.MachineL (Admissible EqualAt)

/-! ## Authority and placement along a run -/

theorem Auth.trans {m0 m1 m2 : Memory} (h1 : Auth m0 m1) (h2 : Auth m1 m2) : Auth m0 m2 :=
  ⟨fun p => (h2.perm p).trans (h1.perm p), fun p n r => h2.read p n (h1.read p n r)⟩

/-- One step changes memory only by a permitted store. -/
theorem step_mem {base : Addr} {s after : CPU} {tr : List Access} {kind : Kind}
    (stepped : Ssz.RISCV64.step base s = some (after, tr, kind)) :
    after.mem = s.mem ∨ ∃ (w : Width) (a v : Addr), s.mem.canWrite a w.bytes = true ∧
      after.mem = w.store s.mem a v := by
  unfold Ssz.RISCV64.step at stepped
  cases listed : localAt (s.pc - base).toNat with
  | some op =>
    rw [listed] at stepped
    by_cases allowed : (op.accesses s).all (Access.permitted s.mem) = true
    · simp only [allowed, if_true, Option.some.injEq, Prod.mk.injEq] at stepped
      obtain ⟨rfl, -, -⟩ := stepped
      exact Ssz.RISCV64.SailRun.op_mem op s allowed
    · simp [allowed] at stepped
  | none =>
    rw [listed] at stepped
    simp only at stepped
    split at stepped
    · cases checked : checkedStep (shaBase base) s with
      | none => simp [checked] at stepped
      | some v =>
        obtain ⟨next, tr', returned⟩ := v
        simp only [checked, Option.some.injEq, Prod.mk.injEq] at stepped
        obtain ⟨rfl, -, -⟩ := stepped
        cases fetchedI : fetched (shaBase base) s with
        | none => simp [checkedStep, fetchedI] at checked
        | some i =>
          by_cases grants : (i.observations s).all (Access.permitted s.mem) = true
          · simp only [checkedStep, fetchedI, grants, if_true, Option.some.injEq, Prod.mk.injEq] at checked
            obtain ⟨rfl, -, -⟩ := checked
            exact Ssz.RISCV64.SailRun.instruction_mem i s (List.all_eq_true.mpr fun a ha =>
              List.all_eq_true.mp grants a (List.mem_cons_of_mem _ ha))
          · simp [checkedStep, fetchedI, grants] at checked
    · cases stepped

/-- A memory property that every permitted store keeps holds at the end of every run. -/
theorem runCall_mem {base : Addr} (P : Memory → Prop)
    (keep : ∀ (m : Memory) (w : Width) (a v : Addr), P m → m.canWrite a w.bytes = true → P (w.store m a v))
    (fuel : Nat) : ∀ (s : CPU) (d : Nat) (r : CPU × List Event),
      runCall base s d fuel = some r → P s.mem → P r.1.mem := by
  induction fuel with
  | zero => intro s d r h; simp [runCall, runWith] at h
  | succ fuel ih =>
    intro s d r h hp
    unfold runCall runWith at h
    cases hs : Ssz.RISCV64.step base s with
    | none => rw [hs] at h; cases h
    | some v =>
      obtain ⟨after, tr, kind⟩ := v
      rw [hs] at h
      have pa : P after.mem := by
        rcases step_mem hs with e | ⟨w, a, x, wr, e⟩
        · rw [e]; exact hp
        · rw [e]; exact keep _ w a x hp wr
      simp only at h
      cases hd : nextDepth d kind with
      | none =>
        rw [hd] at h
        simp only [Option.some.injEq] at h
        subst h; exact pa
      | some d' =>
        rw [hd] at h
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ih after d' v hv pa

theorem runCall_auth {base : Addr} {m0 : Memory} {s : CPU} {d fuel : Nat} {r : CPU × List Event}
    (h : runCall base s d fuel = some r) (auth : Auth m0 s.mem) : Auth m0 r.1.mem :=
  runCall_mem (Auth m0) (fun _ w a v h _ => h.store w a v) fuel s d r h auth

theorem runCall_placed {base : Addr} {s : CPU} {d fuel : Nat} {r : CPU × List Event}
    (h : runCall base s d fuel = some r) (placed : Placed base s.mem) : Placed base r.1.mem :=
  runCall_mem (Placed base) (fun _ w a v h wr => h.store w a v wr) fuel s d r h placed

/-- A finished run also finishes with exactly as much fuel as it has steps. -/
theorem runWith_exact {next : CPU → Option (CPU × List Access × Kind)} :
    ∀ (fuel : Nat) (s : CPU) (d : Nat) (r : CPU × List Event),
      runWith next s d fuel = some r → runWith next s d r.2.length = some r
  | 0, _, _, _, h => by simp [runWith] at h
  | fuel + 1, s, d, r, h => by
    unfold runWith at h
    cases hs : next s with
    | none => rw [hs] at h; cases h
    | some v =>
      obtain ⟨after, tr, kind⟩ := v
      rw [hs] at h
      simp only at h
      cases hd : nextDepth d kind with
      | none =>
        rw [hd] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [List.length_cons, List.length_nil]
        unfold runWith
        rw [hs]; simp [hd]
      | some d' =>
        rw [hd] at h
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        have ih := runWith_exact fuel after d' v hv
        simp only [List.length_cons]
        unfold runWith
        rw [hs]; simp only [hd]; rw [ih]; rfl

/-- `Placed` holds for a memory with the entry permissions and the entry image bytes. -/
theorem placed_of {base : Addr} {m0 m : Memory} (placed : Placed base m0) (auth : Auth m0 m)
    (img : ∀ k, k < imageSpan → m.read8 (base + BitVec.ofNat 64 k) = m0.read8 (base + BitVec.ofNat 64 k)) :
    Placed base m := by
  refine ⟨⟨?_, ?_⟩, placed.window, placed.aligned, ?_, ?_⟩
  · intro r hr i hi
    have inside := (Ssz.RISCV64.SailRun.routines_inside r hr).2
    rw [Ssz.RISCV64.SailRun.routine_address, img _ (by unfold imageSpan; omega),
      ← Ssz.RISCV64.SailRun.routine_address]
    exact placed.loaded.1 r hr i hi
  · intro j hj
    rw [Ssz.RISCV64.SailRun.sha_address, img _ (by unfold imageSpan; omega),
      ← Ssz.RISCV64.SailRun.sha_address]
    exact placed.loaded.2 j hj
  · rw [Ssz.RISCV64.Bytes.canExec_of_auth auth]; exact placed.exec
  · intro p hp; rw [auth.perm p] at hp; exact placed.ram p hp

/-! ## A Sail state that agrees with the CPU at a call -/

/-- The integer register values of a CPU, by number. -/
def gOf (t : CPU) (i : Nat) : Addr := t.reg (BitVec.ofNat 5 i)

/-- The scalar board registers with the PC and the integer registers set. -/
def sailRegs (pc : Addr) (g : Nat → Addr) :=
  scalarBoardState.regs
    |>.insert .PC pc
    |>.insert .x1 (g 1) |>.insert .x2 (g 2) |>.insert .x3 (g 3) |>.insert .x4 (g 4)
    |>.insert .x5 (g 5) |>.insert .x6 (g 6) |>.insert .x7 (g 7) |>.insert .x8 (g 8)
    |>.insert .x9 (g 9) |>.insert .x10 (g 10) |>.insert .x11 (g 11) |>.insert .x12 (g 12)
    |>.insert .x13 (g 13) |>.insert .x14 (g 14) |>.insert .x15 (g 15) |>.insert .x16 (g 16)
    |>.insert .x17 (g 17) |>.insert .x18 (g 18) |>.insert .x19 (g 19) |>.insert .x20 (g 20)
    |>.insert .x21 (g 21) |>.insert .x22 (g 22) |>.insert .x23 (g 23) |>.insert .x24 (g 24)
    |>.insert .x25 (g 25) |>.insert .x26 (g 26) |>.insert .x27 (g 27) |>.insert .x28 (g 28)
    |>.insert .x29 (g 29) |>.insert .x30 (g 30) |>.insert .x31 (g 31)

def regMachine (pc : Addr) (g : Nat → Addr) : RegisterMachine :=
  { scalarBoardState with regs := sailRegs pc g }

def regFile (g : Nat → Addr) : Vector Addr 32 := Vector.ofFn fun i => if i.val = 0 then 0 else g i.val

theorem board_regs (pc : Addr) (g : Nat → Addr) : ScalarBoard (regMachine pc g) := by
  constructor <;> simp [regMachine, sailRegs, scalarBoardState, scalarRAMState, Std.ExtDHashMap.get?_insert]
  rfl

theorem regs_agree (pc : Addr) (g : Nat → Addr) (mem : Memory) :
    RegistersAgree (regMachine pc g) ⟨pc, regFile g, mem⟩ := by
  constructor
  · simp [regMachine, sailRegs, Std.ExtDHashMap.get?_insert]
  · intro r
    obtain ⟨n, hn⟩ : ∃ n, r.toNat = n := ⟨_, rfl⟩
    have h : n < 32 := by rw [← hn]; exact r.isLt
    have : r = BitVec.ofNat 5 n := by rw [← hn]; simp
    subst this
    interval_cases n
    · simp [readGpr, CPU.reg]
    all_goals
      unfold readGpr
      rw [if_neg (by decide)]
      simp (config := {decide := true}) only [regMachine, sailRegs, Std.ExtDHashMap.get?_insert,
        dite_false, dite_true, Option.map_some, cast_cast, cast_eq]
      simp [CPU.reg, regFile]

theorem reg_regFile (t : CPU) (r : Reg) : (CPU.mk t.pc (regFile (gOf t)) t.mem).reg r = t.reg r := by
  unfold CPU.reg
  by_cases h : r = 0
  · simp [h]
  · rw [if_neg h, if_neg h]
    have hn : r.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    simp only [regFile, Vector.getElem_ofFn, hn, if_false, gOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    unfold CPU.reg
    rw [if_neg h]

/-- The Sail state at a call: scalar board registers holding the CPU's PC and integer
registers, and the RAM map of `sm` with the CPU's bytes. -/
def sailOf (sm : RegisterMachine) (t : CPU) : RegisterMachine :=
  { regMachine t.pc (gOf t) with mem := sm.mem.map fun k _ => t.mem.read8 (BitVec.ofNat 64 k) }

/-- **Open problem 1.** A Sail machine whose RAM agrees with the memory `m0` gives a Sail
machine on the scalar board that agrees with every CPU whose memory has the permissions
of `m0`. -/
theorem sailAt {m0 : Memory} {sm : RegisterMachine} (ram : RAMAgrees m0 sm) {t : CPU}
    (perm : ∀ p, t.mem.perm p = m0.perm p) :
    ScalarBoard (sailOf sm t) ∧ StateAgrees (sailOf sm t) t := by
  refine ⟨ScalarBoard.replaceRAM (board_regs _ _) _, ⟨?_, ?_⟩⟩
  · have h := regs_agree t.pc (gOf t) t.mem
    refine ⟨h.pc, fun r => (h.gprs r).trans ?_⟩
    rw [reg_regFile]
  · intro a mapped
    have e := ram a (by rw [← perm a]; exact mapped)
    show (sm.mem.map fun k _ => t.mem.read8 (BitVec.ofNat 64 k)).get? a.toNat = _
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_map]
    rw [Std.ExtHashMap.get?_eq_getElem?] at e
    rw [e]
    simp

/-! ## Bytes of a callee's accesses -/

/-- Every byte a callee accesses is in its stack region, in the image, or in its data bytes. -/
theorem byte_cases {bound : Nat} {e : Env} {pick : Access → Bool} {trace : List Event} {p : Address}
    (hp : p ∈ ((accesses trace).filter pick).flatMap Ssz.RISCV64.Machine.Access.bytes) :
    stack bound e p ∨ image e p ∨ p ∈ dataBytes bound e pick trace := by
  by_cases hs : stack bound e p
  · exact .inl hs
  · by_cases hi : image e p
    · exact .inr (.inl hi)
    · refine .inr (.inr ?_)
      unfold dataBytes
      exact List.mem_filter.mpr ⟨hp, by simp [hs, hi]⟩

/-! ## The local call -/

section
variable {Args : Type}

/-- **Local call.** A caller at depth `d` executes the call instruction `op` at `s`
(`jal ra`). The callee is routine `r` under the general machine, its contract `spec` with
memory `mc` and arguments `a`, and `EqualAt` holds there (from its `equal`, or from an
induction hypothesis when the callee is the caller itself). The caller supplies a Sail
machine whose RAM agrees with its entry memory `m0` (its own admissible entry gives it)
and, for every Sail machine on the scalar board that agrees with the CPU after the `jal`,
the callee's general admissible entry.

Then the run goes from `s` at depth `d` through the whole callee back to depth `d`: a
caller segment whose accesses are the `jal`'s and the callee trace's, whose steps are
`1 + trace.length`, whose calls are the callee's name and the callee's calls. The callee
trace is the run of `runCall` from the callee entry; its abstraction meets the callee's
`Guarantees`, the callee returns under the ABI, and the final memory keeps `Placed`. -/
theorem call {spec : Ssz.Contract.Spec Args} {stepBound : Bytes → Args → Nat} {r : Routine}
    {argsOf : Args → List Nat} {bound : Nat} {mc : Bytes} {a : Args}
    (eq : EqualAt spec .riscv64 stepBound (MachineL.machine r argsOf bound spec.readable spec.writable) mc a)
    {base : Addr} {m0 : Memory} {sm : RegisterMachine} (ram : RAMAgrees m0 sm)
    {s : CPU} (d : Nat) {op : Op} (auth : Auth m0 s.mem)
    (listed : localAt (s.pc - base).toNat = some op)
    (perms : (op.accesses s).all (Access.permitted m0) = true) (isCall : op.kind = .call)
    (adm : ∀ sail : RegisterMachine, ScalarBoard sail → StateAgrees sail (op.step s) →
      Admissible r (argsOf a) bound (spec.readable mc a) (spec.writable mc a) ⟨sail, op.step s, base⟩ mc) :
    ∃ (e : Env) (out : CPU) (trace : List Event),
      e.cpu = op.step s ∧ e.base = base ∧
      Admissible r (argsOf a) bound (spec.readable mc a) (spec.writable mc a) e mc ∧
      runCall base (op.step s) 0 trace.length = some (out, trace) ∧
      Seg base m0 s d out d (op.accesses s ++ accesses trace) (1 + trace.length)
        (calleeName base (op.step s).pc :: Machine.calls base trace) ∧
      spec.Guarantees .riscv64 stepBound (stack bound e) mc a (project bound e out trace) ∧
      out.pc = (op.step s).reg 1 ∧ out.reg 2 = (op.step s).reg 2 ∧
      (∀ x ∈ calleeSaved, out.reg x = (op.step s).reg x) ∧
      Placed base out.mem := by
  have jal := Seg.Seg.call (base := base) d auth listed perms isCall
  have authT : Auth m0 (op.step s).mem := jal.auth
  obtain ⟨board, view⟩ := sailAt ram authT.perm
  let e : Env := ⟨sailOf sm (op.step s), op.step s, base⟩
  have admE : Admissible r (argsOf a) bound (spec.readable mc a) (spec.writable mc a) e mc :=
    adm _ board view
  obtain ⟨⟨f, run, ex⟩, guar⟩ := eq e admE
  obtain ⟨G, R⟩ := guar f run ex
  obtain ⟨fuel, trace, hrun, -, -, hr⟩ := id ex
  have exact : runCall base (op.step s) 0 trace.length = some (f.cpu, trace) :=
    runWith_exact fuel _ 0 _ hrun
  rw [hr] at G
  have authOut : Auth m0 f.cpu.mem := runCall_auth hrun authT
  have done : Done base (op.step s) f.cpu (accesses trace) trace.length (Machine.calls base trace) :=
    ⟨trace, exact, rfl, rfl, rfl⟩
  have seg := jal.trans (Ssz.RISCV64.LocalCall.Seg.callee d done authOut)
  obtain ⟨rpc, rsp, rsaved⟩ := R
  refine ⟨e, f.cpu, trace, rfl, rfl, admE, exact, seg, G, rpc, rsp, rsaved, ?_⟩
  exact runCall_placed hrun admE.placed

end

end Ssz.RISCV64.LocalCallL
