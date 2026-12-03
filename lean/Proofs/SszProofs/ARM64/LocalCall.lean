import SszProofs.ARM64.Contract
import SszProofs.ARM64.Instructions
import SszProofs.ARM64.FrameMacros

/-!
A call of a local asm-ssz function inside a caller's call.

A BL from asm-ssz code to asm-ssz code enters the callee one call level below
the caller. The callee's `Exec` (a `DWalk` at depth 0 from its entry) is then
the rest of the callee (`RetSeg`), and with the BL it is one flat segment of the
caller (`Seg.call`). Nothing depends on where the return address lies, so the
callee may be the caller itself (recursion).

- `EqualAt`: the conclusion of `Spec.Equal` at one entry. `equal_at` gets it
  from a callee's `equal`; a recursive caller gets it from its induction
  hypothesis (for example `∀ e m a, measure m a < n → spec.entry m a →
  M.admissible e m a → EqualAt spec stepBound M e m a`).
- `local_call`: from `EqualAt` at the callee's entry environment (the state
  after the BL), the caller gets a segment from the BL to the callee's final
  state, the callee's `Guarantees` for its projected run, and `Returned`.
- `equal_of_induction`: `Spec.Equal` by strong induction on a measure.
- `local_call_ret`, `local_call_pc`: for a BL, the callee's return address is
  the word after the BL and it starts at the BL's target.
-/

namespace Ssz.ARM64.Contract

open Arm64 Crypto.ARM64.Imported Ssz.ARM64

/-- The conclusion of `Spec.Equal` at one entry environment, memory and argument. -/
def EqualAt {Args : Type} (spec : Ssz.Contract.Spec Args) (stepBound : Bytes → Args → Nat)
    (M : Ssz.Contract.Machine Args) (e : M.Env) (m : Bytes) (a : Args) : Prop :=
  (∃ f run, M.exec e f run) ∧
    ∀ f run, M.exec e f run → spec.Guarantees .arm64 stepBound (M.stack e) m a run ∧ M.returned e f

theorem equal_at {Args : Type} {spec : Ssz.Contract.Spec Args} {stepBound : Bytes → Args → Nat}
    {M : Ssz.Contract.Machine Args} (equal : spec.Equal .arm64 stepBound M) {e : M.Env} {m : Bytes} {a : Args}
    (he : spec.entry m a) (adm : M.admissible e m a) : EqualAt spec stepBound M e m a :=
  equal e m a he adm

/-- Strong induction on a measure `μ`: `EqualAt` at every admissible entry of a
smaller measure gives `EqualAt` at this one, so `Spec.Equal` holds. A recursive
function proves `step` with `local_call`, taking the inner call's `EqualAt` from
the hypothesis. -/
theorem equal_of_induction {Args : Type} {spec : Ssz.Contract.Spec Args} {stepBound : Bytes → Args → Nat}
    {M : Ssz.Contract.Machine Args} (μ : Bytes → Args → Nat)
    (step : ∀ e m a, spec.entry m a → M.admissible e m a →
      (∀ e' m' a', μ m' a' < μ m a → spec.entry m' a' → M.admissible e' m' a' →
        EqualAt spec stepBound M e' m' a') →
      EqualAt spec stepBound M e m a) :
    spec.Equal .arm64 stepBound M := by
  suffices ∀ n e m a, μ m a < n → spec.entry m a → M.admissible e m a → EqualAt spec stepBound M e m a from
    fun e m a he adm => this _ e m a (Nat.lt_succ_self _) he adm
  intro n
  induction n with
  | zero => intro e m a h; omega
  | succ n ih =>
    intro e m a h he adm
    exact step e m a he adm fun e' m' a' lt he' adm' => ih e' m' a' (by omega) he' adm'

/-- The callee's environment at a call instruction: the state after it. -/
def calleeEnv (base sha : BitVec 64) (i : Instr) (t : State) (stackBytes : Nat) : Env :=
  ⟨(program base sha).evalInst i t, base, sha, stackBytes⟩

/-- A local call. `t` is the caller's state at a call instruction `i`; the
callee is the function at text offset `offset` with argument list `args`,
entered with the state after `i` (`calleeEnv`). From `EqualAt` at that entry
the caller gets the call as one flat segment from `t` to the callee's final
state `f`, with the callee's guarantees for the projected run and the ABI at its
return. -/
theorem local_call {Args : Type} {spec : Ssz.Contract.Spec Args} {stepBound : Bytes → Args → Nat}
    {offset : Nat} {args : Args → List Nat} {base sha ret : BitVec 64} {t : State} {i : Instr}
    {stackBytes : Nat} {m : Bytes} {a : Args}
    (running : t.status = .Running) (fetched : (program base sha).fetchMem t.mem t.pc = some i)
    (isCall : callInstr i = true)
    (callee : EqualAt spec stepBound (machine spec offset args) (calleeEnv base sha i t stackBytes) m a) :
    ∃ f evs, Seg base sha ret t f (mkEvent sha i t :: evs) ∧
      spec.Guarantees .arm64 stepBound (stack (calleeEnv base sha i t stackBytes)) m a
        (project (calleeEnv base sha i t stackBytes) f evs) ∧
      Returned (calleeEnv base sha i t stackBytes) f := by
  obtain ⟨⟨f, run, evs, walk, hrun⟩, all⟩ := callee
  obtain ⟨g, r⟩ := all f run ⟨evs, walk, hrun⟩
  subst hrun
  exact ⟨f, evs, Seg.call running fetched isCall walk.retSeg, g, r⟩

/-- After a BL the callee's return address is the word after the BL. -/
theorem local_call_ret (base sha : BitVec 64) (off : BitVec 64) (t : State) (stackBytes : Nat) :
    ret (calleeEnv base sha (.bl off) t stackBytes) = t.pc + 4#64 := by
  simp only [ret, calleeEnv]
  rw [exec_bl, setPC_read]
  exact read_write_eq _ 30#5 _ (by decide)

/-- After a BL the callee starts at the BL's target. -/
theorem local_call_pc (base sha : BitVec 64) (off : BitVec 64) (t : State) (stackBytes : Nat) :
    (calleeEnv base sha (.bl off) t stackBytes).state.pc = t.pc + off := by
  simp only [calleeEnv]
  rw [exec_bl, setPC_pc]

end Ssz.ARM64.Contract
