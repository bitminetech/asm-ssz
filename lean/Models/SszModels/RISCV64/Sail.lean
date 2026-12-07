import Models.RISCV64SailHart
import Models.RISCV64SailStep

/-! The pinned Sail scalar step, extended with the RV64M unsigned division and
remainder that `ssz_decode_value` uses.

asm-crypto's `executeScalar` names the Sail instruction cases its routines use.
`ssz_decode_value` also uses `divu` and `remu` (Sail `DIV` and `REM`). This
module adds exactly those two cases, each specialized from the pinned Sail
dispatcher `execute`, and checks them against it. Every other instruction runs
through asm-crypto's dispatcher unchanged, so every successful asm-crypto
retirement is also a successful retirement here (`retireSsz_of_retireScalar`). -/

noncomputable section

namespace Ssz.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Crypto.RISCV64 Crypto.RISCV64.SailPort

/-- The pinned Sail dispatcher specialized to the division instruction. -/
def execute_DIV (rs2 rs1 rd : regidx) (unsigned : Bool) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_D]
    (LeanRV64D.Functions.execute (.Make_instruction_D (.DIV (rs2, rs1, rd, unsigned))))

/-- The pinned Sail dispatcher specialized to the remainder instruction. -/
def execute_REM (rs2 rs1 rd : regidx) (unsigned : Bool) : SailM ExecutionResult :=
  dsimp% only [LeanRV64D.Functions.execute, LeanRV64D.Functions.execute_Make_instruction_R]
    (LeanRV64D.Functions.execute (.Make_instruction_R (.REM (rs2, rs1, rd, unsigned))))

def executeExtra : instruction → Option (SailM ExecutionResult)
  | .Make_instruction_D (.DIV (rs2, rs1, rd, unsigned)) => some (execute_DIV rs2 rs1 rd unsigned)
  | .Make_instruction_R (.REM (rs2, rs1, rd, unsigned)) => some (execute_REM rs2 rs1 rd unsigned)
  | _ => none

-- Check both added cases against the original upstream dispatcher. These are
-- `example`s, as in asm-crypto: the upstream `execute` mentions every platform
-- service, so a named theorem would carry those platform axioms.
set_option maxRecDepth 65536 in
example {i : instruction} {action : SailM ExecutionResult}
    (accepted : executeExtra i = some action) : execute i = action := by
  unfold executeExtra at accepted
  split at accepted <;> first | exact Option.some.inj accepted | cases accepted

def executeSsz (i : instruction) : SailM ExecutionResult :=
  match executeScalar i with
  | some action => action
  | none => (executeExtra i).getD (pure (.Illegal_Instruction ()))

/-- Every case the extended dispatcher runs is the upstream dispatcher's case. -/
example {i : instruction}
    (accepted : executeScalar i ≠ none ∨ executeExtra i ≠ none) : executeSsz i = execute i := by
  unfold executeSsz
  cases scalar : executeScalar i with
  | some action =>
    have : execute i = action := by
      unfold executeScalar at scalar
      split at scalar <;> first | exact Option.some.inj scalar | cases scalar
    exact this.symm
  | none =>
    simp only [scalar, ne_eq, not_true_eq_false, false_or] at accepted
    cases extra : executeExtra i with
    | none => exact absurd extra accepted
    | some action =>
      simp only [Option.getD_some]
      unfold executeExtra at extra
      split at extra <;> first | exact (Option.some.inj extra).symm | cases extra

/-- `retireScalar` with the extended dispatcher. -/
def retireSsz (bytes : Nat) (i : instruction) : SailM Bool := do
  set_next_pc ((← get_arch_pc ()) + BitVec.ofNat 64 bytes)
  let result ← executeSsz i
  let result ← match result with
    | .ExecuteAs expanded => executeSsz expanded
    | other => pure other
  match result with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

/-- `stepScalar` with the extended dispatcher. -/
def stepSsz : SailM (Option instruction) := do
  match ← fetch () with
  | .F_RVC bits =>
    if !(← currentlyEnabled .Ext_Zca) then return none
    let i ← ext_decode_compressed bits
    return if ← retireSsz 2 i then some i else none
  | .F_Base bits =>
    let i ← ext_decode bits
    return if ← retireSsz 4 i then some i else none
  | _ => return none

def activeSsz := activeWith executeSsz

/-- One Sail hart step with the extended dispatcher. -/
def hartStepSsz := stepWith activeSsz

theorem executeSsz_of_scalar {i : instruction} {action : SailM ExecutionResult}
    (h : executeScalar i = some action) : executeSsz i = action := by
  simp [executeSsz, h]

theorem executeSupported_of_none {i : instruction} (h : executeScalar i = none) :
    executeSupported i = pure (.Illegal_Instruction ()) := by
  simp [executeSupported, h]

private theorem run_bind' {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    (a >>= k).run m = match a.run m with
      | .ok v m' => (k v).run m'
      | .error e m' => .error e m' := by
  simp only [EStateM.run, bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure' {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

/-- The final match of a retirement succeeds only on `Retire_Success`. -/
private theorem finish_success {r : ExecutionResult} {t out : Machine}
    (h : ((match r with
      | .Retire_Success () => do tick_pc (); pure true
      | _ => pure false : SailM Bool)).run t = .ok true out) :
    r = .Retire_Success () := by
  cases r <;> simp only [run_bind', run_pure'] at h <;> try (cases h)
  · rfl

/-- If the dispatcher result is illegal, nothing retires. -/
private theorem executeSupported_some_of_success {i : instruction} {m t : Machine}
    {r : ExecutionResult} (run : (executeSupported i).run m = .ok r t)
    (notIllegal : r ≠ .Illegal_Instruction ()) : ∃ action, executeScalar i = some action := by
  cases h : executeScalar i with
  | some action => exact ⟨action, rfl⟩
  | none =>
    rw [executeSupported_of_none h] at run
    simp only [run_pure', EStateM.Result.ok.injEq] at run
    exact absurd run.1.symm notIllegal

/-- Every successful asm-crypto retirement is the same successful retirement
under the extended dispatcher. -/
theorem retireSsz_of_retireScalar {m out : Machine} {bytes : Nat} {i : instruction}
    (ran : (retireScalar bytes i).run m = .ok true out) :
    (retireSsz bytes i).run m = .ok true out := by
  unfold retireScalar at ran
  unfold retireSsz
  simp only [run_bind'] at ran ⊢
  revert ran
  cases (get_arch_pc ()).run m with
  | error e t => intro ran; exact ran
  | ok pc m1 =>
    simp only
    cases (set_next_pc (pc + BitVec.ofNat 64 bytes)).run m1 with
    | error e t => intro ran; exact ran
    | ok u m2 =>
      simp only
      cases first : (executeSupported i).run m2 with
      | error e t =>
        intro ran
        simp at ran
      | ok r m3 =>
        intro ran
        have notIllegal : r ≠ .Illegal_Instruction () := by
          rintro rfl
          revert ran
          simp
        obtain ⟨action, known⟩ := executeSupported_some_of_success first notIllegal
        have same : executeSsz i = executeSupported i := by
          simp [executeSsz, executeSupported, known]
        rw [same, first]
        simp only
        cases r with
        | ExecuteAs j =>
          simp only [run_bind'] at ran ⊢
          revert ran
          cases second : (executeSupported j).run m3 with
          | error e t => intro ran; simp at ran
          | ok r2 m4 =>
            intro ran
            have notIllegal2 : r2 ≠ .Illegal_Instruction () := by
              rintro rfl
              revert ran
              simp
            obtain ⟨action2, known2⟩ := executeSupported_some_of_success second notIllegal2
            have same2 : executeSsz j = executeSupported j := by
              simp [executeSsz, executeSupported, known2]
            rw [same2, second]
            exact ran
        | _ => exact ran

end Ssz.RISCV64.SailPort
