import SszProofs.ARM64.Trace
import SszProofs.ARM64.ShaCall
import Proofs.ARM64.ImportedReturnFetch
import Proofs.ARM64.ImportedCallBounds

/-!
The traced call of the linked `crypto_sha256`: its instructions are steps of the
asm-ssz program along asm-crypto's checked static path (`wholeCallCode`), every
one inside the `crypto_sha256` image, and their number depends only on the
message length. The state at its return meets `ShaReturn`, from the same
asm-crypto results that `Crypto.ARM64.Imported.sha256_callable` composes.
-/

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline

set_option maxRecDepth 100000

/-- `fetchMem` reads memory only; hookless programs fetch alike. -/
theorem fetchMem_transfer {p q : Program} (hp : Hookless p) (hq : Hookless q) (m : Arm64.Memory) (pc : BitVec 64) :
    p.fetchMem m pc = q.fetchMem m pc := by
  simp only [Program.fetchMem, hp pc, hq pc]

/-- An instruction that the `crypto_sha256` program fetches lies inside its 896 bytes. -/
theorem sha_fetch_inside (sha pc : BitVec 64) (i : Instr) (h : (shaProgram sha).fetch pc = some i) :
    (pc - sha).toNat < 896 := by
  have len : (shaProgram sha).code.length = 896 := program_code_length sha
  have pbase : (shaProgram sha).base = sha := rfl
  unfold Program.fetch at h
  rw [shaProgram_hookless sha pc] at h
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false, pbase] at h
  apply Nat.lt_of_not_le
  intro big
  have none : (shaProgram sha).readWordOff (pc - sha).toNat = none := by
    unfold Program.readWordOff
    split
    · rfl
    · rw [List.drop_eq_nil_of_le (by rw [len]; exact big)]
  rw [none] at h
  cases h

/-- The number of `crypto_sha256` instructions for a message of `n` bytes. -/
def shaSteps (n : Nat) : Nat := (wholeCallCode (BitVec.ofNat 64 n)).length

theorem shaSteps_64 : shaSteps 64 = 6264 := by
  rw [shaSteps, whole_call_code_length]
  rfl

/-- A static path that ends at its first RET is a segment inside the
`crypto_sha256` image from call depth 1 (the callee) back to depth 0 (the caller):
`crypto_sha256` has no call instruction. -/
theorem seg_of_staticPath {base sha : BitVec 64} (before : List (BitVec 32)) (returnWord : BitVec 32)
    (returnReg : Reg) (s out : State) (decodedReturn : decode returnWord = some (.ret returnReg))
    (noReturns : NoReturns before) (permitted : PermittedWords (before ++ [returnWord]))
    (loaded : (shaProgram sha).CodeLoaded s.mem)
    (executed : runWords (before ++ [returnWord]) s = some out)
    (path : StaticPath sha (before ++ [returnWord]) s) (running : out.status = .Running) :
    ∃ evs, RetSeg base sha s out evs ∧ evs.length = before.length + 1 ∧
      ∀ ev ∈ evs, (ev.pc - sha).toNat < 896 := by
  have toProg : ∀ (u : State) (i : Instr), (shaProgram sha).fetch u.pc = some i →
      (shaProgram sha).CodeLoaded u.mem → (program base sha).fetchMem u.mem u.pc = some i := by
    intro u i f l
    rw [fetchMem_transfer (program_hookless base sha) (shaProgram_hookless sha)]
    exact loaded_fetch_of_fetch l f
  have evalEq : ∀ (u : State) (i : Instr), permittedInstruction i = true →
      (program base sha).evalInst i u = execInstWithSvc noSyscalls i u := by
    intro u i allowed
    rw [← evalInst_permitted sha i allowed]
    rfl
  induction before generalizing s with
  | nil =>
    simp only [List.nil_append, runWords, decodedReturn] at executed
    have outEq : execInstWithSvc noSyscalls (.ret returnReg) s = out := by
      simpa only [runWords, Option.bind_some, Option.some.injEq] using executed
    have parts : (shaProgram sha).fetch s.pc = some (.ret returnReg) ∧ True := by
      simpa only [List.nil_append, StaticPath, decodedReturn] using path
    have allowed := permitted returnWord (by simp) (.ret returnReg) decodedReturn
    have beforeRunning := permitted_running_before (.ret returnReg) allowed s (by rw [outEq]; exact running)
    refine ⟨[mkEvent sha (.ret returnReg) s], ?_, rfl, ?_⟩
    · intro k
      have seg := DSeg.cons (base := base) (d := k + 1) (d' := k) beforeRunning (toProg s _ parts.1 loaded)
        (by simp) (by rw [depthAfter_ret (k + 1) rfl, Nat.add_sub_cancel]; exact DSeg.nil k _)
      rw [evalEq s _ allowed, outEq] at seg
      exact seg
    · intro ev hev
      rw [List.mem_singleton] at hev
      subst hev
      exact sha_fetch_inside sha s.pc _ parts.1
  | cons word rest ih =>
    cases decoded : decode word with
    | none => simp [runWords, decoded] at executed
    | some instruction =>
      change runWords (word :: (rest ++ [returnWord])) s = some out at executed
      rw [runWords, decoded] at executed
      change runWords (rest ++ [returnWord]) (execInstWithSvc noSyscalls instruction s) = some out at executed
      have parts : (shaProgram sha).fetch s.pc = some instruction ∧
          StaticPath sha (rest ++ [returnWord]) (execInstWithSvc noSyscalls instruction s) := by
        simpa only [List.cons_append, StaticPath, decoded] using path
      have allowed := permitted word (by simp) instruction decoded
      have nextPermitted : PermittedWords (rest ++ [returnWord]) := permitted.tail
      have nextRunning := runWords_running_before _ _ out nextPermitted executed running
      have beforeRunning := permitted_running_before instruction allowed s nextRunning
      have notReturn : retInstr instruction = false := by
        cases instruction <;> try rfl
        rename_i r
        exact absurd decoded (noReturns word (by simp) r)
      obtain ⟨evs, seg, len, inside⟩ := ih _ noReturns.tail nextPermitted
        (permitted_codeLoaded instruction allowed s loaded) executed parts.2
      refine ⟨mkEvent sha instruction s :: evs, ?_, by simp [len], ?_⟩
      · have notCall : callInstr instruction = false := by
          cases instruction <;> first | rfl | exact absurd allowed (by simp only [permittedInstruction]; decide)
        intro k
        apply DSeg.cons beforeRunning (toProg s _ parts.1 loaded) (by rw [notReturn]; simp)
        rw [depthAfter_flat (k + 1) notReturn notCall, evalEq s _ allowed]
        exact seg k
      · intro ev hev
        rcases List.mem_cons.mp hev with rfl | later
        · exact sha_fetch_inside sha s.pc _ parts.1
        · exact inside ev later

/-- The traced call of `crypto_sha256` from the caller state at its first
instruction (call depth 1) to its return (depth 0). -/
theorem sha_seg {base sha : BitVec 64} {t : State} {msg : Crypto.Reference.ByteList} {extent : Nat}
    (entry : CallerEntry sha t msg extent) (linked : Linked base sha t.mem) :
    ∃ u evs, RetSeg base sha t u evs ∧ evs.length = shaSteps msg.bytes.size ∧
      (∀ ev ∈ evs, (ev.pc - sha).toNat < 896) ∧ ShaReturn base sha t msg u := by
  have inputs := caller_entry_inputs sha t msg extent entry
  obtain ⟨out, executed, path, _, nv, sp, pc, zero, running, digest⟩ :=
    whole_call_sha256_staticPath sha t msg.bytes inputs
  have frame := whole_call_memory_frame sha t msg.bytes inputs out executed
  have count := BitVec.ofNat 64 msg.bytes.size
  have shape := whole_call_final_return (BitVec.ofNat 64 msg.bytes.size)
  have without := whole_call_without_return (BitVec.ofNat 64 msg.bytes.size)
  obtain ⟨evs, seg, len, inside⟩ := seg_of_staticPath (base := base)
    (wholeCallBeforeReturnCode (BitVec.ofNat 64 msg.bytes.size)) Crypto.ARM64.imageWords[150]! .x30 t out
    final_return_decode without.2 (by rw [← shape]; exact whole_call_permitted _) entry.loaded
    (by rw [← shape]; exact executed) (by rw [← shape]; exact path) running
  refine ⟨out, evs, seg, ?_, inside, ?_⟩
  · rw [len, shaSteps, shape, List.length_append, List.length_singleton]
  · refine ⟨sp, pc, zero, running, ?_, ?_, frame, ?_⟩
    · intro j hj
      by_cases h31 : j = 31#5
      · subst h31; rfl
      · have lt : j.toNat < 31 := by
          have := j.isLt
          have : j.toNat ≠ 31 := fun e => h31 (BitVec.eq_of_toNat_eq (by simpa using e))
          omega
        have := congrFun nv ⟨j.toNat - 18, by omega⟩
        simp only [nonvolatile] at this
        have e : BitVec.ofNat 5 (18 + (j.toNat - 18)) = j := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        rw [e] at this
        exact this
    · rw [digest]; rfl
    · have frame' : ∀ p, (callerStack t).bytes ≤ (p - (callerStack t).base).toNat →
          (callerOutput t).bytes ≤ (p - (callerOutput t).base).toNat → out.mem.cells p = t.mem.cells p :=
        fun p a b => frame p a b
      refine ⟨?_, ?_, linked.reach⟩
      · exact loaded_after_frame linked.library _ _ entry.stackValid entry.outputValid entry.stackWrite
          entry.outputWrite frame'
      · exact loaded_after_frame linked.crypto _ _ entry.stackValid entry.outputValid entry.stackWrite
          entry.outputWrite frame'

end Ssz.ARM64
