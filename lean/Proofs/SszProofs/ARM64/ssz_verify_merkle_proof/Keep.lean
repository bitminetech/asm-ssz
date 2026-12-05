import SszProofs.ARM64.ShaTrace
import SszProofs.ARM64.Copy32
import Proofs.ARM64.ImportedZeroPad

/-!
Permissions across stores and across the traced `crypto_sha256` call.

`Keep before after`: every byte readable before is readable after, and
writability is unchanged. Stores keep it (a store only clears lazy-free bits
and keeps the normalized permission). Every permitted instruction keeps it, so
the whole `crypto_sha256` call keeps it: `sha_seg_keep` is `sha_seg` with this
extra fact, which the loop of `ssz_verify_merkle_proof` needs because the next
level reads and writes the callee's output and stack again.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Crypto.Baseline

set_option maxRecDepth 100000

/-- Readable bytes stay readable; writability is unchanged. -/
def Keep (before after : Arm64.Memory) : Prop :=
  ∀ p, (before.canRead p 1 = true → after.canRead p 1 = true) ∧ after.canWrite p 1 = before.canWrite p 1

theorem Keep.refl (m : Arm64.Memory) : Keep m m := fun _ => ⟨id, rfl⟩

theorem Keep.trans {a b c : Arm64.Memory} (one : Keep a b) (two : Keep b c) : Keep a c := fun p =>
  ⟨fun h => (two p).1 ((one p).1 h), (two p).2.trans (one p).2⟩

theorem keep_write8 (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) : Keep m (m.write8 a v) := fun p =>
  ⟨fun h => canRead_write8 m a v p 1 h, by simp [Arm64.Memory.canWrite]⟩

theorem keep_write64 (m : Arm64.Memory) (a v : BitVec 64) : Keep m (m.write64 a v) := fun p =>
  ⟨fun h => Crypto.ARM64.Imported.canRead_write64 m a v p 1 h, Ssz.ARM64.canWrite_write64 m a v p 1⟩

theorem keep_writeSized (m : Arm64.Memory) (sz : MemWidth) (a v : BitVec 64) : Keep m (m.writeSized sz a v) := by
  cases sz with
  | B8 => exact keep_write8 m a _
  | H16 =>
    simp only [Arm64.Memory.writeSized, Arm64.Memory.write16]
    exact (keep_write8 _ _ _).trans (keep_write8 _ _ _)
  | W32 =>
    simp only [Arm64.Memory.writeSized, Arm64.Memory.write32]
    exact (((keep_write8 _ _ _).trans (keep_write8 _ _ _)).trans (keep_write8 _ _ _)).trans (keep_write8 _ _ _)
  | X64 => exact keep_write64 m a v

theorem keep_of_eq {m m' : Arm64.Memory} (h : m' = m) : Keep m m' := h ▸ Keep.refl m

theorem keep_str (size : MemWidth) (rt : Reg) (addr : AddrMode) (s : State) :
    Keep s.mem (execStr size rt addr s).mem := by
  simp only [execStr]
  repeat' split
  all_goals first
    | exact Keep.refl _
    | (simp only [advance_mem, mem_writeReg64, setMem_mem]; exact keep_writeSized _ _ _ _)

theorem keep_stp (w : RegWidth) (rt1 rt2 : Reg) (addr : AddrMode) (s : State) :
    Keep s.mem (execStp w rt1 rt2 addr s).mem := by
  simp only [execStp]
  repeat' split
  all_goals first
    | exact Keep.refl _
    | (simp only [advance_mem, mem_writeReg64, setMem_mem]
       exact (keep_writeSized _ _ _ _).trans (keep_writeSized _ _ _ _))

set_option maxHeartbeats 4000000 in
theorem permitted_keep (instruction : Instr) (allowed : permittedInstruction instruction = true) (s : State) :
    Keep s.mem (execInstWithSvc noSyscalls instruction s).mem := by
  cases instruction <;> simp only [permittedInstruction, Bool.false_eq_true] at allowed
  case str size rt addr => exact keep_str size rt addr s
  case stp w rt1 rt2 addr => exact keep_stp w rt1 rt2 addr s
  all_goals apply keep_of_eq
  all_goals simp only [execInstWithSvc, execLdr, execLdp,
    execAddSubImm, execLogicalImm, execMoveWide, execBitfield,
    execLogicalShift, execAddSubShift, execAddSubExt, execDataProc1]
  all_goals repeat' split
  all_goals rfl

theorem runWords_keep (words : List (BitVec 32)) (s out : State) (permitted : PermittedWords words)
    (executed : runWords words s = some out) : Keep s.mem out.mem := by
  induction words generalizing s with
  | nil =>
    simp only [runWords, Option.some.injEq] at executed
    subst out
    exact Keep.refl _
  | cons word rest ih =>
    cases decoded : Arm64.decode word with
    | none => simp [runWords, decoded] at executed
    | some instruction =>
      rw [runWords, decoded] at executed
      change runWords rest (execInstWithSvc noSyscalls instruction s) = some out at executed
      exact (permitted_keep instruction (permitted word (by simp) instruction decoded) s).trans
        (ih _ permitted.tail executed)

/-- `sha_seg` with the permissions kept. -/
theorem sha_seg_keep {base sha : BitVec 64} {t : State} {msg : Crypto.Reference.ByteList} {extent : Nat}
    (entry : CallerEntry sha t msg extent) (linked : Linked base sha t.mem) :
    ∃ u evs, RetSeg base sha t u evs ∧ evs.length = shaSteps msg.bytes.size ∧
      (∀ ev ∈ evs, (ev.pc - sha).toNat < 896) ∧ ShaReturn base sha t msg u ∧ Keep t.mem u.mem := by
  have inputs := caller_entry_inputs sha t msg extent entry
  obtain ⟨out, executed, path, _, nv, sp, pc, zero, running, digest⟩ :=
    whole_call_sha256_staticPath sha t msg.bytes inputs
  have keep := runWords_keep _ _ _ (whole_call_permitted _) executed
  have frame := whole_call_memory_frame sha t msg.bytes inputs out executed
  have shape := whole_call_final_return (BitVec.ofNat 64 msg.bytes.size)
  have without := whole_call_without_return (BitVec.ofNat 64 msg.bytes.size)
  obtain ⟨evs, seg, len, inside⟩ := seg_of_staticPath (base := base)
    (wholeCallBeforeReturnCode (BitVec.ofNat 64 msg.bytes.size)) Crypto.ARM64.imageWords[150]! .x30 t out
    final_return_decode without.2 (by rw [← shape]; exact whole_call_permitted _) entry.loaded
    (by rw [← shape]; exact executed) (by rw [← shape]; exact path) running
  refine ⟨out, evs, seg, ?_, inside, ?_, keep⟩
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

end Ssz.ARM64.ssz_verify_merkle_proof
