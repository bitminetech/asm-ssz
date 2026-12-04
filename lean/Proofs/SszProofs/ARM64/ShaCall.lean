import SszProofs.ARM64.FrameMacros

/-!
A call of the linked `crypto_sha256` from asm-ssz code, through asm-crypto's
checked callable theorem `Crypto.ARM64.Imported.sha256_callable` (the serial
part of `Crypto.ARM64.sha256.equal`). The callee's steps are steps of the
asm-ssz program, because both programs are hookless with the same
supervisor-call handler. Its frame keeps both loaded images.
-/

namespace Ssz.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline

set_option maxRecDepth 100000

theorem not_canWrite_rx (m : Arm64.Memory) (p : BitVec 64) (h : m.perm p = some Perm.rx) :
    m.canWrite p 1 = false := by
  simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, h, Perm.rx]

theorem contains_of_delta (r : Region) (valid : r.Valid) (p : BitVec 64) (h : (p - r.base).toNat < r.bytes) :
    r.Contains p := by
  unfold Region.Valid at valid
  unfold Region.Contains
  have e : p = r.base + BitVec.ofNat 64 (p - r.base).toNat := (address_reconstruct r.base p).symm
  have hv : (r.base + BitVec.ofNat 64 (p - r.base).toNat).toNat = r.base.toNat + (p - r.base).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (p - r.base).isLt, Nat.mod_eq_of_lt (by omega)]
  rw [e, hv]
  omega

/-- A loaded image stays loaded when the callee changes only writable cells. -/
theorem loaded_after_frame {prog : Program} {before after : Arm64.Memory} (loaded : prog.CodeLoaded before)
    (stack out : Region) (stackValid : stack.Valid) (outValid : out.Valid)
    (stackW : ∀ p, stack.Contains p → before.canWrite p 1 = true)
    (outW : ∀ p, out.Contains p → before.canWrite p 1 = true)
    (frame : ∀ p, stack.bytes ≤ (p - stack.base).toNat → out.bytes ≤ (p - out.base).toNat →
      after.cells p = before.cells p) : prog.CodeLoaded after := by
  apply codeLoaded_of_cells loaded
  intro i hi
  have rx := ((codeLoaded_iff.mp loaded).2.2 i hi).2.1
  apply frame
  · apply Nat.le_of_not_lt
    intro h
    have := stackW _ (contains_of_delta stack stackValid _ h)
    rw [not_canWrite_rx _ _ rx] at this; cases this
  · apply Nat.le_of_not_lt
    intro h
    have := outW _ (contains_of_delta out outValid _ h)
    rw [not_canWrite_rx _ _ rx] at this; cases this

/-- The guarantees of one `crypto_sha256` call that asm-ssz code uses. -/
structure ShaReturn (base sha : BitVec 64) (t : State) (msg : Crypto.Reference.ByteList) (u : State) : Prop where
  sp : u.sp = t.sp
  pc : u.pc = t.readReg64 .x30
  status : u.readReg64 .x0 = 0#64
  running : u.status = .Running
  saved : ∀ j : BitVec 5, 18 ≤ j.toNat → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)
  digest : memoryBytes32 u.mem (t.readReg64 .x1) = (Crypto.Reference.sha256 msg).2.map UInt8.toBitVec
  frame : ∀ p, 416 ≤ (p - entryStack t).toNat → 32 ≤ (p - t.readReg64 .x1).toNat → u.mem.cells p = t.mem.cells p
  linked : Linked base sha u.mem

theorem sha_call {base sha : BitVec 64} {t : State} {msg : Crypto.Reference.ByteList} {extent : Nat}
    (entry : CallerEntry sha t msg extent) (linked : Linked base sha t.mem) :
    ∃ u n, Run (program base sha) n t u ∧ n ≤ 512 + 4000 * ((msg.bytes.size + 8) / 64 + 1) ∧
      ShaReturn base sha t msg u := by
  obtain ⟨u, returned, _, _, nv, sp, pc, zero, running, digest, frame, _⟩ :=
    sha256_callable sha t msg extent entry
  obtain ⟨n, bound, run⟩ := runToReturn_run _ _ _ _ returned
  have run' := run_transfer (shaProgram_hookless sha) (program_hookless base sha) (program_svc base sha).symm run
  refine ⟨u, n, run', bound, sp, pc, zero, running, ?_, digest, frame, ?_⟩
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
  · have frame' : ∀ p, (callerStack t).bytes ≤ (p - (callerStack t).base).toNat →
        (callerOutput t).bytes ≤ (p - (callerOutput t).base).toNat → u.mem.cells p = t.mem.cells p :=
      fun p a b => frame p a b
    refine ⟨?_, ?_, linked.reach⟩
    · exact loaded_after_frame linked.library _ _ entry.stackValid entry.outputValid entry.stackWrite
        entry.outputWrite frame'
    · exact loaded_after_frame linked.crypto _ _ entry.stackValid entry.outputValid entry.stackWrite
        entry.outputWrite frame'

end Ssz.ARM64
