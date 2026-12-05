import SszProofs.ARM64.ssz_hash_pair.Lemmas

/-! The asm-crypto caller entry of `crypto_sha256` at the call in `ssz_hash_pair`. -/

namespace Ssz.ARM64.ssz_hash_pair

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Crypto.Baseline

set_option maxRecDepth 100000

theorem msg_size (m : Arm64.Memory) (l r : BitVec 64) : (pairMessage m l r).bytes.size = 64 := by
  simp only [pairMessage, ByteArray.size, Array.size_ofFn]

theorem msg_fields (m : Arm64.Memory) (l r : BitVec 64) :
    (pairMessage m l r).size = 88 ∧ (pairMessage m l r).offset = 24 := ⟨rfl, rfl⟩

theorem call_entry {base sha : BitVec 64} {s : State} {buf : BitVec 64} (e : Entry base sha s buf)
    {t21 : State} (at21 : AtCall base sha s buf t21) :
    CallerEntry sha t21 (pairMessage s.mem (s.readReg64 (x 1)) (s.readReg64 (x 2))) 88 := by
  have fpA : (fpOf s).toNat % 16 = 0 := aligned_sub _ _ e.spAligned (by decide) (by have := e.spRoom; omega)
  have fpN : (fpOf s).toNat = s.sp.toNat - 96 := by
    rw [fpOf]
    have : s.sp + (0 - BitVec.ofNat 64 96) = s.sp - BitVec.ofNat 64 96 := by simp [BitVec.sub_eq_add_neg]
    rw [this, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; have := e.spRoom; omega)]
    simp
  have x0r : t21.readReg64 .x0 = buf := at21.x0
  have x1r : t21.readReg64 .x1 = s.readReg64 (x 3) := at21.x1
  have stk : entryStack t21 = fpOf s - 416#64 := by rw [entryStack, at21.sp]
  have msgSize := msg_size s.mem (s.readReg64 (x 1)) (s.readReg64 (x 2))
  refine ⟨?_, show (88 : Nat) < 2 ^ 64 by norm_num, show (88 : Nat) ≤ 88 from le_rfl, by decide,
    by rw [msgSize]; norm_num,
    by rw [x0r]; exact e.bufAligned, by rw [x1r]; exact e.outAligned,
    by rw [at21.sp]; exact fpA, by rw [at21.sp, fpN]; have := e.spRoom; omega,
    ?_, ?_, ?_, e.imageValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, at21.pc, at21.running,
    at21.linked.crypto⟩
  · unfold Crypto.Reference.ByteList.WellFormed
    rw [msgSize]; simp only [pairMessage]; decide
  all_goals simp only [callerInput, callerOutput, callerStack, x0r, x1r, stk]
  · exact e.inputValid
  · exact e.outputValid
  · exact e.stackValid
  · exact e.outputInput
  · exact e.outputStack
  · exact e.outputImage
  · exact e.stackInput
  · exact e.stackImage
  · intro p hp; rw [at21.mem, bodyMem]
    exact copyMem_canRead _ _ _ _ _ (copyMem_canRead _ _ _ _ _ (enter_canRead _ _ _ _ _ (e.inputRead p hp)))
  · intro p hp; rw [at21.mem, bodyMem]
    exact copyMem_canRead _ _ _ _ _ (copyMem_canRead _ _ _ _ _ (enter_canRead _ _ _ _ _ (e.stackRead p hp)))
  · intro p hp; rw [at21.mem, bodyMem, copyMem_canWrite, copyMem_canWrite, enter_canWrite]; exact e.stackWrite p hp
  · intro p hp; rw [at21.mem, bodyMem, copyMem_canWrite, copyMem_canWrite, enter_canWrite]; exact e.outputWrite p hp
  · have h : (bodyMem s buf).read64 buf = s.mem.read64 buf := by
      have := header_read e 0 (by omega)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [at21.mem, h, e.size, (msg_fields s.mem (s.readReg64 (x 1)) (s.readReg64 (x 2))).1]
  · rw [at21.mem, header_read e 8 (by omega)]; exact e.offset
  · rw [at21.mem, header_read e 16 (by omega), msgSize]; exact e.count
  · intro i
    have hi : i.val < 64 := lt_of_lt_of_eq i.isLt msgSize
    have h := message_bytes e ⟨i.val, hi⟩
    rw [at21.mem, (msg_fields s.mem (s.readReg64 (x 1)) (s.readReg64 (x 2))).2]
    exact h

end Ssz.ARM64.ssz_hash_pair
