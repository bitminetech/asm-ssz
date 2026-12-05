import SszProofs.RISCV64.SailRetire

/-! Every instruction that Sail decodes for the asm-ssz image retires to its
listed symbolic step.

`ssz_retires` takes the result of a Sail decode certificate
(`sszInstruction (bytes, ast) = some op`) and the placement facts of that
instruction, and proves that the pinned Sail retirement (extended with `divu`
and `remu`) agrees with `Op.step`. Base instructions use asm-crypto's checked
HMAC theorem `hmac_retiresTo_at_placement`; the asm-ssz forms use the lemmas
of `SailRetire`. -/

namespace Ssz.RISCV64.SailPort

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open Ssz.RISCV64 (Op Alu AluI sszInstruction)

private theorem alu' (m : Machine) (s : CPU) (view : StateAgrees m s) (k : Alu) (r l d : regidx) :
    RetiresToSsz m 4 (.Make_instruction_R (.RTYPE (r, l, d, k.rop))) ((Op.alu k (index d) (index l) (index r)).step s) := by
  cases r; cases l; cases d; exact RetiresTo.ssz (alu_retires m s view k _ _ _)

private theorem alui' (m : Machine) (s : CPU) (view : StateAgrees m s) (k : AluI) (imm : BitVec 12)
    (r d : regidx) :
    RetiresToSsz m 4 (.Make_instruction_I (.ITYPE (imm, r, d, k.iop)))
      ((Op.alui k (index d) (index r) (imm.signExtend 64)).step s) := by
  cases r; cases d; exact RetiresTo.ssz (alui_retires m s view k _ _ imm)

private theorem mul' (m : Machine) (s : CPU) (view : StateAgrees m s) (high : Bool) (r l d : regidx) :
    RetiresToSsz m 4 (.Make_instruction_M (.MUL (r, l, d,
        if high then ⟨.High, .Unsigned, .Unsigned⟩ else ⟨.Low, .Signed, .Signed⟩)))
      ((Op.mul high (index d) (index l) (index r)).step s) := by
  cases r; cases l; cases d; exact RetiresTo.ssz (mul_retires m s view high _ _ _)

private theorem divu' (m : Machine) (s : CPU) (view : StateAgrees m s) (r l d : regidx) :
    RetiresToSsz m 4 (.Make_instruction_D (.DIV (r, l, d, true))) ((Op.divu (index d) (index l) (index r)).step s) := by
  cases r; cases l; cases d; exact divu_retires m s view _ _ _

private theorem remu' (m : Machine) (s : CPU) (view : StateAgrees m s) (r l d : regidx) :
    RetiresToSsz m 4 (.Make_instruction_R (.REM (r, l, d, true))) ((Op.remu (index d) (index l) (index r)).step s) := by
  cases r; cases l; cases d; exact remu_retires m s view _ _ _

private theorem bge' (m : Machine) (s : CPU) (view : StateAgrees m s) (board : ScalarBoard m)
    (off : BitVec 13) (r l : regidx)
    (aligned : Sail.BitVec.access (s.pc + off.signExtend 64) 0 = 0#1) :
    RetiresToSsz m 4 (.Make_instruction_B (.BTYPE (off, r, l, .BGE))) ((Op.bge (index l) (index r) (off.signExtend 64)).step s) := by
  cases r; cases l; exact RetiresTo.ssz (bge_retires m s view board _ _ off aligned)

private theorem lwu' (m : Machine) (s : CPU) (view : StateAgrees m s) (board : ScalarBoard m)
    (off : BitVec 12) (r d : regidx)
    (place : DataPlacement (.read (s.reg (index r) + off.signExtend 64) .word))
    (allowed : s.mem.canRead (s.reg (index r) + off.signExtend 64) 4 = true) :
    RetiresToSsz m 4 (.Make_instruction_L (.LOAD (off, r, d, true, 4)))
      ((Op.lwu (index d) (index r) (off.signExtend 64)).step s) := by
  cases r; cases d; exact RetiresTo.ssz (lwu_retires m s view board _ _ off place allowed)

theorem ssz_retires (m : Machine) (s : CPU) (view : StateAgrees m s) (board : ScalarBoard m)
    (even : s.pc.toNat % 2 = 0) (bytes : Nat) (ast : instruction) (op : Op)
    (projection : sszInstruction (bytes, ast) = some op) (width : op.width = bytes)
    (jumpAligned : ∀ d displacement, op = .base (.jal d displacement) →
      Sail.BitVec.access (s.pc + displacement) 0 = 0#1)
    (bgeAligned : ∀ x y displacement, op = .bge x y displacement →
      Sail.BitVec.access (s.pc + displacement) 0 = 0#1)
    (lwuData : ∀ d b imm, op = .lwu d b imm →
      DataPlacement (.read (s.reg b + imm) .word) ∧ s.mem.canRead (s.reg b + imm) 4 = true)
    (shared : ∀ reference, shaInstruction (bytes, ast) = some reference →
      validOperands reference.op = true ∧
        (∀ a ∈ reference.op.accesses s, DataPlacement a) ∧
        (∀ a ∈ reference.op.accesses s, a.permitted s.mem = true)) :
    RetiresToSsz m bytes ast (op.step s) := by
  unfold sszInstruction at projection
  dsimp only at projection
  split at projection
  all_goals
    first
    | (obtain rfl := Option.some.inj projection
       change 4 = bytes at width
       subst bytes)
    | skip
  · exact alu' m s view .sltu _ _ _
  · exact alu' m s view .sll _ _ _
  · exact alu' m s view .srl _ _ _
  · exact alui' m s view .sltiu _ _ _
  · exact alui' m s view .xori _ _ _
  · exact mul' m s view false _ _ _
  · exact mul' m s view true _ _ _
  · exact divu' m s view _ _ _
  · exact remu' m s view _ _ _
  · exact bge' m s view board _ _ _ (bgeAligned _ _ _ rfl)
  · obtain ⟨place, allowed⟩ := lwuData _ _ _ rfl
    exact lwu' m s view board _ _ _ place allowed
  · obtain ⟨base, known, rfl⟩ := Option.map_eq_some_iff.mp projection
    have w : base.width = bytes := width
    exact RetiresTo.ssz (Crypto.HMACSHA256.RISCV64.hmac_retiresTo_at_placement m s view board even
      bytes ast base known w (fun d disp h => jumpAligned d disp (by rw [h])) shared)

end Ssz.RISCV64.SailPort
