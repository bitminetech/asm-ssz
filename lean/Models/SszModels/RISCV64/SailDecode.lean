import Models.RISCV64SailDecodeHMAC
import SszModels.RISCV64.Op

/-! Projection of the pinned Sail decoder's output onto the asm-ssz vocabulary,
and the per-instruction decode relation that the generated certificates prove. -/

noncomputable section

namespace Ssz.RISCV64

open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions

/-- Sail instructions outside the asm-crypto vocabulary map to the extra
asm-ssz forms; every other instruction uses the checked HMAC projection. -/
def sszInstruction (decoded : Nat × instruction) : Option Op :=
  match decoded.2 with
  | .Make_instruction_R (.RTYPE (r, l, d, .SLTU)) => some (.alu .sltu (index d) (index l) (index r))
  | .Make_instruction_R (.RTYPE (r, l, d, .SLL)) => some (.alu .sll (index d) (index l) (index r))
  | .Make_instruction_R (.RTYPE (r, l, d, .SRL)) => some (.alu .srl (index d) (index l) (index r))
  | .Make_instruction_I (.ITYPE (imm, r, d, .SLTIU)) => some (.alui .sltiu (index d) (index r) (imm.signExtend 64))
  | .Make_instruction_I (.ITYPE (imm, r, d, .XORI)) => some (.alui .xori (index d) (index r) (imm.signExtend 64))
  | .Make_instruction_M (.MUL (r, l, d, ⟨.Low, .Signed, .Signed⟩)) => some (.mul false (index d) (index l) (index r))
  | .Make_instruction_M (.MUL (r, l, d, ⟨.High, .Unsigned, .Unsigned⟩)) => some (.mul true (index d) (index l) (index r))
  | .Make_instruction_D (.DIV (r, l, d, true)) => some (.divu (index d) (index l) (index r))
  | .Make_instruction_R (.REM (r, l, d, true)) => some (.remu (index d) (index l) (index r))
  | .Make_instruction_B (.BTYPE (off, r, l, .BGE)) => some (.bge (index l) (index r) (off.signExtend 64))
  | .Make_instruction_L (.LOAD (off, r, d, true, 4)) => some (.lwu (index d) (index r) (off.signExtend 64))
  | _ => Op.base <$> hmacInstruction decoded

/-- A routine of the linked image: its offset from `ssz_encode_value` and bytes. -/
structure Routine where
  name : String
  offset : Nat
  image : Array UInt8

def Routine.read (r : Routine) (idx : Nat) : BitVec 8 := r.image[idx]!.toBitVec

/-- Sail decodes the routine's bytes at `off` to `op`, keeps the machine state,
and the decoded width is the width of `op`. -/
def SszDecodeAt (r : Routine) (s : RegisterMachine) (off : Nat) (op : Op) : Prop :=
  ∃ (bytes : Nat) (ast : instruction),
    decodeResult s r.read off r.image.size = some (bytes, .ok ast s) ∧
    sszInstruction (bytes, ast) = some op ∧ op.width = bytes

theorem run_decode_register (word : BitVec 5) (s : RegisterMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem run_decode_mul_op (word : BitVec 3) (s : RegisterMachine) :
    (encdec_mul_op_backwards word).run s =
      if word = 0#3 then .ok ⟨.Low, .Signed, .Signed⟩ s
      else if word = 1#3 then .ok ⟨.High, .Signed, .Signed⟩ s
      else if word = 2#3 then .ok ⟨.High, .Signed, .Unsigned⟩ s
      else if word = 3#3 then .ok ⟨.High, .Unsigned, .Unsigned⟩ s
      else .error (.Assertion "Pattern match failure at unknown location") s := by
  obtain ⟨⟨n, hn⟩⟩ := word
  interval_cases n <;> rfl

theorem run_currentlyEnabled_pause (s : RegisterMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

/-- Check one generated 16-bit certificate against the pinned decoder. -/
macro "ssz_decode16 " word:term:max " in " s:term:max &" under " profile:term:max : tactic =>
  `(tactic|
    (refine ⟨2, ?_⟩
     change ∃ (ast : LeanRV64D.instruction),
       some (2, (encdec_compressed_backwards $word).run $s) = some (2, .ok ast $s) ∧ _
     unfold encdec_compressed_backwards
     simp (config := {decide := true}) [run_map,
       run_andM_pure, run_orM_pure, run_andM, run_orM, run_decode_register,
       decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
       Sail.BitVec.extractLsb, BitVec.extractLsb,
       run_currentlyEnabled_zca $s ($profile).misa] <;> first
       | decide +kernel
       | exact ⟨_, rfl, by decide +kernel, rfl⟩))

/-- Check one generated 32-bit certificate against the pinned decoder. -/
macro "ssz_decode32 " word:term:max " in " s:term:max &" under " profile:term:max : tactic =>
  `(tactic|
    (refine ⟨4, ?_⟩
     change ∃ (ast : LeanRV64D.instruction),
       some (4, (encdec_backwards $word).run $s) = some (4, .ok ast $s) ∧ _
     unfold encdec_backwards
     simp (config := {decide := true}) [run_map,
       run_andM_pure, run_orM_pure, run_andM, run_orM, run_decode_register,
       decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
       Sail.BitVec.extractLsb, BitVec.extractLsb,
       encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards, run_decode_mul_op, Ssz.RISCV64.run_currentlyEnabled_pause,
       run_currentlyEnabled_zicfilp $s ($profile).privilege ($profile).security,
       run_currentlyEnabled_mul $s ($profile).misa, run_currentlyEnabled_zmmul $s ($profile).misa] <;> first
       | decide +kernel
       | exact ⟨_, rfl, by decide +kernel, rfl⟩))

end Ssz.RISCV64
