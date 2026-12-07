import SszModels.RISCV64.SailDecode
import SszModels.RISCV64.Sail
import Proofs.RISCV64.SailExtensions
import Proofs.HMACSHA256.RISCV64SailProjection

/-! Sail retirement of every asm-ssz instruction.

For each instruction form that only asm-ssz uses, the pinned Sail execution
retires to the symbolic `Op.step`. Together with asm-crypto's checked HMAC
projection theorem this covers every instruction that the Sail decode
certificates list (`ssz_retires`). Retirement is stated for the extended
dispatcher `retireSsz`, which runs `divu` and `remu` and agrees with
asm-crypto's dispatcher on every other instruction. -/

namespace Ssz.RISCV64.SailPort

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Ssz.RISCV64 (Op Alu AluI sszInstruction divuValue remuValue)

/-- Single-instruction correspondence under the extended dispatcher. -/
def RetiresToSsz (m : Machine) (bytes : Nat) (i : instruction) (expected : CPU) : Prop :=
  ∃ after, (retireSsz bytes i).run m = .ok true after ∧
    StateAgrees after expected ∧ SystemRegistersAgree m after

theorem RetiresTo.ssz {m : Machine} {bytes : Nat} {i : instruction} {expected : CPU}
    (h : RetiresTo m bytes i expected) : RetiresToSsz m bytes i expected := by
  obtain ⟨after, ran, view, system⟩ := h
  exact ⟨after, retireSsz_of_retireScalar ran, view, system⟩

/-! ## Integer register forms -/

def _root_.Ssz.RISCV64.Alu.rop : Alu → rop
  | .sltu => .SLTU
  | .sll => .SLL
  | .srl => .SRL

def _root_.Ssz.RISCV64.AluI.iop : AluI → iop
  | .sltiu => .SLTIU
  | .xori => .XORI

theorem alu_retires (m : Machine) (s : CPU) (view : StateAgrees m s) (k : Alu) (d x y : Reg) :
    RetiresTo m 4 (.Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx d, k.rop))) ((Op.alu k d x y).step s) := by
  cases k
  · exact retireGpr_to m s view 4 _ d _ (run_RTYPE _ s (view.regs.next _) d x y .SLTU)
  · exact retireGpr_to m s view 4 _ d _ (run_RTYPE _ s (view.regs.next _) d x y .SLL)
  · exact retireGpr_to m s view 4 _ d _ (run_RTYPE _ s (view.regs.next _) d x y .SRL)

theorem alui_retires (m : Machine) (s : CPU) (view : StateAgrees m s) (k : AluI) (d x : Reg)
    (imm : BitVec 12) :
    RetiresTo m 4 (.Make_instruction_I (.ITYPE (imm, .Regidx x, .Regidx d, k.iop)))
      ((Op.alui k d x (imm.signExtend 64)).step s) := by
  cases k
  · exact retireGpr_to m s view 4 _ d _ (run_ITYPE _ s (view.regs.next _) d x imm .SLTIU)
  · exact retireGpr_to m s view 4 _ d _ (run_ITYPE _ s (view.regs.next _) d x imm .XORI)

theorem mul_retires (m : Machine) (s : CPU) (view : StateAgrees m s) (high : Bool) (d x y : Reg) :
    RetiresTo m 4 (.Make_instruction_M (.MUL (.Regidx y, .Regidx x, .Regidx d,
        if high then ⟨.High, .Unsigned, .Unsigned⟩ else ⟨.Low, .Signed, .Signed⟩)))
      ((Op.mul high d x y).step s) :=
  retireGpr_to m s view 4 _ d _ (run_MUL _ s (view.regs.next _) d x y high)

/-! ## Signed branch -/

theorem bge_retires (m : Machine) (s : CPU) (view : StateAgrees m s) (board : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13)
    (aligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    RetiresTo m 4 (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BGE)))
      ((Op.bge x y (imm.signExtend 64)).step s) := by
  let seqPC := (s.advance 4).pc
  let dst := s.pc + imm.signExtend 64
  let next := setNextPC m seqPC
  have hn : RegistersAgree next s := view.regs.next _
  have misa : next.regs.get? .misa = some 0x800000000014112d :=
    (SystemRegistersAgree.setNextPC m seqPC .misa (by decide)).trans board.misa
  have he := run_BTYPE next s hn x y imm .BGE 0x800000000014112d aligned misa (by decide)
  simp only [branchTaken] at he
  by_cases ht : (s.reg y).toInt ≤ (s.reg x).toInt
  · simp only [ht, decide_true, if_true] at he
    refine ⟨setPC (setNextPC next dst) dst, ?_, ?_, ?_⟩
    · exact run_retireScalar m _ s view.regs 4 _ dst he (lookup_setNextPC next dst)
    · have regs := (hn.next dst).setPC dst
      have step : (Op.bge x y (imm.signExtend 64)).step s = { s with pc := dst } := by
        simp [Op.step, ht, dst]
      rw [step]
      exact ⟨regs, view.ram.of_mem_eq rfl⟩
    · exact ((SystemRegistersAgree.setNextPC m seqPC).trans
        (SystemRegistersAgree.setNextPC next dst)).trans (SystemRegistersAgree.setPC _ dst)
  · simp only [ht, decide_false, Bool.false_eq_true, if_false] at he
    refine ⟨setPC next seqPC, ?_, ?_, ?_⟩
    · exact run_retireScalar m _ s view.regs 4 _ seqPC he (lookup_setNextPC m seqPC)
    · have regs := hn.setPC seqPC
      have step : (Op.bge x y (imm.signExtend 64)).step s = s.advance 4 := by
        simp [Op.step, ht]
      rw [step]
      exact ⟨regs, view.ram.of_mem_eq rfl⟩
    · exact (SystemRegistersAgree.setNextPC m seqPC).trans (SystemRegistersAgree.setPC _ seqPC)

/-! ## Zero-extending word load -/

theorem lwu_retires (m : Machine) (s : CPU) (view : StateAgrees m s) (board : ScalarBoard m)
    (dst base : Reg) (imm : BitVec 12)
    (place : DataPlacement (.read (s.reg base + imm.signExtend 64) .word))
    (allowed : s.mem.canRead (s.reg base + imm.signExtend 64) 4 = true) :
    RetiresTo m 4 (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, true, 4)))
      ((Op.lwu dst base (imm.signExtend 64)).step s) := by
  let n := setNextPC m (s.advance 4).pc
  have next : ScalarBoard n := board.of_system (SystemRegistersAgree.setNextPC m _)
  obtain ⟨window, aligned⟩ := place
  have phys := next.physical (access := .Load .Data) window aligned (Or.inl rfl)
  have ord := (next.ordinary window).1
  have effect := execute_LWU_RAM n s base dst imm next.bare (view.regs.next _)
    (view.ram.of_mem_eq rfl) (next.data (w := .word) aligned) phys ord allowed
  exact retireGpr_to m s view 4 _ dst _ effect

/-! ## Unsigned division and remainder (extended dispatcher) -/

theorem run_retireSsz (m m' : Machine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (i : instruction) (target : Addr)
    (hrun : (executeSsz i).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.Retire_Success ()) m')
    (htarget : m'.regs.get? .nextPC = some target) :
    (retireSsz bytes i).run m = .ok true (setPC m' target) := by
  simp only [retireSsz, run_bind, run_get_arch_pc m s h, run_set_next_pc, hrun, run_pure,
    run_tick_pc _ _ htarget]

theorem retireGprSsz_to (m : Machine) (s : CPU) (view : StateAgrees m s)
    (bytes : Nat) (i : instruction) (dst : Reg) (value : Addr)
    (run : (executeSsz i).run (setNextPC m (s.advance bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.advance bytes).pc) dst value)) :
    RetiresToSsz m bytes i ((s.advance bytes).put dst value) := by
  let pc := (s.advance bytes).pc
  let next := setNextPC m pc
  let written := writeGpr next dst value
  have hmem : (setPC written pc).mem = m.mem := by
    change (writeGpr next dst value).mem = m.mem
    rw [writeGpr_mem]
    rfl
  refine ⟨setPC written pc, ?_, ⟨((view.regs.next pc).put dst value).setPC pc,
    view.ram.of_mem_eq hmem⟩, ?_⟩
  · exact run_retireSsz m written s view.regs bytes i pc run (by simp [written, next])
  · exact ((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst value)).trans (SystemRegistersAgree.setPC written pc)

theorem truncate_nat (n : Nat) : to_bits_truncate (l := 64) (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb'_toNat]

theorem truncate_neg_one : to_bits_truncate (l := 64) (-1 : Int) = (-1 : BitVec 64) := by decide

theorem divu_value (a b : BitVec 64) :
    to_bits_truncate (l := 64) (if (Sail.BitVec.toNatInt b == 0) = true then -1
      else (Sail.BitVec.toNatInt a).tdiv (Sail.BitVec.toNatInt b)) = divuValue a b := by
  unfold divuValue
  simp only [Sail.BitVec.toNatInt]
  by_cases hb : b = 0
  · subst hb; simpa using truncate_neg_one
  · have nz : ((b.toNat : Nat) : Int) ≠ 0 := by
      intro h; apply hb; apply BitVec.eq_of_toNat_eq; simpa using h
    simp only [Int.ofNat_eq_natCast, beq_iff_eq, nz, if_false, hb]
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega), ← Int.natCast_ediv, truncate_nat]

theorem remu_value (a b : BitVec 64) :
    to_bits_truncate (l := 64) (if (Sail.BitVec.toNatInt b == 0) = true then Sail.BitVec.toNatInt a
      else (Sail.BitVec.toNatInt a).tmod (Sail.BitVec.toNatInt b)) = remuValue a b := by
  unfold remuValue
  simp only [Sail.BitVec.toNatInt]
  by_cases hb : b = 0
  · subst hb
    change to_bits_truncate (l := 64) (a.toNat : Int) = a
    rw [truncate_nat]
    simp
  · have nz : ((b.toNat : Nat) : Int) ≠ 0 := by
      intro h; apply hb; apply BitVec.eq_of_toNat_eq; simpa using h
    simp only [Int.ofNat_eq_natCast, beq_iff_eq, nz, if_false, hb]
    rw [Int.tmod_eq_emod_of_nonneg (by omega), ← Int.natCast_emod, truncate_nat]

theorem run_DIVU (m : Machine) (s : CPU) (h : RegistersAgree m s) (d x y : Reg) :
    (executeSsz (.Make_instruction_D (.DIV (.Regidx y, .Regidx x, .Regidx d, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d (divuValue (s.reg x) (s.reg y))) := by
  change (execute_DIV (.Regidx y) (.Regidx x) (.Regidx d) true).run m = _
  unfold execute_DIV
  simp only [run_bind, run_pure, run_readGpr _ _ h, if_true, Functions.not, Bool.not_true,
    Bool.false_and, Bool.false_eq_true, if_false, divu_value, run_writeGpr]
  rfl

theorem run_REMU (m : Machine) (s : CPU) (h : RegistersAgree m s) (d x y : Reg) :
    (executeSsz (.Make_instruction_R (.REM (.Regidx y, .Regidx x, .Regidx d, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d (remuValue (s.reg x) (s.reg y))) := by
  change (execute_REM (.Regidx y) (.Regidx x) (.Regidx d) true).run m = _
  unfold execute_REM
  simp only [run_bind, run_pure, run_readGpr _ _ h, if_true, remu_value, run_writeGpr]
  rfl

theorem divu_retires (m : Machine) (s : CPU) (view : StateAgrees m s) (d x y : Reg) :
    RetiresToSsz m 4 (.Make_instruction_D (.DIV (.Regidx y, .Regidx x, .Regidx d, true))) ((Op.divu d x y).step s) :=
  retireGprSsz_to m s view 4 _ d _ (run_DIVU _ s (view.regs.next _) d x y)

theorem remu_retires (m : Machine) (s : CPU) (view : StateAgrees m s) (d x y : Reg) :
    RetiresToSsz m 4 (.Make_instruction_R (.REM (.Regidx y, .Regidx x, .Regidx d, true))) ((Op.remu d x y).step s) :=
  retireGprSsz_to m s view 4 _ d _ (run_REMU _ s (view.regs.next _) d x y)

end Ssz.RISCV64.SailPort
