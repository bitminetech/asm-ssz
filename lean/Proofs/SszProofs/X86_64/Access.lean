import SszProofs.X86_64.Machine
import SszProofs.X86_64.Step

/-! The data accesses (`accessOf`) of the instruction forms of the frame macros,
the moves, calls and returns. -/
namespace Ssz.X86_64.Machine
open X86 Ssz.X86_64
open Crypto.ARM64.Imported (DataAccess)

variable (s : Cpu) (len : Nat)

theorem accessOf_push (g : GPR) :
    accessOf ⟨.push .q (.reg g), len⟩ s = [⟨true, s.regs.get .rsp - 8, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses]

theorem accessOf_pop (g : GPR) :
    accessOf ⟨.pop .q (.reg g), len⟩ s = [⟨false, s.regs.get .rsp, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses]

theorem accessOf_ret : accessOf ⟨.ret, len⟩ s = [⟨false, s.regs.get .rsp, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses]

theorem accessOf_call (d : Val) : accessOf ⟨.call (.rel d), len⟩ s = [⟨true, s.regs.get .rsp - 8, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, extraAccesses]

theorem accessOf_load (dst base : GPR) (disp : Val) :
    accessOf ⟨.mov .q (.reg dst) (.mem {base := some base, disp := disp}), len⟩ s =
      [⟨false, s.regs.get base + disp, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_store (base src : GPR) (disp : Val) :
    accessOf ⟨.mov .q (.mem {base := some base, disp := disp}) (.reg src), len⟩ s =
      [⟨true, s.regs.get base + disp, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_movReg (dst src : GPR) : accessOf ⟨.mov .q (.reg dst) (.reg src), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_lea (dst : GPR) (ea : Ea) : accessOf ⟨.lea .q dst ea, len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses]

theorem accessOf_binRegImm (k : BinKind) (sz : Size) (g : GPR) (imm : Val) :
    accessOf ⟨.bin k sz (.reg g) (.imm imm), len⟩ s = [] := by
  cases k <;> simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem accessOf_binRegReg (k : BinKind) (sz : Size) (g h : GPR) :
    accessOf ⟨.bin k sz (.reg g) (.reg h), len⟩ s = [] := by
  cases k <;> simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

end Ssz.X86_64.Machine
