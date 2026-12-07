import SszProofs.X86_64.Witness
import SszProofs.X86_64.Frame

/-! The instructions of `ssz_encode_value` as decoded from the image, one listed theorem
per instruction (`l<offset>`, offsets in decimal from the routine start, `0x0` in `.text`).
Labels of asm/core/x86_64/ssz.s (hardened routine; offsets from the routine start). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64

abbrev ev : Routine := encode_value

/-- The instruction at each offset. -/
def ins : Nat → Instr
  | 0 => ⟨X86.Op.push (X86.Size.q) (X86.Operand.reg (X86.GPR.rbx) false), 1⟩
  | 1 => ⟨X86.Op.push (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false), 1⟩
  | 2 => ⟨X86.Op.push (X86.Size.q) (X86.Operand.reg (X86.GPR.r12) false), 2⟩
  | 4 => ⟨X86.Op.push (X86.Size.q) (X86.Operand.reg (X86.GPR.r13) false), 2⟩
  | 6 => ⟨X86.Op.push (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false), 2⟩
  | 8 => ⟨X86.Op.push (X86.Size.q) (X86.Operand.reg (X86.GPR.r15) false), 2⟩
  | 10 => ⟨X86.Op.bin (X86.BinKind.sub) (X86.Size.q) (X86.Operand.reg (X86.GPR.rsp) false) (X86.Operand.imm 0x58#64), 4⟩
  | 14 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rbx) false) (X86.Operand.reg (X86.GPR.rdi) false), 3⟩
  | 17 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r12) false) (X86.Operand.reg (X86.GPR.rsi) false), 3⟩
  | 20 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r13) false) (X86.Operand.reg (X86.GPR.rcx) false), 3⟩
  | 23 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 26 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x48#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 31 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false) (X86.Operand.mem { base := some (X86.GPR.rdx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 34 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r15) false) (X86.Operand.mem { base := some (X86.GPR.rdx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
  | 38 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rdx), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 4⟩
  | 42 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 46 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x20#64}) (X86.Operand.reg (X86.GPR.rcx) false), 5⟩
  | 51 => ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 54 => ⟨X86.Op.jcc (X86.Cc.e) 0x13#64, 2⟩
  | 56 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x9#64), 4⟩
  | 60 => ⟨X86.Op.jcc (X86.Cc.e) 0x12d#64, 6⟩
  | 66 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r15) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
  | 69 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false) (X86.Operand.imm 0x8#64), 4⟩
  | 73 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x5a#64), 2⟩
  | 75 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x18#64}), 5⟩
  | 80 => ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 83 => ⟨X86.Op.jcc (X86.Cc.e) 0x50#64, 2⟩
  | 85 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x9#64), 4⟩
  | 89 => ⟨X86.Op.jcc (X86.Cc.e) 0x110#64, 6⟩
  | 95 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x7#64), 4⟩
  | 99 => ⟨X86.Op.jcc (X86.Cc.e) 0x20#64, 2⟩
  | 101 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
  | 104 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 108 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
  | 112 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 116 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 121 => ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
  | 123 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 126 => ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
  | 128 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x32a#64), 5⟩
  | 133 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 5⟩
  | 138 => ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rbp) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
  | 142 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 145 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 5⟩
  | 150 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 155 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.r14) false), 5⟩
  | 160 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x1fa#64), 5⟩
  | 165 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r14), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 168 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.r15) false), 3⟩
  | 171 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.r14), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
  | 175 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 180 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.reg (X86.GPR.rdx) false), 5⟩
  | 185 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x20#64}), 5⟩
  | 190 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x9#64), 4⟩
  | 194 => ⟨X86.Op.jcc (X86.Cc.ne) 0x8#64, 2⟩
  | 196 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 199 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0xa3#64), 5⟩
  | 204 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x4#64), 4⟩
  | 208 => ⟨X86.Op.jcc (X86.Cc.ne) 0x20#64, 2⟩
  | 210 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 213 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 217 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
  | 221 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 225 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 230 => ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
  | 232 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 235 => ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
  | 237 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x2bd#64), 5⟩
  | 242 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x6#64), 4⟩
  | 246 => ⟨X86.Op.jcc (X86.Cc.ne) 0x66#64, 2⟩
  | 248 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 251 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.imm 0x7#64), 4⟩
  | 255 => ⟨X86.Op.shift (X86.ShiftKind.shr) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.ShiftAmt.imm8 0x03#8), 4⟩
  | 259 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 263 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
  | 267 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 271 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 276 => ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
  | 278 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 281 => ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
  | 283 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
  | 288 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 292 => ⟨X86.Op.bin (X86.BinKind.and) (X86.Size.d) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x7#64), 3⟩
  | 295 => ⟨X86.Op.jcc (X86.Cc.ne) 0x1b#64, 2⟩
  | 297 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := none, scale := X86.Scale.s1, disp := 0x1#64}, 4⟩
  | 301 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 305 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 310 => ⟨X86.Op.jcc (X86.Cc.e) 0x273#64, 6⟩
  | 316 => ⟨X86.Op.mov (X86.Size.b) (X86.Operand.mem { base := some (X86.GPR.rdi), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.imm 0x1#64), 3⟩
  | 319 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x26b#64), 5⟩
  | 324 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 329 => ⟨X86.Op.jcc (X86.Cc.e) 0x260#64, 6⟩
  | 335 => ⟨X86.Op.mov (X86.Size.d) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.imm 0x1#64), 5⟩
  | 340 => ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.d) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.cl), 2⟩
  | 342 => ⟨X86.Op.bin (X86.BinKind.or) (X86.Size.b) (X86.Operand.mem { base := some (X86.GPR.rdi), index := none, scale := X86.Scale.s1, disp := 0xffffffffffffffff#64}) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 345 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x251#64), 5⟩
  | 350 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 5⟩
  | 355 => ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rbp) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
  | 359 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 362 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x130#64), 5⟩
  | 367 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 5⟩
  | 372 => ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.imm8 0x05#8), 4⟩
  | 376 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
  | 380 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 383 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 5⟩
  | 388 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 393 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 397 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 402 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}) (X86.Operand.imm 0x0#64), 9⟩
  | 411 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
  | 416 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
  | 421 => ⟨X86.Op.jcc (X86.Cc.ae) 0x5e#64, 2⟩
  | 423 => ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.imm8 0x05#8), 4⟩
  | 427 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rcx) { base := some (X86.GPR.rbp), index := some (X86.GPR.rax), scale := X86.Scale.s1, disp := 0x0#64}, 5⟩
  | 432 => ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x18#64}) (X86.Operand.imm 0x1#64), 8⟩
  | 440 => ⟨X86.Op.jcc (X86.Cc.e) 0x7#64, 2⟩
  | 442 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.imm 0x4#64), 5⟩
  | 447 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x3d#64), 2⟩
  | 449 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
  | 453 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
  | 456 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 460 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.r14) false), 5⟩
  | 465 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 9⟩
  | 474 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 477 => ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rax) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
  | 481 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 484 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 487 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
  | 490 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
  | 493 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
  | 496 => ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffe0b#64), 5⟩
  | 501 => ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 504 => ⟨X86.Op.jcc (X86.Cc.ne) 0x1ba#64, 6⟩
  | 510 => ⟨X86.Op.un (X86.UnKind.inc) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
  | 515 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffff96#64), 2⟩
  | 517 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}) (X86.Operand.imm 0x0#64), 9⟩
  | 526 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
  | 531 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
  | 536 => ⟨X86.Op.jcc (X86.Cc.ae) 0x191#64, 6⟩
  | 542 => ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.imm8 0x05#8), 4⟩
  | 546 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rcx) { base := some (X86.GPR.rbp), index := some (X86.GPR.rax), scale := X86.Scale.s1, disp := 0x0#64}, 5⟩
  | 551 => ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x18#64}) (X86.Operand.imm 0x1#64), 8⟩
  | 559 => ⟨X86.Op.jcc (X86.Cc.e) 0x64#64, 2⟩
  | 561 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 565 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}), 5⟩
  | 570 => ⟨X86.Op.bin (X86.BinKind.sub) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 573 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 576 => ⟨X86.Op.shift (X86.ShiftKind.shr) (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.ShiftAmt.imm8 0x20#8), 4⟩
  | 580 => ⟨X86.Op.jcc (X86.Cc.ne) 0x169#64, 6⟩
  | 586 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 591 => ⟨X86.Op.jcc (X86.Cc.e) 0x7#64, 2⟩
  | 593 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 4⟩
  | 597 => ⟨X86.Op.mov (X86.Size.d) (X86.Operand.mem { base := some (X86.GPR.rdx), index := some (X86.GPR.rsi), scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 600 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
  | 604 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
  | 607 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 611 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.r14) false), 5⟩
  | 616 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 9⟩
  | 625 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 628 => ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rax) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
  | 632 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 635 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 638 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
  | 641 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
  | 644 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
  | 647 => ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffd74#64), 5⟩
  | 652 => ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 655 => ⟨X86.Op.jcc (X86.Cc.ne) 0x123#64, 6⟩
  | 661 => ⟨X86.Op.un (X86.UnKind.inc) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
  | 666 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffff6f#64), 5⟩
  | 671 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.rbp), index := none, scale := X86.Scale.s1, disp := 0x18#64}), 4⟩
  | 675 => ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 678 => ⟨X86.Op.jcc (X86.Cc.e) 0x7c#64, 2⟩
  | 680 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.imm 0x2#64), 5⟩
  | 685 => ⟨X86.Op.jcc (X86.Cc.a) 0x28#64, 2⟩
  | 687 => ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rdx) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) none, 6⟩
  | 693 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
  | 698 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 702 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
  | 706 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 710 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 715 => ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
  | 717 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 720 => ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
  | 722 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0xd8#64), 5⟩
  | 727 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.imm 0x0#64), 6⟩
  | 733 => ⟨X86.Op.jcc (X86.Cc.e) 0xcc#64, 6⟩
  | 739 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
  | 744 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 748 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 753 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 9⟩
  | 762 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rbp) false), 3⟩
  | 765 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
  | 768 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
  | 771 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
  | 774 => ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffcf5#64), 5⟩
  | 779 => ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 782 => ⟨X86.Op.jcc (X86.Cc.ne) 0xa4#64, 6⟩
  | 788 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbp), index := none, scale := X86.Scale.s1, disp := 0x20#64}), 4⟩
  | 792 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 797 => ⟨X86.Op.un (X86.UnKind.dec) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
  | 802 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffffb3#64), 2⟩
  | 804 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 808 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 813 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
  | 818 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rax), index := some (X86.GPR.rcx), scale := X86.Scale.s4, disp := 0x0#64}, 4⟩
  | 822 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 826 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}) (X86.Operand.imm 0x0#64), 9⟩
  | 835 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
  | 840 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
  | 845 => ⟨X86.Op.jcc (X86.Cc.ae) 0x60#64, 2⟩
  | 847 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 851 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}), 5⟩
  | 856 => ⟨X86.Op.bin (X86.BinKind.sub) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 859 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rcx) false), 3⟩
  | 862 => ⟨X86.Op.shift (X86.ShiftKind.shr) (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.ShiftAmt.imm8 0x20#8), 4⟩
  | 866 => ⟨X86.Op.jcc (X86.Cc.ne) 0x4f#64, 2⟩
  | 868 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 873 => ⟨X86.Op.jcc (X86.Cc.e) 0x3#64, 2⟩
  | 875 => ⟨X86.Op.mov (X86.Size.d) (X86.Operand.mem { base := some (X86.GPR.rdx), index := some (X86.GPR.rax), scale := X86.Scale.s4, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rcx) false), 3⟩
  | 878 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
  | 883 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 887 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 892 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x1#64), 9⟩
  | 901 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rbp) false), 3⟩
  | 904 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
  | 907 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
  | 910 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
  | 913 => ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffc6a#64), 5⟩
  | 918 => ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 921 => ⟨X86.Op.jcc (X86.Cc.ne) 0x1d#64, 2⟩
  | 923 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
  | 928 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rax), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 931 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.rcx) false), 5⟩
  | 936 => ⟨X86.Op.un (X86.UnKind.inc) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
  | 941 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffff94#64), 2⟩
  | 943 => ⟨X86.Op.bin (X86.BinKind.xor) (X86.Size.d) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 2⟩
  | 945 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0xe#64), 2⟩
  | 947 => ⟨X86.Op.mov (X86.Size.d) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.imm 0x1f#64), 5⟩
  | 952 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x48#64}), 5⟩
  | 957 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rcx) false), 4⟩
  | 961 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rsp) false) (X86.Operand.imm 0x58#64), 4⟩
  | 965 => ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r15) false), 2⟩
  | 967 => ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false), 2⟩
  | 969 => ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r13) false), 2⟩
  | 971 => ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r12) false), 2⟩
  | 973 => ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false), 1⟩
  | 974 => ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.rbx) false), 1⟩
  | 975 => ⟨X86.Op.ret, 1⟩
  | _ => ⟨.ret, 1⟩

/-- The instruction starts. -/
def starts : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 31, 34, 38, 42, 46, 51, 54, 56, 60, 66, 69, 73, 75, 80, 83, 85, 89, 95, 99, 101, 104, 108, 112, 116, 121, 123, 126, 128, 133, 138, 142, 145, 150, 155, 160, 165, 168, 171, 175, 180, 185, 190, 194, 196, 199, 204, 208, 210, 213, 217, 221, 225, 230, 232, 235, 237, 242, 246, 248, 251, 255, 259, 263, 267, 271, 276, 278, 281, 283, 288, 292, 295, 297, 301, 305, 310, 316, 319, 324, 329, 335, 340, 342, 345, 350, 355, 359, 362, 367, 372, 376, 380, 383, 388, 393, 397, 402, 411, 416, 421, 423, 427, 432, 440, 442, 447, 449, 453, 456, 460, 465, 474, 477, 481, 484, 487, 490, 493, 496, 501, 504, 510, 515, 517, 526, 531, 536, 542, 546, 551, 559, 561, 565, 570, 573, 576, 580, 586, 591, 593, 597, 600, 604, 607, 611, 616, 625, 628, 632, 635, 638, 641, 644, 647, 652, 655, 661, 666, 671, 675, 678, 680, 685, 687, 693, 698, 702, 706, 710, 715, 717, 720, 722, 727, 733, 739, 744, 748, 753, 762, 765, 768, 771, 774, 779, 782, 788, 792, 797, 802, 804, 808, 813, 818, 822, 826, 835, 840, 845, 847, 851, 856, 859, 862, 866, 868, 873, 875, 878, 883, 887, 892, 901, 904, 907, 910, 913, 918, 921, 923, 928, 931, 936, 941, 943, 945, 947, 952, 957, 961, 965, 967, 969, 971, 973, 974, 975]

theorem l0 : listed ev 0 [ins 0] = true := by decide +kernel
theorem l1 : listed ev 1 [ins 1] = true := by decide +kernel
theorem l2 : listed ev 2 [ins 2] = true := by decide +kernel
theorem l4 : listed ev 4 [ins 4] = true := by decide +kernel
theorem l6 : listed ev 6 [ins 6] = true := by decide +kernel
theorem l8 : listed ev 8 [ins 8] = true := by decide +kernel
theorem l10 : listed ev 10 [ins 10] = true := by decide +kernel
theorem l14 : listed ev 14 [ins 14] = true := by decide +kernel
theorem l17 : listed ev 17 [ins 17] = true := by decide +kernel
theorem l20 : listed ev 20 [ins 20] = true := by decide +kernel
theorem l23 : listed ev 23 [ins 23] = true := by decide +kernel
theorem l26 : listed ev 26 [ins 26] = true := by decide +kernel
theorem l31 : listed ev 31 [ins 31] = true := by decide +kernel
theorem l34 : listed ev 34 [ins 34] = true := by decide +kernel
theorem l38 : listed ev 38 [ins 38] = true := by decide +kernel
theorem l42 : listed ev 42 [ins 42] = true := by decide +kernel
theorem l46 : listed ev 46 [ins 46] = true := by decide +kernel
theorem l51 : listed ev 51 [ins 51] = true := by decide +kernel
theorem l54 : listed ev 54 [ins 54] = true := by decide +kernel
theorem l56 : listed ev 56 [ins 56] = true := by decide +kernel
theorem l60 : listed ev 60 [ins 60] = true := by decide +kernel
theorem l66 : listed ev 66 [ins 66] = true := by decide +kernel
theorem l69 : listed ev 69 [ins 69] = true := by decide +kernel
theorem l73 : listed ev 73 [ins 73] = true := by decide +kernel
theorem l75 : listed ev 75 [ins 75] = true := by decide +kernel
theorem l80 : listed ev 80 [ins 80] = true := by decide +kernel
theorem l83 : listed ev 83 [ins 83] = true := by decide +kernel
theorem l85 : listed ev 85 [ins 85] = true := by decide +kernel
theorem l89 : listed ev 89 [ins 89] = true := by decide +kernel
theorem l95 : listed ev 95 [ins 95] = true := by decide +kernel
theorem l99 : listed ev 99 [ins 99] = true := by decide +kernel
theorem l101 : listed ev 101 [ins 101] = true := by decide +kernel
theorem l104 : listed ev 104 [ins 104] = true := by decide +kernel
theorem l108 : listed ev 108 [ins 108] = true := by decide +kernel
theorem l112 : listed ev 112 [ins 112] = true := by decide +kernel
theorem l116 : listed ev 116 [ins 116] = true := by decide +kernel
theorem l121 : listed ev 121 [ins 121] = true := by decide +kernel
theorem l123 : listed ev 123 [ins 123] = true := by decide +kernel
theorem l126 : listed ev 126 [ins 126] = true := by decide +kernel
theorem l128 : listed ev 128 [ins 128] = true := by decide +kernel
theorem l133 : listed ev 133 [ins 133] = true := by decide +kernel
theorem l138 : listed ev 138 [ins 138] = true := by decide +kernel
theorem l142 : listed ev 142 [ins 142] = true := by decide +kernel
theorem l145 : listed ev 145 [ins 145] = true := by decide +kernel
theorem l150 : listed ev 150 [ins 150] = true := by decide +kernel
theorem l155 : listed ev 155 [ins 155] = true := by decide +kernel
theorem l160 : listed ev 160 [ins 160] = true := by decide +kernel
theorem l165 : listed ev 165 [ins 165] = true := by decide +kernel
theorem l168 : listed ev 168 [ins 168] = true := by decide +kernel
theorem l171 : listed ev 171 [ins 171] = true := by decide +kernel
theorem l175 : listed ev 175 [ins 175] = true := by decide +kernel
theorem l180 : listed ev 180 [ins 180] = true := by decide +kernel
theorem l185 : listed ev 185 [ins 185] = true := by decide +kernel
theorem l190 : listed ev 190 [ins 190] = true := by decide +kernel
theorem l194 : listed ev 194 [ins 194] = true := by decide +kernel
theorem l196 : listed ev 196 [ins 196] = true := by decide +kernel
theorem l199 : listed ev 199 [ins 199] = true := by decide +kernel
theorem l204 : listed ev 204 [ins 204] = true := by decide +kernel
theorem l208 : listed ev 208 [ins 208] = true := by decide +kernel
theorem l210 : listed ev 210 [ins 210] = true := by decide +kernel
theorem l213 : listed ev 213 [ins 213] = true := by decide +kernel
theorem l217 : listed ev 217 [ins 217] = true := by decide +kernel
theorem l221 : listed ev 221 [ins 221] = true := by decide +kernel
theorem l225 : listed ev 225 [ins 225] = true := by decide +kernel
theorem l230 : listed ev 230 [ins 230] = true := by decide +kernel
theorem l232 : listed ev 232 [ins 232] = true := by decide +kernel
theorem l235 : listed ev 235 [ins 235] = true := by decide +kernel
theorem l237 : listed ev 237 [ins 237] = true := by decide +kernel
theorem l242 : listed ev 242 [ins 242] = true := by decide +kernel
theorem l246 : listed ev 246 [ins 246] = true := by decide +kernel
theorem l248 : listed ev 248 [ins 248] = true := by decide +kernel
theorem l251 : listed ev 251 [ins 251] = true := by decide +kernel
theorem l255 : listed ev 255 [ins 255] = true := by decide +kernel
theorem l259 : listed ev 259 [ins 259] = true := by decide +kernel
theorem l263 : listed ev 263 [ins 263] = true := by decide +kernel
theorem l267 : listed ev 267 [ins 267] = true := by decide +kernel
theorem l271 : listed ev 271 [ins 271] = true := by decide +kernel
theorem l276 : listed ev 276 [ins 276] = true := by decide +kernel
theorem l278 : listed ev 278 [ins 278] = true := by decide +kernel
theorem l281 : listed ev 281 [ins 281] = true := by decide +kernel
theorem l283 : listed ev 283 [ins 283] = true := by decide +kernel
theorem l288 : listed ev 288 [ins 288] = true := by decide +kernel
theorem l292 : listed ev 292 [ins 292] = true := by decide +kernel
theorem l295 : listed ev 295 [ins 295] = true := by decide +kernel
theorem l297 : listed ev 297 [ins 297] = true := by decide +kernel
theorem l301 : listed ev 301 [ins 301] = true := by decide +kernel
theorem l305 : listed ev 305 [ins 305] = true := by decide +kernel
theorem l310 : listed ev 310 [ins 310] = true := by decide +kernel
theorem l316 : listed ev 316 [ins 316] = true := by decide +kernel
theorem l319 : listed ev 319 [ins 319] = true := by decide +kernel
theorem l324 : listed ev 324 [ins 324] = true := by decide +kernel
theorem l329 : listed ev 329 [ins 329] = true := by decide +kernel
theorem l335 : listed ev 335 [ins 335] = true := by decide +kernel
theorem l340 : listed ev 340 [ins 340] = true := by decide +kernel
theorem l342 : listed ev 342 [ins 342] = true := by decide +kernel
theorem l345 : listed ev 345 [ins 345] = true := by decide +kernel
theorem l350 : listed ev 350 [ins 350] = true := by decide +kernel
theorem l355 : listed ev 355 [ins 355] = true := by decide +kernel
theorem l359 : listed ev 359 [ins 359] = true := by decide +kernel
theorem l362 : listed ev 362 [ins 362] = true := by decide +kernel
theorem l367 : listed ev 367 [ins 367] = true := by decide +kernel
theorem l372 : listed ev 372 [ins 372] = true := by decide +kernel
theorem l376 : listed ev 376 [ins 376] = true := by decide +kernel
theorem l380 : listed ev 380 [ins 380] = true := by decide +kernel
theorem l383 : listed ev 383 [ins 383] = true := by decide +kernel
theorem l388 : listed ev 388 [ins 388] = true := by decide +kernel
theorem l393 : listed ev 393 [ins 393] = true := by decide +kernel
theorem l397 : listed ev 397 [ins 397] = true := by decide +kernel
theorem l402 : listed ev 402 [ins 402] = true := by decide +kernel
theorem l411 : listed ev 411 [ins 411] = true := by decide +kernel
theorem l416 : listed ev 416 [ins 416] = true := by decide +kernel
theorem l421 : listed ev 421 [ins 421] = true := by decide +kernel
theorem l423 : listed ev 423 [ins 423] = true := by decide +kernel
theorem l427 : listed ev 427 [ins 427] = true := by decide +kernel
theorem l432 : listed ev 432 [ins 432] = true := by decide +kernel
theorem l440 : listed ev 440 [ins 440] = true := by decide +kernel
theorem l442 : listed ev 442 [ins 442] = true := by decide +kernel
theorem l447 : listed ev 447 [ins 447] = true := by decide +kernel
theorem l449 : listed ev 449 [ins 449] = true := by decide +kernel
theorem l453 : listed ev 453 [ins 453] = true := by decide +kernel
theorem l456 : listed ev 456 [ins 456] = true := by decide +kernel
theorem l460 : listed ev 460 [ins 460] = true := by decide +kernel
theorem l465 : listed ev 465 [ins 465] = true := by decide +kernel
theorem l474 : listed ev 474 [ins 474] = true := by decide +kernel
theorem l477 : listed ev 477 [ins 477] = true := by decide +kernel
theorem l481 : listed ev 481 [ins 481] = true := by decide +kernel
theorem l484 : listed ev 484 [ins 484] = true := by decide +kernel
theorem l487 : listed ev 487 [ins 487] = true := by decide +kernel
theorem l490 : listed ev 490 [ins 490] = true := by decide +kernel
theorem l493 : listed ev 493 [ins 493] = true := by decide +kernel
theorem l496 : listed ev 496 [ins 496] = true := by decide +kernel
theorem l501 : listed ev 501 [ins 501] = true := by decide +kernel
theorem l504 : listed ev 504 [ins 504] = true := by decide +kernel
theorem l510 : listed ev 510 [ins 510] = true := by decide +kernel
theorem l515 : listed ev 515 [ins 515] = true := by decide +kernel
theorem l517 : listed ev 517 [ins 517] = true := by decide +kernel
theorem l526 : listed ev 526 [ins 526] = true := by decide +kernel
theorem l531 : listed ev 531 [ins 531] = true := by decide +kernel
theorem l536 : listed ev 536 [ins 536] = true := by decide +kernel
theorem l542 : listed ev 542 [ins 542] = true := by decide +kernel
theorem l546 : listed ev 546 [ins 546] = true := by decide +kernel
theorem l551 : listed ev 551 [ins 551] = true := by decide +kernel
theorem l559 : listed ev 559 [ins 559] = true := by decide +kernel
theorem l561 : listed ev 561 [ins 561] = true := by decide +kernel
theorem l565 : listed ev 565 [ins 565] = true := by decide +kernel
theorem l570 : listed ev 570 [ins 570] = true := by decide +kernel
theorem l573 : listed ev 573 [ins 573] = true := by decide +kernel
theorem l576 : listed ev 576 [ins 576] = true := by decide +kernel
theorem l580 : listed ev 580 [ins 580] = true := by decide +kernel
theorem l586 : listed ev 586 [ins 586] = true := by decide +kernel
theorem l591 : listed ev 591 [ins 591] = true := by decide +kernel
theorem l593 : listed ev 593 [ins 593] = true := by decide +kernel
theorem l597 : listed ev 597 [ins 597] = true := by decide +kernel
theorem l600 : listed ev 600 [ins 600] = true := by decide +kernel
theorem l604 : listed ev 604 [ins 604] = true := by decide +kernel
theorem l607 : listed ev 607 [ins 607] = true := by decide +kernel
theorem l611 : listed ev 611 [ins 611] = true := by decide +kernel
theorem l616 : listed ev 616 [ins 616] = true := by decide +kernel
theorem l625 : listed ev 625 [ins 625] = true := by decide +kernel
theorem l628 : listed ev 628 [ins 628] = true := by decide +kernel
theorem l632 : listed ev 632 [ins 632] = true := by decide +kernel
theorem l635 : listed ev 635 [ins 635] = true := by decide +kernel
theorem l638 : listed ev 638 [ins 638] = true := by decide +kernel
theorem l641 : listed ev 641 [ins 641] = true := by decide +kernel
theorem l644 : listed ev 644 [ins 644] = true := by decide +kernel
theorem l647 : listed ev 647 [ins 647] = true := by decide +kernel
theorem l652 : listed ev 652 [ins 652] = true := by decide +kernel
theorem l655 : listed ev 655 [ins 655] = true := by decide +kernel
theorem l661 : listed ev 661 [ins 661] = true := by decide +kernel
theorem l666 : listed ev 666 [ins 666] = true := by decide +kernel
theorem l671 : listed ev 671 [ins 671] = true := by decide +kernel
theorem l675 : listed ev 675 [ins 675] = true := by decide +kernel
theorem l678 : listed ev 678 [ins 678] = true := by decide +kernel
theorem l680 : listed ev 680 [ins 680] = true := by decide +kernel
theorem l685 : listed ev 685 [ins 685] = true := by decide +kernel
theorem l687 : listed ev 687 [ins 687] = true := by decide +kernel
theorem l693 : listed ev 693 [ins 693] = true := by decide +kernel
theorem l698 : listed ev 698 [ins 698] = true := by decide +kernel
theorem l702 : listed ev 702 [ins 702] = true := by decide +kernel
theorem l706 : listed ev 706 [ins 706] = true := by decide +kernel
theorem l710 : listed ev 710 [ins 710] = true := by decide +kernel
theorem l715 : listed ev 715 [ins 715] = true := by decide +kernel
theorem l717 : listed ev 717 [ins 717] = true := by decide +kernel
theorem l720 : listed ev 720 [ins 720] = true := by decide +kernel
theorem l722 : listed ev 722 [ins 722] = true := by decide +kernel
theorem l727 : listed ev 727 [ins 727] = true := by decide +kernel
theorem l733 : listed ev 733 [ins 733] = true := by decide +kernel
theorem l739 : listed ev 739 [ins 739] = true := by decide +kernel
theorem l744 : listed ev 744 [ins 744] = true := by decide +kernel
theorem l748 : listed ev 748 [ins 748] = true := by decide +kernel
theorem l753 : listed ev 753 [ins 753] = true := by decide +kernel
theorem l762 : listed ev 762 [ins 762] = true := by decide +kernel
theorem l765 : listed ev 765 [ins 765] = true := by decide +kernel
theorem l768 : listed ev 768 [ins 768] = true := by decide +kernel
theorem l771 : listed ev 771 [ins 771] = true := by decide +kernel
theorem l774 : listed ev 774 [ins 774] = true := by decide +kernel
theorem l779 : listed ev 779 [ins 779] = true := by decide +kernel
theorem l782 : listed ev 782 [ins 782] = true := by decide +kernel
theorem l788 : listed ev 788 [ins 788] = true := by decide +kernel
theorem l792 : listed ev 792 [ins 792] = true := by decide +kernel
theorem l797 : listed ev 797 [ins 797] = true := by decide +kernel
theorem l802 : listed ev 802 [ins 802] = true := by decide +kernel
theorem l804 : listed ev 804 [ins 804] = true := by decide +kernel
theorem l808 : listed ev 808 [ins 808] = true := by decide +kernel
theorem l813 : listed ev 813 [ins 813] = true := by decide +kernel
theorem l818 : listed ev 818 [ins 818] = true := by decide +kernel
theorem l822 : listed ev 822 [ins 822] = true := by decide +kernel
theorem l826 : listed ev 826 [ins 826] = true := by decide +kernel
theorem l835 : listed ev 835 [ins 835] = true := by decide +kernel
theorem l840 : listed ev 840 [ins 840] = true := by decide +kernel
theorem l845 : listed ev 845 [ins 845] = true := by decide +kernel
theorem l847 : listed ev 847 [ins 847] = true := by decide +kernel
theorem l851 : listed ev 851 [ins 851] = true := by decide +kernel
theorem l856 : listed ev 856 [ins 856] = true := by decide +kernel
theorem l859 : listed ev 859 [ins 859] = true := by decide +kernel
theorem l862 : listed ev 862 [ins 862] = true := by decide +kernel
theorem l866 : listed ev 866 [ins 866] = true := by decide +kernel
theorem l868 : listed ev 868 [ins 868] = true := by decide +kernel
theorem l873 : listed ev 873 [ins 873] = true := by decide +kernel
theorem l875 : listed ev 875 [ins 875] = true := by decide +kernel
theorem l878 : listed ev 878 [ins 878] = true := by decide +kernel
theorem l883 : listed ev 883 [ins 883] = true := by decide +kernel
theorem l887 : listed ev 887 [ins 887] = true := by decide +kernel
theorem l892 : listed ev 892 [ins 892] = true := by decide +kernel
theorem l901 : listed ev 901 [ins 901] = true := by decide +kernel
theorem l904 : listed ev 904 [ins 904] = true := by decide +kernel
theorem l907 : listed ev 907 [ins 907] = true := by decide +kernel
theorem l910 : listed ev 910 [ins 910] = true := by decide +kernel
theorem l913 : listed ev 913 [ins 913] = true := by decide +kernel
theorem l918 : listed ev 918 [ins 918] = true := by decide +kernel
theorem l921 : listed ev 921 [ins 921] = true := by decide +kernel
theorem l923 : listed ev 923 [ins 923] = true := by decide +kernel
theorem l928 : listed ev 928 [ins 928] = true := by decide +kernel
theorem l931 : listed ev 931 [ins 931] = true := by decide +kernel
theorem l936 : listed ev 936 [ins 936] = true := by decide +kernel
theorem l941 : listed ev 941 [ins 941] = true := by decide +kernel
theorem l943 : listed ev 943 [ins 943] = true := by decide +kernel
theorem l945 : listed ev 945 [ins 945] = true := by decide +kernel
theorem l947 : listed ev 947 [ins 947] = true := by decide +kernel
theorem l952 : listed ev 952 [ins 952] = true := by decide +kernel
theorem l957 : listed ev 957 [ins 957] = true := by decide +kernel
theorem l961 : listed ev 961 [ins 961] = true := by decide +kernel
theorem l965 : listed ev 965 [ins 965] = true := by decide +kernel
theorem l967 : listed ev 967 [ins 967] = true := by decide +kernel
theorem l969 : listed ev 969 [ins 969] = true := by decide +kernel
theorem l971 : listed ev 971 [ins 971] = true := by decide +kernel
theorem l973 : listed ev 973 [ins 973] = true := by decide +kernel
theorem l974 : listed ev 974 [ins 974] = true := by decide +kernel
theorem l975 : listed ev 975 [ins 975] = true := by decide +kernel

theorem member : ev ∈ routines := by simp [routines]

theorem located : ∀ j, j < ev.bytes.size → routineAt (ev.offset + j) = some ev :=
  fun j hj => routineAt_member member j hj

theorem small : ev.offset + ev.bytes.size < 2 ^ 64 := by decide +kernel

theorem size_eq : ev.bytes.size = 976 := by decide +kernel

/-- The address of offset `j` of the routine. -/
def pcAt (link : Link) (j : Nat) : Val := link.base + BitVec.ofNat 64 (ev.offset + j)

/-- One listed instruction. -/
theorem one_run (link : Link) (j : Nat) (i : Instr) (ok : listed ev j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem) :
    Run link s [(s.rip, i)] (X86.step i s) := by
  simp only [listed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨⟨dec, plain⟩, pos⟩, fits⟩, -⟩ := ok
  exact Run.local live text ev member j pc (by have := small; omega) (located j (by omega))
    (by rw [instrAt_plain link ev j plain]; exact dec) fits (.nil _)

/-- A listed instruction is what the linked machine fetches. -/
theorem fetch_listed (link : Link) (j : Nat) (i : Instr) (ok : listed ev j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem) :
    fetchLinked link s = some i := by
  cases one_run link j i ok s pc live text with
  | step _ fetched _ => exact fetched

theorem pc_jump (link : Link) (j len t : Nat) (d : Val)
    (h : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + t)) :
    pcAt link j + BitVec.ofNat 64 len + d = pcAt link t := by
  unfold pcAt; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 _), h]

theorem pc_next (link : Link) (j len : Nat) : pcAt link j + BitVec.ofNat 64 len = pcAt link (j + len) := by
  unfold pcAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem pc_canonical (link : Link) (valid : link.Valid) (t : Nat) (ht : t < 976) :
    canonical (pcAt link t) = true :=
  valid.canonicalText _ (by have := routines_end ev member; rw [size_eq] at this; omega)

/-- The four `call` sites (offsets 496, 647, 774, 913) reach the routine's start. -/
theorem call_target (link : Link) (j : Nat) (d : Val)
    (h : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 5 + d = BitVec.ofNat 64 (ev.offset + 0)) :
    pcAt link j + BitVec.ofNat 64 5 + d = pcAt link 0 := pc_jump link j 5 0 d h

end Ssz.X86_64.ssz_encode_value
