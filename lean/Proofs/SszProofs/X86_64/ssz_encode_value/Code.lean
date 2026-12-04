import SszProofs.X86_64.Witness
import SszProofs.X86_64.Frame

/-! The instructions of `ssz_encode_value` as decoded from the image, one listed theorem
per instruction (`l<offset>`, offsets in decimal from the routine start, `0x0` in `.text`).
Labels of asm/core/x86_64/ssz.s: 10 at 0x43, 20 at 0x7d, 30 at 0x9d, 31 at 0xc4, 32 at 0xea,
34 at 0x13c, 33 at 0x156, 40 at 0x167, 41 at 0x193, 42 at 0x1b9, 43 at 0x1ed, 45 at 0x1f4,
46 at 0x1fd, 47 at 0x23a, 48 at 0x26e, 60 at 0x275, 65 at 0x2ad, 70 at 0x2f1, 71 at 0x310,
72 at 0x332, 90 at 0x36e. -/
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
  | 23 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false) (X86.Operand.mem { base := some (X86.GPR.rdx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 26 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r15) false) (X86.Operand.mem { base := some (X86.GPR.rdx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
  | 30 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rdx), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 4⟩
  | 34 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 38 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x20#64}) (X86.Operand.reg (X86.GPR.rcx) false), 5⟩
  | 43 => ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 46 => ⟨X86.Op.jcc (X86.Cc.e) 0x13#64, 2⟩
  | 48 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x9#64), 4⟩
  | 52 => ⟨X86.Op.jcc (X86.Cc.e) 0x12d#64, 6⟩
  | 58 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r15) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
  | 61 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false) (X86.Operand.imm 0x8#64), 4⟩
  | 65 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x5a#64), 2⟩
  | 67 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x18#64}), 5⟩
  | 72 => ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 75 => ⟨X86.Op.jcc (X86.Cc.e) 0x50#64, 2⟩
  | 77 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x9#64), 4⟩
  | 81 => ⟨X86.Op.jcc (X86.Cc.e) 0x110#64, 6⟩
  | 87 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x7#64), 4⟩
  | 91 => ⟨X86.Op.jcc (X86.Cc.e) 0x20#64, 2⟩
  | 93 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
  | 96 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 100 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
  | 104 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 108 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 113 => ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
  | 115 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 118 => ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
  | 120 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x2f1#64), 5⟩
  | 125 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 5⟩
  | 130 => ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rbp) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
  | 134 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 137 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 5⟩
  | 142 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 147 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.r14) false), 5⟩
  | 152 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x1d8#64), 5⟩
  | 157 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r14), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 160 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.r15) false), 3⟩
  | 163 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.r14), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
  | 167 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 172 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.reg (X86.GPR.rdx) false), 5⟩
  | 177 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x20#64}), 5⟩
  | 182 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x9#64), 4⟩
  | 186 => ⟨X86.Op.jcc (X86.Cc.ne) 0x8#64, 2⟩
  | 188 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 191 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0xa3#64), 5⟩
  | 196 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x4#64), 4⟩
  | 200 => ⟨X86.Op.jcc (X86.Cc.ne) 0x20#64, 2⟩
  | 202 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 205 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 209 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
  | 213 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 217 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 222 => ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
  | 224 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 227 => ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
  | 229 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x284#64), 5⟩
  | 234 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x6#64), 4⟩
  | 238 => ⟨X86.Op.jcc (X86.Cc.ne) 0x66#64, 2⟩
  | 240 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 243 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.imm 0x7#64), 4⟩
  | 247 => ⟨X86.Op.shift (X86.ShiftKind.shr) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.ShiftAmt.imm8 0x03#8), 4⟩
  | 251 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 255 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
  | 259 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 263 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 268 => ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
  | 270 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 273 => ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
  | 275 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
  | 280 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 284 => ⟨X86.Op.bin (X86.BinKind.and) (X86.Size.d) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x7#64), 3⟩
  | 287 => ⟨X86.Op.jcc (X86.Cc.ne) 0x1b#64, 2⟩
  | 289 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := none, scale := X86.Scale.s1, disp := 0x1#64}, 4⟩
  | 293 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 297 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 302 => ⟨X86.Op.jcc (X86.Cc.e) 0x23a#64, 6⟩
  | 308 => ⟨X86.Op.mov (X86.Size.b) (X86.Operand.mem { base := some (X86.GPR.rdi), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.imm 0x1#64), 3⟩
  | 311 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x232#64), 5⟩
  | 316 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 321 => ⟨X86.Op.jcc (X86.Cc.e) 0x227#64, 6⟩
  | 327 => ⟨X86.Op.mov (X86.Size.d) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.imm 0x1#64), 5⟩
  | 332 => ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.d) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.cl), 2⟩
  | 334 => ⟨X86.Op.bin (X86.BinKind.or) (X86.Size.b) (X86.Operand.mem { base := some (X86.GPR.rdi), index := none, scale := X86.Scale.s1, disp := 0xffffffffffffffff#64}) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 337 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x218#64), 5⟩
  | 342 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 5⟩
  | 347 => ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rbp) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
  | 351 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 354 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x10e#64), 5⟩
  | 359 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 5⟩
  | 364 => ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.imm8 0x05#8), 4⟩
  | 368 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
  | 372 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 375 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 5⟩
  | 380 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 385 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 389 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 394 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}) (X86.Operand.imm 0x0#64), 9⟩
  | 403 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
  | 408 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
  | 413 => ⟨X86.Op.jcc (X86.Cc.ae) 0x55#64, 2⟩
  | 415 => ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.imm8 0x05#8), 4⟩
  | 419 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rcx) { base := some (X86.GPR.rbp), index := some (X86.GPR.rax), scale := X86.Scale.s1, disp := 0x0#64}, 5⟩
  | 424 => ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x18#64}) (X86.Operand.imm 0x1#64), 8⟩
  | 432 => ⟨X86.Op.jcc (X86.Cc.e) 0x7#64, 2⟩
  | 434 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.imm 0x4#64), 5⟩
  | 439 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0x34#64), 2⟩
  | 441 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
  | 445 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
  | 448 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 452 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.r14) false), 5⟩
  | 457 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 9⟩
  | 466 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 469 => ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rax) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
  | 473 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 476 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 479 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
  | 482 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
  | 485 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
  | 488 => ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffe13#64), 5⟩
  | 493 => ⟨X86.Op.un (X86.UnKind.inc) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
  | 498 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffff9f#64), 2⟩
  | 500 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}) (X86.Operand.imm 0x0#64), 9⟩
  | 509 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
  | 514 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
  | 519 => ⟨X86.Op.jcc (X86.Cc.ae) 0x161#64, 6⟩
  | 525 => ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.imm8 0x05#8), 4⟩
  | 529 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rcx) { base := some (X86.GPR.rbp), index := some (X86.GPR.rax), scale := X86.Scale.s1, disp := 0x0#64}, 5⟩
  | 534 => ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x18#64}) (X86.Operand.imm 0x1#64), 8⟩
  | 542 => ⟨X86.Op.jcc (X86.Cc.e) 0x4e#64, 2⟩
  | 544 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 549 => ⟨X86.Op.jcc (X86.Cc.e) 0x13#64, 2⟩
  | 551 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 555 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}), 5⟩
  | 560 => ⟨X86.Op.bin (X86.BinKind.sub) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 563 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 4⟩
  | 567 => ⟨X86.Op.mov (X86.Size.d) (X86.Operand.mem { base := some (X86.GPR.rdx), index := some (X86.GPR.rsi), scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 570 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
  | 574 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
  | 577 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 581 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.r14) false), 5⟩
  | 586 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 9⟩
  | 595 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 598 => ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rax) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
  | 602 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 605 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
  | 608 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
  | 611 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
  | 614 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
  | 617 => ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffd92#64), 5⟩
  | 622 => ⟨X86.Op.un (X86.UnKind.inc) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
  | 627 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffff88#64), 2⟩
  | 629 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.rbp), index := none, scale := X86.Scale.s1, disp := 0x18#64}), 4⟩
  | 633 => ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 636 => ⟨X86.Op.jcc (X86.Cc.e) 0x73#64, 2⟩
  | 638 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.imm 0x2#64), 5⟩
  | 643 => ⟨X86.Op.jcc (X86.Cc.a) 0x28#64, 2⟩
  | 645 => ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rdx) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) none, 6⟩
  | 651 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
  | 656 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 660 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
  | 664 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 668 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 673 => ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
  | 675 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 678 => ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
  | 680 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0xc1#64), 5⟩
  | 685 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.imm 0x0#64), 6⟩
  | 691 => ⟨X86.Op.jcc (X86.Cc.e) 0xb5#64, 6⟩
  | 697 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
  | 702 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 706 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 711 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 9⟩
  | 720 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rbp) false), 3⟩
  | 723 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
  | 726 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
  | 729 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
  | 732 => ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffd1f#64), 5⟩
  | 737 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbp), index := none, scale := X86.Scale.s1, disp := 0x20#64}), 4⟩
  | 741 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 746 => ⟨X86.Op.un (X86.UnKind.dec) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
  | 751 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffffbc#64), 2⟩
  | 753 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 757 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 762 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
  | 767 => ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rax), index := some (X86.GPR.rcx), scale := X86.Scale.s4, disp := 0x0#64}, 4⟩
  | 771 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 775 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}) (X86.Operand.imm 0x0#64), 9⟩
  | 784 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
  | 789 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
  | 794 => ⟨X86.Op.jcc (X86.Cc.ae) 0x52#64, 2⟩
  | 796 => ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
  | 801 => ⟨X86.Op.jcc (X86.Cc.e) 0xf#64, 2⟩
  | 803 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
  | 807 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}), 5⟩
  | 812 => ⟨X86.Op.bin (X86.BinKind.sub) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
  | 815 => ⟨X86.Op.mov (X86.Size.d) (X86.Operand.mem { base := some (X86.GPR.rdx), index := some (X86.GPR.rax), scale := X86.Scale.s4, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rcx) false), 3⟩
  | 818 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
  | 823 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
  | 827 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
  | 832 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x1#64), 9⟩
  | 841 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rbp) false), 3⟩
  | 844 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
  | 847 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
  | 850 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
  | 853 => ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffca6#64), 5⟩
  | 858 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
  | 863 => ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rax), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
  | 866 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.rcx) false), 5⟩
  | 871 => ⟨X86.Op.un (X86.UnKind.inc) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
  | 876 => ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffffa2#64), 2⟩
  | 878 => ⟨X86.Op.bin (X86.BinKind.xor) (X86.Size.d) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 2⟩
  | 880 => ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rsp) false) (X86.Operand.imm 0x58#64), 4⟩
  | 884 => ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r15) false), 2⟩
  | 886 => ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false), 2⟩
  | 888 => ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r13) false), 2⟩
  | 890 => ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r12) false), 2⟩
  | 892 => ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false), 1⟩
  | 893 => ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.rbx) false), 1⟩
  | 894 => ⟨X86.Op.ret, 1⟩
  | _ => ⟨.ret, 1⟩

/-- The instruction starts. -/
def starts : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 30, 34, 38, 43, 46, 48, 52, 58, 61, 65, 67, 72, 75, 77, 81, 87, 91, 93, 96, 100, 104, 108, 113, 115, 118, 120, 125, 130, 134, 137, 142, 147, 152, 157, 160, 163, 167, 172, 177, 182, 186, 188, 191, 196, 200, 202, 205, 209, 213, 217, 222, 224, 227, 229, 234, 238, 240, 243, 247, 251, 255, 259, 263, 268, 270, 273, 275, 280, 284, 287, 289, 293, 297, 302, 308, 311, 316, 321, 327, 332, 334, 337, 342, 347, 351, 354, 359, 364, 368, 372, 375, 380, 385, 389, 394, 403, 408, 413, 415, 419, 424, 432, 434, 439, 441, 445, 448, 452, 457, 466, 469, 473, 476, 479, 482, 485, 488, 493, 498, 500, 509, 514, 519, 525, 529, 534, 542, 544, 549, 551, 555, 560, 563, 567, 570, 574, 577, 581, 586, 595, 598, 602, 605, 608, 611, 614, 617, 622, 627, 629, 633, 636, 638, 643, 645, 651, 656, 660, 664, 668, 673, 675, 678, 680, 685, 691, 697, 702, 706, 711, 720, 723, 726, 729, 732, 737, 741, 746, 751, 753, 757, 762, 767, 771, 775, 784, 789, 794, 796, 801, 803, 807, 812, 815, 818, 823, 827, 832, 841, 844, 847, 850, 853, 858, 863, 866, 871, 876, 878, 880, 884, 886, 888, 890, 892, 893, 894]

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
theorem l30 : listed ev 30 [ins 30] = true := by decide +kernel
theorem l34 : listed ev 34 [ins 34] = true := by decide +kernel
theorem l38 : listed ev 38 [ins 38] = true := by decide +kernel
theorem l43 : listed ev 43 [ins 43] = true := by decide +kernel
theorem l46 : listed ev 46 [ins 46] = true := by decide +kernel
theorem l48 : listed ev 48 [ins 48] = true := by decide +kernel
theorem l52 : listed ev 52 [ins 52] = true := by decide +kernel
theorem l58 : listed ev 58 [ins 58] = true := by decide +kernel
theorem l61 : listed ev 61 [ins 61] = true := by decide +kernel
theorem l65 : listed ev 65 [ins 65] = true := by decide +kernel
theorem l67 : listed ev 67 [ins 67] = true := by decide +kernel
theorem l72 : listed ev 72 [ins 72] = true := by decide +kernel
theorem l75 : listed ev 75 [ins 75] = true := by decide +kernel
theorem l77 : listed ev 77 [ins 77] = true := by decide +kernel
theorem l81 : listed ev 81 [ins 81] = true := by decide +kernel
theorem l87 : listed ev 87 [ins 87] = true := by decide +kernel
theorem l91 : listed ev 91 [ins 91] = true := by decide +kernel
theorem l93 : listed ev 93 [ins 93] = true := by decide +kernel
theorem l96 : listed ev 96 [ins 96] = true := by decide +kernel
theorem l100 : listed ev 100 [ins 100] = true := by decide +kernel
theorem l104 : listed ev 104 [ins 104] = true := by decide +kernel
theorem l108 : listed ev 108 [ins 108] = true := by decide +kernel
theorem l113 : listed ev 113 [ins 113] = true := by decide +kernel
theorem l115 : listed ev 115 [ins 115] = true := by decide +kernel
theorem l118 : listed ev 118 [ins 118] = true := by decide +kernel
theorem l120 : listed ev 120 [ins 120] = true := by decide +kernel
theorem l125 : listed ev 125 [ins 125] = true := by decide +kernel
theorem l130 : listed ev 130 [ins 130] = true := by decide +kernel
theorem l134 : listed ev 134 [ins 134] = true := by decide +kernel
theorem l137 : listed ev 137 [ins 137] = true := by decide +kernel
theorem l142 : listed ev 142 [ins 142] = true := by decide +kernel
theorem l147 : listed ev 147 [ins 147] = true := by decide +kernel
theorem l152 : listed ev 152 [ins 152] = true := by decide +kernel
theorem l157 : listed ev 157 [ins 157] = true := by decide +kernel
theorem l160 : listed ev 160 [ins 160] = true := by decide +kernel
theorem l163 : listed ev 163 [ins 163] = true := by decide +kernel
theorem l167 : listed ev 167 [ins 167] = true := by decide +kernel
theorem l172 : listed ev 172 [ins 172] = true := by decide +kernel
theorem l177 : listed ev 177 [ins 177] = true := by decide +kernel
theorem l182 : listed ev 182 [ins 182] = true := by decide +kernel
theorem l186 : listed ev 186 [ins 186] = true := by decide +kernel
theorem l188 : listed ev 188 [ins 188] = true := by decide +kernel
theorem l191 : listed ev 191 [ins 191] = true := by decide +kernel
theorem l196 : listed ev 196 [ins 196] = true := by decide +kernel
theorem l200 : listed ev 200 [ins 200] = true := by decide +kernel
theorem l202 : listed ev 202 [ins 202] = true := by decide +kernel
theorem l205 : listed ev 205 [ins 205] = true := by decide +kernel
theorem l209 : listed ev 209 [ins 209] = true := by decide +kernel
theorem l213 : listed ev 213 [ins 213] = true := by decide +kernel
theorem l217 : listed ev 217 [ins 217] = true := by decide +kernel
theorem l222 : listed ev 222 [ins 222] = true := by decide +kernel
theorem l224 : listed ev 224 [ins 224] = true := by decide +kernel
theorem l227 : listed ev 227 [ins 227] = true := by decide +kernel
theorem l229 : listed ev 229 [ins 229] = true := by decide +kernel
theorem l234 : listed ev 234 [ins 234] = true := by decide +kernel
theorem l238 : listed ev 238 [ins 238] = true := by decide +kernel
theorem l240 : listed ev 240 [ins 240] = true := by decide +kernel
theorem l243 : listed ev 243 [ins 243] = true := by decide +kernel
theorem l247 : listed ev 247 [ins 247] = true := by decide +kernel
theorem l251 : listed ev 251 [ins 251] = true := by decide +kernel
theorem l255 : listed ev 255 [ins 255] = true := by decide +kernel
theorem l259 : listed ev 259 [ins 259] = true := by decide +kernel
theorem l263 : listed ev 263 [ins 263] = true := by decide +kernel
theorem l268 : listed ev 268 [ins 268] = true := by decide +kernel
theorem l270 : listed ev 270 [ins 270] = true := by decide +kernel
theorem l273 : listed ev 273 [ins 273] = true := by decide +kernel
theorem l275 : listed ev 275 [ins 275] = true := by decide +kernel
theorem l280 : listed ev 280 [ins 280] = true := by decide +kernel
theorem l284 : listed ev 284 [ins 284] = true := by decide +kernel
theorem l287 : listed ev 287 [ins 287] = true := by decide +kernel
theorem l289 : listed ev 289 [ins 289] = true := by decide +kernel
theorem l293 : listed ev 293 [ins 293] = true := by decide +kernel
theorem l297 : listed ev 297 [ins 297] = true := by decide +kernel
theorem l302 : listed ev 302 [ins 302] = true := by decide +kernel
theorem l308 : listed ev 308 [ins 308] = true := by decide +kernel
theorem l311 : listed ev 311 [ins 311] = true := by decide +kernel
theorem l316 : listed ev 316 [ins 316] = true := by decide +kernel
theorem l321 : listed ev 321 [ins 321] = true := by decide +kernel
theorem l327 : listed ev 327 [ins 327] = true := by decide +kernel
theorem l332 : listed ev 332 [ins 332] = true := by decide +kernel
theorem l334 : listed ev 334 [ins 334] = true := by decide +kernel
theorem l337 : listed ev 337 [ins 337] = true := by decide +kernel
theorem l342 : listed ev 342 [ins 342] = true := by decide +kernel
theorem l347 : listed ev 347 [ins 347] = true := by decide +kernel
theorem l351 : listed ev 351 [ins 351] = true := by decide +kernel
theorem l354 : listed ev 354 [ins 354] = true := by decide +kernel
theorem l359 : listed ev 359 [ins 359] = true := by decide +kernel
theorem l364 : listed ev 364 [ins 364] = true := by decide +kernel
theorem l368 : listed ev 368 [ins 368] = true := by decide +kernel
theorem l372 : listed ev 372 [ins 372] = true := by decide +kernel
theorem l375 : listed ev 375 [ins 375] = true := by decide +kernel
theorem l380 : listed ev 380 [ins 380] = true := by decide +kernel
theorem l385 : listed ev 385 [ins 385] = true := by decide +kernel
theorem l389 : listed ev 389 [ins 389] = true := by decide +kernel
theorem l394 : listed ev 394 [ins 394] = true := by decide +kernel
theorem l403 : listed ev 403 [ins 403] = true := by decide +kernel
theorem l408 : listed ev 408 [ins 408] = true := by decide +kernel
theorem l413 : listed ev 413 [ins 413] = true := by decide +kernel
theorem l415 : listed ev 415 [ins 415] = true := by decide +kernel
theorem l419 : listed ev 419 [ins 419] = true := by decide +kernel
theorem l424 : listed ev 424 [ins 424] = true := by decide +kernel
theorem l432 : listed ev 432 [ins 432] = true := by decide +kernel
theorem l434 : listed ev 434 [ins 434] = true := by decide +kernel
theorem l439 : listed ev 439 [ins 439] = true := by decide +kernel
theorem l441 : listed ev 441 [ins 441] = true := by decide +kernel
theorem l445 : listed ev 445 [ins 445] = true := by decide +kernel
theorem l448 : listed ev 448 [ins 448] = true := by decide +kernel
theorem l452 : listed ev 452 [ins 452] = true := by decide +kernel
theorem l457 : listed ev 457 [ins 457] = true := by decide +kernel
theorem l466 : listed ev 466 [ins 466] = true := by decide +kernel
theorem l469 : listed ev 469 [ins 469] = true := by decide +kernel
theorem l473 : listed ev 473 [ins 473] = true := by decide +kernel
theorem l476 : listed ev 476 [ins 476] = true := by decide +kernel
theorem l479 : listed ev 479 [ins 479] = true := by decide +kernel
theorem l482 : listed ev 482 [ins 482] = true := by decide +kernel
theorem l485 : listed ev 485 [ins 485] = true := by decide +kernel
theorem l488 : listed ev 488 [ins 488] = true := by decide +kernel
theorem l493 : listed ev 493 [ins 493] = true := by decide +kernel
theorem l498 : listed ev 498 [ins 498] = true := by decide +kernel
theorem l500 : listed ev 500 [ins 500] = true := by decide +kernel
theorem l509 : listed ev 509 [ins 509] = true := by decide +kernel
theorem l514 : listed ev 514 [ins 514] = true := by decide +kernel
theorem l519 : listed ev 519 [ins 519] = true := by decide +kernel
theorem l525 : listed ev 525 [ins 525] = true := by decide +kernel
theorem l529 : listed ev 529 [ins 529] = true := by decide +kernel
theorem l534 : listed ev 534 [ins 534] = true := by decide +kernel
theorem l542 : listed ev 542 [ins 542] = true := by decide +kernel
theorem l544 : listed ev 544 [ins 544] = true := by decide +kernel
theorem l549 : listed ev 549 [ins 549] = true := by decide +kernel
theorem l551 : listed ev 551 [ins 551] = true := by decide +kernel
theorem l555 : listed ev 555 [ins 555] = true := by decide +kernel
theorem l560 : listed ev 560 [ins 560] = true := by decide +kernel
theorem l563 : listed ev 563 [ins 563] = true := by decide +kernel
theorem l567 : listed ev 567 [ins 567] = true := by decide +kernel
theorem l570 : listed ev 570 [ins 570] = true := by decide +kernel
theorem l574 : listed ev 574 [ins 574] = true := by decide +kernel
theorem l577 : listed ev 577 [ins 577] = true := by decide +kernel
theorem l581 : listed ev 581 [ins 581] = true := by decide +kernel
theorem l586 : listed ev 586 [ins 586] = true := by decide +kernel
theorem l595 : listed ev 595 [ins 595] = true := by decide +kernel
theorem l598 : listed ev 598 [ins 598] = true := by decide +kernel
theorem l602 : listed ev 602 [ins 602] = true := by decide +kernel
theorem l605 : listed ev 605 [ins 605] = true := by decide +kernel
theorem l608 : listed ev 608 [ins 608] = true := by decide +kernel
theorem l611 : listed ev 611 [ins 611] = true := by decide +kernel
theorem l614 : listed ev 614 [ins 614] = true := by decide +kernel
theorem l617 : listed ev 617 [ins 617] = true := by decide +kernel
theorem l622 : listed ev 622 [ins 622] = true := by decide +kernel
theorem l627 : listed ev 627 [ins 627] = true := by decide +kernel
theorem l629 : listed ev 629 [ins 629] = true := by decide +kernel
theorem l633 : listed ev 633 [ins 633] = true := by decide +kernel
theorem l636 : listed ev 636 [ins 636] = true := by decide +kernel
theorem l638 : listed ev 638 [ins 638] = true := by decide +kernel
theorem l643 : listed ev 643 [ins 643] = true := by decide +kernel
theorem l645 : listed ev 645 [ins 645] = true := by decide +kernel
theorem l651 : listed ev 651 [ins 651] = true := by decide +kernel
theorem l656 : listed ev 656 [ins 656] = true := by decide +kernel
theorem l660 : listed ev 660 [ins 660] = true := by decide +kernel
theorem l664 : listed ev 664 [ins 664] = true := by decide +kernel
theorem l668 : listed ev 668 [ins 668] = true := by decide +kernel
theorem l673 : listed ev 673 [ins 673] = true := by decide +kernel
theorem l675 : listed ev 675 [ins 675] = true := by decide +kernel
theorem l678 : listed ev 678 [ins 678] = true := by decide +kernel
theorem l680 : listed ev 680 [ins 680] = true := by decide +kernel
theorem l685 : listed ev 685 [ins 685] = true := by decide +kernel
theorem l691 : listed ev 691 [ins 691] = true := by decide +kernel
theorem l697 : listed ev 697 [ins 697] = true := by decide +kernel
theorem l702 : listed ev 702 [ins 702] = true := by decide +kernel
theorem l706 : listed ev 706 [ins 706] = true := by decide +kernel
theorem l711 : listed ev 711 [ins 711] = true := by decide +kernel
theorem l720 : listed ev 720 [ins 720] = true := by decide +kernel
theorem l723 : listed ev 723 [ins 723] = true := by decide +kernel
theorem l726 : listed ev 726 [ins 726] = true := by decide +kernel
theorem l729 : listed ev 729 [ins 729] = true := by decide +kernel
theorem l732 : listed ev 732 [ins 732] = true := by decide +kernel
theorem l737 : listed ev 737 [ins 737] = true := by decide +kernel
theorem l741 : listed ev 741 [ins 741] = true := by decide +kernel
theorem l746 : listed ev 746 [ins 746] = true := by decide +kernel
theorem l751 : listed ev 751 [ins 751] = true := by decide +kernel
theorem l753 : listed ev 753 [ins 753] = true := by decide +kernel
theorem l757 : listed ev 757 [ins 757] = true := by decide +kernel
theorem l762 : listed ev 762 [ins 762] = true := by decide +kernel
theorem l767 : listed ev 767 [ins 767] = true := by decide +kernel
theorem l771 : listed ev 771 [ins 771] = true := by decide +kernel
theorem l775 : listed ev 775 [ins 775] = true := by decide +kernel
theorem l784 : listed ev 784 [ins 784] = true := by decide +kernel
theorem l789 : listed ev 789 [ins 789] = true := by decide +kernel
theorem l794 : listed ev 794 [ins 794] = true := by decide +kernel
theorem l796 : listed ev 796 [ins 796] = true := by decide +kernel
theorem l801 : listed ev 801 [ins 801] = true := by decide +kernel
theorem l803 : listed ev 803 [ins 803] = true := by decide +kernel
theorem l807 : listed ev 807 [ins 807] = true := by decide +kernel
theorem l812 : listed ev 812 [ins 812] = true := by decide +kernel
theorem l815 : listed ev 815 [ins 815] = true := by decide +kernel
theorem l818 : listed ev 818 [ins 818] = true := by decide +kernel
theorem l823 : listed ev 823 [ins 823] = true := by decide +kernel
theorem l827 : listed ev 827 [ins 827] = true := by decide +kernel
theorem l832 : listed ev 832 [ins 832] = true := by decide +kernel
theorem l841 : listed ev 841 [ins 841] = true := by decide +kernel
theorem l844 : listed ev 844 [ins 844] = true := by decide +kernel
theorem l847 : listed ev 847 [ins 847] = true := by decide +kernel
theorem l850 : listed ev 850 [ins 850] = true := by decide +kernel
theorem l853 : listed ev 853 [ins 853] = true := by decide +kernel
theorem l858 : listed ev 858 [ins 858] = true := by decide +kernel
theorem l863 : listed ev 863 [ins 863] = true := by decide +kernel
theorem l866 : listed ev 866 [ins 866] = true := by decide +kernel
theorem l871 : listed ev 871 [ins 871] = true := by decide +kernel
theorem l876 : listed ev 876 [ins 876] = true := by decide +kernel
theorem l878 : listed ev 878 [ins 878] = true := by decide +kernel
theorem l880 : listed ev 880 [ins 880] = true := by decide +kernel
theorem l884 : listed ev 884 [ins 884] = true := by decide +kernel
theorem l886 : listed ev 886 [ins 886] = true := by decide +kernel
theorem l888 : listed ev 888 [ins 888] = true := by decide +kernel
theorem l890 : listed ev 890 [ins 890] = true := by decide +kernel
theorem l892 : listed ev 892 [ins 892] = true := by decide +kernel
theorem l893 : listed ev 893 [ins 893] = true := by decide +kernel
theorem l894 : listed ev 894 [ins 894] = true := by decide +kernel

theorem member : ev ∈ routines := List.mem_cons_self

theorem located : ∀ j, j < ev.bytes.size → routineAt (ev.offset + j) = some ev :=
  fun j hj => routineAt_member member j hj

theorem small : ev.offset + ev.bytes.size < 2 ^ 64 := by decide +kernel

theorem size_eq : ev.bytes.size = 895 := by decide +kernel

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

theorem pc_canonical (link : Link) (valid : link.Valid) (t : Nat) (ht : t < 895) :
    canonical (pcAt link t) = true :=
  valid.canonicalText _ (by have := routines_end ev member; rw [size_eq] at this; omega)

/-- The four `call` sites (offsets 488, 617, 732, 853) reach the routine's start. -/
theorem call_target (link : Link) (j : Nat) (d : Val)
    (h : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 5 + d = BitVec.ofNat 64 (ev.offset + 0)) :
    pcAt link j + BitVec.ofNat 64 5 + d = pcAt link 0 := pc_jump link j 5 0 d h

end Ssz.X86_64.ssz_encode_value
