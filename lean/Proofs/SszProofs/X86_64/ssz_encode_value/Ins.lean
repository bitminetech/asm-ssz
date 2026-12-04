import SszProofs.X86_64.ssz_encode_value.Code

/-! One reducible name per instruction of `ssz_encode_value` (`i<offset>`, decimal offsets) with its
listed check, so that paths can name instructions that `simp` unfolds. Generated from `Code.lean`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64

abbrev i0 : Instr := ⟨X86.Op.push (X86.Size.q) (X86.Operand.reg (X86.GPR.rbx) false), 1⟩
abbrev i1 : Instr := ⟨X86.Op.push (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false), 1⟩
abbrev i2 : Instr := ⟨X86.Op.push (X86.Size.q) (X86.Operand.reg (X86.GPR.r12) false), 2⟩
abbrev i4 : Instr := ⟨X86.Op.push (X86.Size.q) (X86.Operand.reg (X86.GPR.r13) false), 2⟩
abbrev i6 : Instr := ⟨X86.Op.push (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false), 2⟩
abbrev i8 : Instr := ⟨X86.Op.push (X86.Size.q) (X86.Operand.reg (X86.GPR.r15) false), 2⟩
abbrev i10 : Instr := ⟨X86.Op.bin (X86.BinKind.sub) (X86.Size.q) (X86.Operand.reg (X86.GPR.rsp) false) (X86.Operand.imm 0x58#64), 4⟩
abbrev i14 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rbx) false) (X86.Operand.reg (X86.GPR.rdi) false), 3⟩
abbrev i17 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r12) false) (X86.Operand.reg (X86.GPR.rsi) false), 3⟩
abbrev i20 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r13) false) (X86.Operand.reg (X86.GPR.rcx) false), 3⟩
abbrev i23 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false) (X86.Operand.mem { base := some (X86.GPR.rdx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i26 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r15) false) (X86.Operand.mem { base := some (X86.GPR.rdx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
abbrev i30 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rdx), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 4⟩
abbrev i34 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i38 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x20#64}) (X86.Operand.reg (X86.GPR.rcx) false), 5⟩
abbrev i43 : Instr := ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i46 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x13#64, 2⟩
abbrev i48 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x9#64), 4⟩
abbrev i52 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x12d#64, 6⟩
abbrev i58 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r15) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
abbrev i61 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false) (X86.Operand.imm 0x8#64), 4⟩
abbrev i65 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x5a#64), 2⟩
abbrev i67 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x18#64}), 5⟩
abbrev i72 : Instr := ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i75 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x50#64, 2⟩
abbrev i77 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x9#64), 4⟩
abbrev i81 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x110#64, 6⟩
abbrev i87 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x7#64), 4⟩
abbrev i91 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x20#64, 2⟩
abbrev i93 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
abbrev i96 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i100 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
abbrev i104 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i108 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i113 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
abbrev i115 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i118 : Instr := ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
abbrev i120 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x2f1#64), 5⟩
abbrev i125 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 5⟩
abbrev i130 : Instr := ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rbp) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
abbrev i134 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i137 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 5⟩
abbrev i142 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i147 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.r14) false), 5⟩
abbrev i152 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x1d8#64), 5⟩
abbrev i157 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r14), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i160 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.r15) false), 3⟩
abbrev i163 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.r14), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
abbrev i167 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i172 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.reg (X86.GPR.rdx) false), 5⟩
abbrev i177 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x20#64}), 5⟩
abbrev i182 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x9#64), 4⟩
abbrev i186 : Instr := ⟨X86.Op.jcc (X86.Cc.ne) 0x8#64, 2⟩
abbrev i188 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i191 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0xa3#64), 5⟩
abbrev i196 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x4#64), 4⟩
abbrev i200 : Instr := ⟨X86.Op.jcc (X86.Cc.ne) 0x20#64, 2⟩
abbrev i202 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i205 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i209 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
abbrev i213 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i217 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i222 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
abbrev i224 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i227 : Instr := ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
abbrev i229 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x284#64), 5⟩
abbrev i234 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x6#64), 4⟩
abbrev i238 : Instr := ⟨X86.Op.jcc (X86.Cc.ne) 0x66#64, 2⟩
abbrev i240 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i243 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.imm 0x7#64), 4⟩
abbrev i247 : Instr := ⟨X86.Op.shift (X86.ShiftKind.shr) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.ShiftAmt.imm8 0x03#8), 4⟩
abbrev i251 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i255 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
abbrev i259 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i263 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i268 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
abbrev i270 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i273 : Instr := ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
abbrev i275 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
abbrev i280 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i284 : Instr := ⟨X86.Op.bin (X86.BinKind.and) (X86.Size.d) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x7#64), 3⟩
abbrev i287 : Instr := ⟨X86.Op.jcc (X86.Cc.ne) 0x1b#64, 2⟩
abbrev i289 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := none, scale := X86.Scale.s1, disp := 0x1#64}, 4⟩
abbrev i293 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i297 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i302 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x23a#64, 6⟩
abbrev i308 : Instr := ⟨X86.Op.mov (X86.Size.b) (X86.Operand.mem { base := some (X86.GPR.rdi), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.imm 0x1#64), 3⟩
abbrev i311 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x232#64), 5⟩
abbrev i316 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i321 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x227#64, 6⟩
abbrev i327 : Instr := ⟨X86.Op.mov (X86.Size.d) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.imm 0x1#64), 5⟩
abbrev i332 : Instr := ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.d) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.cl), 2⟩
abbrev i334 : Instr := ⟨X86.Op.bin (X86.BinKind.or) (X86.Size.b) (X86.Operand.mem { base := some (X86.GPR.rdi), index := none, scale := X86.Scale.s1, disp := 0xffffffffffffffff#64}) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i337 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x218#64), 5⟩
abbrev i342 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 5⟩
abbrev i347 : Instr := ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rbp) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
abbrev i351 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i354 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x10e#64), 5⟩
abbrev i359 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 5⟩
abbrev i364 : Instr := ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.imm8 0x05#8), 4⟩
abbrev i368 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
abbrev i372 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i375 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 5⟩
abbrev i380 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i385 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i389 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i394 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}) (X86.Operand.imm 0x0#64), 9⟩
abbrev i403 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
abbrev i408 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
abbrev i413 : Instr := ⟨X86.Op.jcc (X86.Cc.ae) 0x55#64, 2⟩
abbrev i415 : Instr := ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.imm8 0x05#8), 4⟩
abbrev i419 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rcx) { base := some (X86.GPR.rbp), index := some (X86.GPR.rax), scale := X86.Scale.s1, disp := 0x0#64}, 5⟩
abbrev i424 : Instr := ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x18#64}) (X86.Operand.imm 0x1#64), 8⟩
abbrev i432 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x7#64, 2⟩
abbrev i434 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.imm 0x4#64), 5⟩
abbrev i439 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x34#64), 2⟩
abbrev i441 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
abbrev i445 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
abbrev i448 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i452 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.r14) false), 5⟩
abbrev i457 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 9⟩
abbrev i466 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i469 : Instr := ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rax) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
abbrev i473 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i476 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i479 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
abbrev i482 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
abbrev i485 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
abbrev i488 : Instr := ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffe13#64), 5⟩
abbrev i493 : Instr := ⟨X86.Op.un (X86.UnKind.inc) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
abbrev i498 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffff9f#64), 2⟩
abbrev i500 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}) (X86.Operand.imm 0x0#64), 9⟩
abbrev i509 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
abbrev i514 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
abbrev i519 : Instr := ⟨X86.Op.jcc (X86.Cc.ae) 0x161#64, 6⟩
abbrev i525 : Instr := ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.imm8 0x05#8), 4⟩
abbrev i529 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rcx) { base := some (X86.GPR.rbp), index := some (X86.GPR.rax), scale := X86.Scale.s1, disp := 0x0#64}, 5⟩
abbrev i534 : Instr := ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x18#64}) (X86.Operand.imm 0x1#64), 8⟩
abbrev i542 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x4e#64, 2⟩
abbrev i544 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i549 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x13#64, 2⟩
abbrev i551 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i555 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}), 5⟩
abbrev i560 : Instr := ⟨X86.Op.bin (X86.BinKind.sub) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i563 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 4⟩
abbrev i567 : Instr := ⟨X86.Op.mov (X86.Size.d) (X86.Operand.mem { base := some (X86.GPR.rdx), index := some (X86.GPR.rsi), scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i570 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
abbrev i574 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
abbrev i577 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i581 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.r14) false), 5⟩
abbrev i586 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 9⟩
abbrev i595 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i598 : Instr := ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rax) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
abbrev i602 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i605 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i608 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
abbrev i611 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
abbrev i614 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
abbrev i617 : Instr := ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffd92#64), 5⟩
abbrev i622 : Instr := ⟨X86.Op.un (X86.UnKind.inc) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
abbrev i627 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffff88#64), 2⟩
abbrev i629 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.rbp), index := none, scale := X86.Scale.s1, disp := 0x18#64}), 4⟩
abbrev i633 : Instr := ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i636 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x73#64, 2⟩
abbrev i638 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.imm 0x2#64), 5⟩
abbrev i643 : Instr := ⟨X86.Op.jcc (X86.Cc.a) 0x28#64, 2⟩
abbrev i645 : Instr := ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rdx) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) none, 6⟩
abbrev i651 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
abbrev i656 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i660 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
abbrev i664 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i668 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i673 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
abbrev i675 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i678 : Instr := ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
abbrev i680 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0xc1#64), 5⟩
abbrev i685 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.imm 0x0#64), 6⟩
abbrev i691 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0xb5#64, 6⟩
abbrev i697 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
abbrev i702 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i706 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i711 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 9⟩
abbrev i720 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rbp) false), 3⟩
abbrev i723 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
abbrev i726 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
abbrev i729 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
abbrev i732 : Instr := ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffd1f#64), 5⟩
abbrev i737 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbp), index := none, scale := X86.Scale.s1, disp := 0x20#64}), 4⟩
abbrev i741 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i746 : Instr := ⟨X86.Op.un (X86.UnKind.dec) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
abbrev i751 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffffbc#64), 2⟩
abbrev i753 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i757 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i762 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
abbrev i767 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rax), index := some (X86.GPR.rcx), scale := X86.Scale.s4, disp := 0x0#64}, 4⟩
abbrev i771 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i775 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}) (X86.Operand.imm 0x0#64), 9⟩
abbrev i784 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
abbrev i789 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
abbrev i794 : Instr := ⟨X86.Op.jcc (X86.Cc.ae) 0x52#64, 2⟩
abbrev i796 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i801 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0xf#64, 2⟩
abbrev i803 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i807 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}), 5⟩
abbrev i812 : Instr := ⟨X86.Op.bin (X86.BinKind.sub) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i815 : Instr := ⟨X86.Op.mov (X86.Size.d) (X86.Operand.mem { base := some (X86.GPR.rdx), index := some (X86.GPR.rax), scale := X86.Scale.s4, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rcx) false), 3⟩
abbrev i818 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
abbrev i823 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i827 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i832 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x1#64), 9⟩
abbrev i841 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rbp) false), 3⟩
abbrev i844 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
abbrev i847 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
abbrev i850 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
abbrev i853 : Instr := ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffca6#64), 5⟩
abbrev i858 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
abbrev i863 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rax), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i866 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.rcx) false), 5⟩
abbrev i871 : Instr := ⟨X86.Op.un (X86.UnKind.inc) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
abbrev i876 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffffa2#64), 2⟩
abbrev i878 : Instr := ⟨X86.Op.bin (X86.BinKind.xor) (X86.Size.d) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 2⟩
abbrev i880 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rsp) false) (X86.Operand.imm 0x58#64), 4⟩
abbrev i884 : Instr := ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r15) false), 2⟩
abbrev i886 : Instr := ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false), 2⟩
abbrev i888 : Instr := ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r13) false), 2⟩
abbrev i890 : Instr := ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r12) false), 2⟩
abbrev i892 : Instr := ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false), 1⟩
abbrev i893 : Instr := ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.rbx) false), 1⟩
abbrev i894 : Instr := ⟨X86.Op.ret, 1⟩

theorem i0_l : listed ev 0 [i0] = true := by decide +kernel
theorem i1_l : listed ev 1 [i1] = true := by decide +kernel
theorem i2_l : listed ev 2 [i2] = true := by decide +kernel
theorem i4_l : listed ev 4 [i4] = true := by decide +kernel
theorem i6_l : listed ev 6 [i6] = true := by decide +kernel
theorem i8_l : listed ev 8 [i8] = true := by decide +kernel
theorem i10_l : listed ev 10 [i10] = true := by decide +kernel
theorem i14_l : listed ev 14 [i14] = true := by decide +kernel
theorem i17_l : listed ev 17 [i17] = true := by decide +kernel
theorem i20_l : listed ev 20 [i20] = true := by decide +kernel
theorem i23_l : listed ev 23 [i23] = true := by decide +kernel
theorem i26_l : listed ev 26 [i26] = true := by decide +kernel
theorem i30_l : listed ev 30 [i30] = true := by decide +kernel
theorem i34_l : listed ev 34 [i34] = true := by decide +kernel
theorem i38_l : listed ev 38 [i38] = true := by decide +kernel
theorem i43_l : listed ev 43 [i43] = true := by decide +kernel
theorem i46_l : listed ev 46 [i46] = true := by decide +kernel
theorem i48_l : listed ev 48 [i48] = true := by decide +kernel
theorem i52_l : listed ev 52 [i52] = true := by decide +kernel
theorem i58_l : listed ev 58 [i58] = true := by decide +kernel
theorem i61_l : listed ev 61 [i61] = true := by decide +kernel
theorem i65_l : listed ev 65 [i65] = true := by decide +kernel
theorem i67_l : listed ev 67 [i67] = true := by decide +kernel
theorem i72_l : listed ev 72 [i72] = true := by decide +kernel
theorem i75_l : listed ev 75 [i75] = true := by decide +kernel
theorem i77_l : listed ev 77 [i77] = true := by decide +kernel
theorem i81_l : listed ev 81 [i81] = true := by decide +kernel
theorem i87_l : listed ev 87 [i87] = true := by decide +kernel
theorem i91_l : listed ev 91 [i91] = true := by decide +kernel
theorem i93_l : listed ev 93 [i93] = true := by decide +kernel
theorem i96_l : listed ev 96 [i96] = true := by decide +kernel
theorem i100_l : listed ev 100 [i100] = true := by decide +kernel
theorem i104_l : listed ev 104 [i104] = true := by decide +kernel
theorem i108_l : listed ev 108 [i108] = true := by decide +kernel
theorem i113_l : listed ev 113 [i113] = true := by decide +kernel
theorem i115_l : listed ev 115 [i115] = true := by decide +kernel
theorem i118_l : listed ev 118 [i118] = true := by decide +kernel
theorem i120_l : listed ev 120 [i120] = true := by decide +kernel
theorem i125_l : listed ev 125 [i125] = true := by decide +kernel
theorem i130_l : listed ev 130 [i130] = true := by decide +kernel
theorem i134_l : listed ev 134 [i134] = true := by decide +kernel
theorem i137_l : listed ev 137 [i137] = true := by decide +kernel
theorem i142_l : listed ev 142 [i142] = true := by decide +kernel
theorem i147_l : listed ev 147 [i147] = true := by decide +kernel
theorem i152_l : listed ev 152 [i152] = true := by decide +kernel
theorem i157_l : listed ev 157 [i157] = true := by decide +kernel
theorem i160_l : listed ev 160 [i160] = true := by decide +kernel
theorem i163_l : listed ev 163 [i163] = true := by decide +kernel
theorem i167_l : listed ev 167 [i167] = true := by decide +kernel
theorem i172_l : listed ev 172 [i172] = true := by decide +kernel
theorem i177_l : listed ev 177 [i177] = true := by decide +kernel
theorem i182_l : listed ev 182 [i182] = true := by decide +kernel
theorem i186_l : listed ev 186 [i186] = true := by decide +kernel
theorem i188_l : listed ev 188 [i188] = true := by decide +kernel
theorem i191_l : listed ev 191 [i191] = true := by decide +kernel
theorem i196_l : listed ev 196 [i196] = true := by decide +kernel
theorem i200_l : listed ev 200 [i200] = true := by decide +kernel
theorem i202_l : listed ev 202 [i202] = true := by decide +kernel
theorem i205_l : listed ev 205 [i205] = true := by decide +kernel
theorem i209_l : listed ev 209 [i209] = true := by decide +kernel
theorem i213_l : listed ev 213 [i213] = true := by decide +kernel
theorem i217_l : listed ev 217 [i217] = true := by decide +kernel
theorem i222_l : listed ev 222 [i222] = true := by decide +kernel
theorem i224_l : listed ev 224 [i224] = true := by decide +kernel
theorem i227_l : listed ev 227 [i227] = true := by decide +kernel
theorem i229_l : listed ev 229 [i229] = true := by decide +kernel
theorem i234_l : listed ev 234 [i234] = true := by decide +kernel
theorem i238_l : listed ev 238 [i238] = true := by decide +kernel
theorem i240_l : listed ev 240 [i240] = true := by decide +kernel
theorem i243_l : listed ev 243 [i243] = true := by decide +kernel
theorem i247_l : listed ev 247 [i247] = true := by decide +kernel
theorem i251_l : listed ev 251 [i251] = true := by decide +kernel
theorem i255_l : listed ev 255 [i255] = true := by decide +kernel
theorem i259_l : listed ev 259 [i259] = true := by decide +kernel
theorem i263_l : listed ev 263 [i263] = true := by decide +kernel
theorem i268_l : listed ev 268 [i268] = true := by decide +kernel
theorem i270_l : listed ev 270 [i270] = true := by decide +kernel
theorem i273_l : listed ev 273 [i273] = true := by decide +kernel
theorem i275_l : listed ev 275 [i275] = true := by decide +kernel
theorem i280_l : listed ev 280 [i280] = true := by decide +kernel
theorem i284_l : listed ev 284 [i284] = true := by decide +kernel
theorem i287_l : listed ev 287 [i287] = true := by decide +kernel
theorem i289_l : listed ev 289 [i289] = true := by decide +kernel
theorem i293_l : listed ev 293 [i293] = true := by decide +kernel
theorem i297_l : listed ev 297 [i297] = true := by decide +kernel
theorem i302_l : listed ev 302 [i302] = true := by decide +kernel
theorem i308_l : listed ev 308 [i308] = true := by decide +kernel
theorem i311_l : listed ev 311 [i311] = true := by decide +kernel
theorem i316_l : listed ev 316 [i316] = true := by decide +kernel
theorem i321_l : listed ev 321 [i321] = true := by decide +kernel
theorem i327_l : listed ev 327 [i327] = true := by decide +kernel
theorem i332_l : listed ev 332 [i332] = true := by decide +kernel
theorem i334_l : listed ev 334 [i334] = true := by decide +kernel
theorem i337_l : listed ev 337 [i337] = true := by decide +kernel
theorem i342_l : listed ev 342 [i342] = true := by decide +kernel
theorem i347_l : listed ev 347 [i347] = true := by decide +kernel
theorem i351_l : listed ev 351 [i351] = true := by decide +kernel
theorem i354_l : listed ev 354 [i354] = true := by decide +kernel
theorem i359_l : listed ev 359 [i359] = true := by decide +kernel
theorem i364_l : listed ev 364 [i364] = true := by decide +kernel
theorem i368_l : listed ev 368 [i368] = true := by decide +kernel
theorem i372_l : listed ev 372 [i372] = true := by decide +kernel
theorem i375_l : listed ev 375 [i375] = true := by decide +kernel
theorem i380_l : listed ev 380 [i380] = true := by decide +kernel
theorem i385_l : listed ev 385 [i385] = true := by decide +kernel
theorem i389_l : listed ev 389 [i389] = true := by decide +kernel
theorem i394_l : listed ev 394 [i394] = true := by decide +kernel
theorem i403_l : listed ev 403 [i403] = true := by decide +kernel
theorem i408_l : listed ev 408 [i408] = true := by decide +kernel
theorem i413_l : listed ev 413 [i413] = true := by decide +kernel
theorem i415_l : listed ev 415 [i415] = true := by decide +kernel
theorem i419_l : listed ev 419 [i419] = true := by decide +kernel
theorem i424_l : listed ev 424 [i424] = true := by decide +kernel
theorem i432_l : listed ev 432 [i432] = true := by decide +kernel
theorem i434_l : listed ev 434 [i434] = true := by decide +kernel
theorem i439_l : listed ev 439 [i439] = true := by decide +kernel
theorem i441_l : listed ev 441 [i441] = true := by decide +kernel
theorem i445_l : listed ev 445 [i445] = true := by decide +kernel
theorem i448_l : listed ev 448 [i448] = true := by decide +kernel
theorem i452_l : listed ev 452 [i452] = true := by decide +kernel
theorem i457_l : listed ev 457 [i457] = true := by decide +kernel
theorem i466_l : listed ev 466 [i466] = true := by decide +kernel
theorem i469_l : listed ev 469 [i469] = true := by decide +kernel
theorem i473_l : listed ev 473 [i473] = true := by decide +kernel
theorem i476_l : listed ev 476 [i476] = true := by decide +kernel
theorem i479_l : listed ev 479 [i479] = true := by decide +kernel
theorem i482_l : listed ev 482 [i482] = true := by decide +kernel
theorem i485_l : listed ev 485 [i485] = true := by decide +kernel
theorem i488_l : listed ev 488 [i488] = true := by decide +kernel
theorem i493_l : listed ev 493 [i493] = true := by decide +kernel
theorem i498_l : listed ev 498 [i498] = true := by decide +kernel
theorem i500_l : listed ev 500 [i500] = true := by decide +kernel
theorem i509_l : listed ev 509 [i509] = true := by decide +kernel
theorem i514_l : listed ev 514 [i514] = true := by decide +kernel
theorem i519_l : listed ev 519 [i519] = true := by decide +kernel
theorem i525_l : listed ev 525 [i525] = true := by decide +kernel
theorem i529_l : listed ev 529 [i529] = true := by decide +kernel
theorem i534_l : listed ev 534 [i534] = true := by decide +kernel
theorem i542_l : listed ev 542 [i542] = true := by decide +kernel
theorem i544_l : listed ev 544 [i544] = true := by decide +kernel
theorem i549_l : listed ev 549 [i549] = true := by decide +kernel
theorem i551_l : listed ev 551 [i551] = true := by decide +kernel
theorem i555_l : listed ev 555 [i555] = true := by decide +kernel
theorem i560_l : listed ev 560 [i560] = true := by decide +kernel
theorem i563_l : listed ev 563 [i563] = true := by decide +kernel
theorem i567_l : listed ev 567 [i567] = true := by decide +kernel
theorem i570_l : listed ev 570 [i570] = true := by decide +kernel
theorem i574_l : listed ev 574 [i574] = true := by decide +kernel
theorem i577_l : listed ev 577 [i577] = true := by decide +kernel
theorem i581_l : listed ev 581 [i581] = true := by decide +kernel
theorem i586_l : listed ev 586 [i586] = true := by decide +kernel
theorem i595_l : listed ev 595 [i595] = true := by decide +kernel
theorem i598_l : listed ev 598 [i598] = true := by decide +kernel
theorem i602_l : listed ev 602 [i602] = true := by decide +kernel
theorem i605_l : listed ev 605 [i605] = true := by decide +kernel
theorem i608_l : listed ev 608 [i608] = true := by decide +kernel
theorem i611_l : listed ev 611 [i611] = true := by decide +kernel
theorem i614_l : listed ev 614 [i614] = true := by decide +kernel
theorem i617_l : listed ev 617 [i617] = true := by decide +kernel
theorem i622_l : listed ev 622 [i622] = true := by decide +kernel
theorem i627_l : listed ev 627 [i627] = true := by decide +kernel
theorem i629_l : listed ev 629 [i629] = true := by decide +kernel
theorem i633_l : listed ev 633 [i633] = true := by decide +kernel
theorem i636_l : listed ev 636 [i636] = true := by decide +kernel
theorem i638_l : listed ev 638 [i638] = true := by decide +kernel
theorem i643_l : listed ev 643 [i643] = true := by decide +kernel
theorem i645_l : listed ev 645 [i645] = true := by decide +kernel
theorem i651_l : listed ev 651 [i651] = true := by decide +kernel
theorem i656_l : listed ev 656 [i656] = true := by decide +kernel
theorem i660_l : listed ev 660 [i660] = true := by decide +kernel
theorem i664_l : listed ev 664 [i664] = true := by decide +kernel
theorem i668_l : listed ev 668 [i668] = true := by decide +kernel
theorem i673_l : listed ev 673 [i673] = true := by decide +kernel
theorem i675_l : listed ev 675 [i675] = true := by decide +kernel
theorem i678_l : listed ev 678 [i678] = true := by decide +kernel
theorem i680_l : listed ev 680 [i680] = true := by decide +kernel
theorem i685_l : listed ev 685 [i685] = true := by decide +kernel
theorem i691_l : listed ev 691 [i691] = true := by decide +kernel
theorem i697_l : listed ev 697 [i697] = true := by decide +kernel
theorem i702_l : listed ev 702 [i702] = true := by decide +kernel
theorem i706_l : listed ev 706 [i706] = true := by decide +kernel
theorem i711_l : listed ev 711 [i711] = true := by decide +kernel
theorem i720_l : listed ev 720 [i720] = true := by decide +kernel
theorem i723_l : listed ev 723 [i723] = true := by decide +kernel
theorem i726_l : listed ev 726 [i726] = true := by decide +kernel
theorem i729_l : listed ev 729 [i729] = true := by decide +kernel
theorem i732_l : listed ev 732 [i732] = true := by decide +kernel
theorem i737_l : listed ev 737 [i737] = true := by decide +kernel
theorem i741_l : listed ev 741 [i741] = true := by decide +kernel
theorem i746_l : listed ev 746 [i746] = true := by decide +kernel
theorem i751_l : listed ev 751 [i751] = true := by decide +kernel
theorem i753_l : listed ev 753 [i753] = true := by decide +kernel
theorem i757_l : listed ev 757 [i757] = true := by decide +kernel
theorem i762_l : listed ev 762 [i762] = true := by decide +kernel
theorem i767_l : listed ev 767 [i767] = true := by decide +kernel
theorem i771_l : listed ev 771 [i771] = true := by decide +kernel
theorem i775_l : listed ev 775 [i775] = true := by decide +kernel
theorem i784_l : listed ev 784 [i784] = true := by decide +kernel
theorem i789_l : listed ev 789 [i789] = true := by decide +kernel
theorem i794_l : listed ev 794 [i794] = true := by decide +kernel
theorem i796_l : listed ev 796 [i796] = true := by decide +kernel
theorem i801_l : listed ev 801 [i801] = true := by decide +kernel
theorem i803_l : listed ev 803 [i803] = true := by decide +kernel
theorem i807_l : listed ev 807 [i807] = true := by decide +kernel
theorem i812_l : listed ev 812 [i812] = true := by decide +kernel
theorem i815_l : listed ev 815 [i815] = true := by decide +kernel
theorem i818_l : listed ev 818 [i818] = true := by decide +kernel
theorem i823_l : listed ev 823 [i823] = true := by decide +kernel
theorem i827_l : listed ev 827 [i827] = true := by decide +kernel
theorem i832_l : listed ev 832 [i832] = true := by decide +kernel
theorem i841_l : listed ev 841 [i841] = true := by decide +kernel
theorem i844_l : listed ev 844 [i844] = true := by decide +kernel
theorem i847_l : listed ev 847 [i847] = true := by decide +kernel
theorem i850_l : listed ev 850 [i850] = true := by decide +kernel
theorem i853_l : listed ev 853 [i853] = true := by decide +kernel
theorem i858_l : listed ev 858 [i858] = true := by decide +kernel
theorem i863_l : listed ev 863 [i863] = true := by decide +kernel
theorem i866_l : listed ev 866 [i866] = true := by decide +kernel
theorem i871_l : listed ev 871 [i871] = true := by decide +kernel
theorem i876_l : listed ev 876 [i876] = true := by decide +kernel
theorem i878_l : listed ev 878 [i878] = true := by decide +kernel
theorem i880_l : listed ev 880 [i880] = true := by decide +kernel
theorem i884_l : listed ev 884 [i884] = true := by decide +kernel
theorem i886_l : listed ev 886 [i886] = true := by decide +kernel
theorem i888_l : listed ev 888 [i888] = true := by decide +kernel
theorem i890_l : listed ev 890 [i890] = true := by decide +kernel
theorem i892_l : listed ev 892 [i892] = true := by decide +kernel
theorem i893_l : listed ev 893 [i893] = true := by decide +kernel
theorem i894_l : listed ev 894 [i894] = true := by decide +kernel

end Ssz.X86_64.ssz_encode_value
