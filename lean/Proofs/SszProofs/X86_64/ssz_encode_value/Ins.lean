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
abbrev i23 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i26 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x48#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i31 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false) (X86.Operand.mem { base := some (X86.GPR.rdx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i34 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r15) false) (X86.Operand.mem { base := some (X86.GPR.rdx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
abbrev i38 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rdx), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 4⟩
abbrev i42 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i46 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x20#64}) (X86.Operand.reg (X86.GPR.rcx) false), 5⟩
abbrev i51 : Instr := ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i54 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x13#64, 2⟩
abbrev i56 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x9#64), 4⟩
abbrev i60 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x12d#64, 6⟩
abbrev i66 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r15) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
abbrev i69 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false) (X86.Operand.imm 0x8#64), 4⟩
abbrev i73 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x5a#64), 2⟩
abbrev i75 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x18#64}), 5⟩
abbrev i80 : Instr := ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i83 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x50#64, 2⟩
abbrev i85 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x9#64), 4⟩
abbrev i89 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x110#64, 6⟩
abbrev i95 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x7#64), 4⟩
abbrev i99 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x20#64, 2⟩
abbrev i101 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
abbrev i104 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i108 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
abbrev i112 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i116 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i121 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
abbrev i123 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i126 : Instr := ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
abbrev i128 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x32a#64), 5⟩
abbrev i133 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 5⟩
abbrev i138 : Instr := ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rbp) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
abbrev i142 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i145 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 5⟩
abbrev i150 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i155 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.r14) false), 5⟩
abbrev i160 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x1fa#64), 5⟩
abbrev i165 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r14), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i168 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.r15) false), 3⟩
abbrev i171 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.r14), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
abbrev i175 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i180 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.reg (X86.GPR.rdx) false), 5⟩
abbrev i185 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x20#64}), 5⟩
abbrev i190 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x9#64), 4⟩
abbrev i194 : Instr := ⟨X86.Op.jcc (X86.Cc.ne) 0x8#64, 2⟩
abbrev i196 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i199 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0xa3#64), 5⟩
abbrev i204 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x4#64), 4⟩
abbrev i208 : Instr := ⟨X86.Op.jcc (X86.Cc.ne) 0x20#64, 2⟩
abbrev i210 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i213 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i217 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
abbrev i221 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i225 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i230 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
abbrev i232 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i235 : Instr := ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
abbrev i237 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x2bd#64), 5⟩
abbrev i242 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x6#64), 4⟩
abbrev i246 : Instr := ⟨X86.Op.jcc (X86.Cc.ne) 0x66#64, 2⟩
abbrev i248 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i251 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.imm 0x7#64), 4⟩
abbrev i255 : Instr := ⟨X86.Op.shift (X86.ShiftKind.shr) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.ShiftAmt.imm8 0x03#8), 4⟩
abbrev i259 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i263 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
abbrev i267 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i271 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i276 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
abbrev i278 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i281 : Instr := ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
abbrev i283 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
abbrev i288 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i292 : Instr := ⟨X86.Op.bin (X86.BinKind.and) (X86.Size.d) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.imm 0x7#64), 3⟩
abbrev i295 : Instr := ⟨X86.Op.jcc (X86.Cc.ne) 0x1b#64, 2⟩
abbrev i297 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := none, scale := X86.Scale.s1, disp := 0x1#64}, 4⟩
abbrev i301 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i305 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i310 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x273#64, 6⟩
abbrev i316 : Instr := ⟨X86.Op.mov (X86.Size.b) (X86.Operand.mem { base := some (X86.GPR.rdi), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.imm 0x1#64), 3⟩
abbrev i319 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x26b#64), 5⟩
abbrev i324 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i329 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x260#64, 6⟩
abbrev i335 : Instr := ⟨X86.Op.mov (X86.Size.d) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.imm 0x1#64), 5⟩
abbrev i340 : Instr := ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.d) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.cl), 2⟩
abbrev i342 : Instr := ⟨X86.Op.bin (X86.BinKind.or) (X86.Size.b) (X86.Operand.mem { base := some (X86.GPR.rdi), index := none, scale := X86.Scale.s1, disp := 0xffffffffffffffff#64}) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i345 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x251#64), 5⟩
abbrev i350 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 5⟩
abbrev i355 : Instr := ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rbp) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
abbrev i359 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i362 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x130#64), 5⟩
abbrev i367 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 5⟩
abbrev i372 : Instr := ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.imm8 0x05#8), 4⟩
abbrev i376 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
abbrev i380 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i383 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r12), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 5⟩
abbrev i388 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i393 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i397 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i402 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}) (X86.Operand.imm 0x0#64), 9⟩
abbrev i411 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
abbrev i416 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
abbrev i421 : Instr := ⟨X86.Op.jcc (X86.Cc.ae) 0x5e#64, 2⟩
abbrev i423 : Instr := ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.imm8 0x05#8), 4⟩
abbrev i427 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rcx) { base := some (X86.GPR.rbp), index := some (X86.GPR.rax), scale := X86.Scale.s1, disp := 0x0#64}, 5⟩
abbrev i432 : Instr := ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x18#64}) (X86.Operand.imm 0x1#64), 8⟩
abbrev i440 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x7#64, 2⟩
abbrev i442 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.imm 0x4#64), 5⟩
abbrev i447 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0x3d#64), 2⟩
abbrev i449 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
abbrev i453 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
abbrev i456 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i460 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.r14) false), 5⟩
abbrev i465 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 9⟩
abbrev i474 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i477 : Instr := ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rax) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
abbrev i481 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i484 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i487 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
abbrev i490 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
abbrev i493 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
abbrev i496 : Instr := ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffe0b#64), 5⟩
abbrev i501 : Instr := ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i504 : Instr := ⟨X86.Op.jcc (X86.Cc.ne) 0x1ba#64, 6⟩
abbrev i510 : Instr := ⟨X86.Op.un (X86.UnKind.inc) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
abbrev i515 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffff96#64), 2⟩
abbrev i517 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}) (X86.Operand.imm 0x0#64), 9⟩
abbrev i526 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
abbrev i531 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
abbrev i536 : Instr := ⟨X86.Op.jcc (X86.Cc.ae) 0x191#64, 6⟩
abbrev i542 : Instr := ⟨X86.Op.shift (X86.ShiftKind.shl) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.ShiftAmt.imm8 0x05#8), 4⟩
abbrev i546 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rcx) { base := some (X86.GPR.rbp), index := some (X86.GPR.rax), scale := X86.Scale.s1, disp := 0x0#64}, 5⟩
abbrev i551 : Instr := ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x18#64}) (X86.Operand.imm 0x1#64), 8⟩
abbrev i559 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x64#64, 2⟩
abbrev i561 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i565 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}), 5⟩
abbrev i570 : Instr := ⟨X86.Op.bin (X86.BinKind.sub) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i573 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i576 : Instr := ⟨X86.Op.shift (X86.ShiftKind.shr) (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.ShiftAmt.imm8 0x20#8), 4⟩
abbrev i580 : Instr := ⟨X86.Op.jcc (X86.Cc.ne) 0x169#64, 6⟩
abbrev i586 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i591 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x7#64, 2⟩
abbrev i593 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x10#64}), 4⟩
abbrev i597 : Instr := ⟨X86.Op.mov (X86.Size.d) (X86.Operand.mem { base := some (X86.GPR.rdx), index := some (X86.GPR.rsi), scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i600 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x8#64}), 4⟩
abbrev i604 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.r14) false), 3⟩
abbrev i607 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i611 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.r14) false), 5⟩
abbrev i616 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 9⟩
abbrev i625 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rcx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i628 : Instr := ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rax) (X86.Operand.reg (X86.GPR.rax) false) (some 0x48#64), 4⟩
abbrev i632 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i635 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i638 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
abbrev i641 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
abbrev i644 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
abbrev i647 : Instr := ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffd74#64), 5⟩
abbrev i652 : Instr := ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i655 : Instr := ⟨X86.Op.jcc (X86.Cc.ne) 0x123#64, 6⟩
abbrev i661 : Instr := ⟨X86.Op.un (X86.UnKind.inc) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
abbrev i666 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffff6f#64), 5⟩
abbrev i671 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.rbp), index := none, scale := X86.Scale.s1, disp := 0x18#64}), 4⟩
abbrev i675 : Instr := ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i678 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x7c#64, 2⟩
abbrev i680 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.imm 0x2#64), 5⟩
abbrev i685 : Instr := ⟨X86.Op.jcc (X86.Cc.a) 0x28#64, 2⟩
abbrev i687 : Instr := ⟨X86.Op.imulr (X86.Size.q) (X86.GPR.rdx) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) none, 6⟩
abbrev i693 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
abbrev i698 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i702 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rdi), index := some (X86.GPR.rdx), scale := X86.Scale.s1, disp := 0x0#64}, 4⟩
abbrev i706 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i710 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i715 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x5#64, 2⟩
abbrev i717 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i720 : Instr := ⟨X86.Op.repstrop (X86.RepPrefix.rep) (X86.StringOp.movs) (X86.Size.b), 2⟩
abbrev i722 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0xd8#64), 5⟩
abbrev i727 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}) (X86.Operand.imm 0x0#64), 6⟩
abbrev i733 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0xcc#64, 6⟩
abbrev i739 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
abbrev i744 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i748 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i753 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 9⟩
abbrev i762 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rbp) false), 3⟩
abbrev i765 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
abbrev i768 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
abbrev i771 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
abbrev i774 : Instr := ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffcf5#64), 5⟩
abbrev i779 : Instr := ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i782 : Instr := ⟨X86.Op.jcc (X86.Cc.ne) 0xa4#64, 6⟩
abbrev i788 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rbp), index := none, scale := X86.Scale.s1, disp := 0x20#64}), 4⟩
abbrev i792 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i797 : Instr := ⟨X86.Op.un (X86.UnKind.dec) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
abbrev i802 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffffb3#64), 2⟩
abbrev i804 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i808 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i813 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
abbrev i818 : Instr := ⟨X86.Op.lea (X86.Size.q) (X86.GPR.rax) { base := some (X86.GPR.rax), index := some (X86.GPR.rcx), scale := X86.Scale.s4, disp := 0x0#64}, 4⟩
abbrev i822 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i826 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}) (X86.Operand.imm 0x0#64), 9⟩
abbrev i835 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
abbrev i840 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x28#64}), 5⟩
abbrev i845 : Instr := ⟨X86.Op.jcc (X86.Cc.ae) 0x60#64, 2⟩
abbrev i847 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 4⟩
abbrev i851 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x40#64}), 5⟩
abbrev i856 : Instr := ⟨X86.Op.bin (X86.BinKind.sub) (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.rdx) false), 3⟩
abbrev i859 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rcx) false), 3⟩
abbrev i862 : Instr := ⟨X86.Op.shift (X86.ShiftKind.shr) (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.ShiftAmt.imm8 0x20#8), 4⟩
abbrev i866 : Instr := ⟨X86.Op.jcc (X86.Cc.ne) 0x4f#64, 2⟩
abbrev i868 : Instr := ⟨X86.Op.bin (X86.BinKind.cmp) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rbx), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x0#64), 5⟩
abbrev i873 : Instr := ⟨X86.Op.jcc (X86.Cc.e) 0x3#64, 2⟩
abbrev i875 : Instr := ⟨X86.Op.mov (X86.Size.d) (X86.Operand.mem { base := some (X86.GPR.rdx), index := some (X86.GPR.rax), scale := X86.Scale.s4, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rcx) false), 3⟩
abbrev i878 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
abbrev i883 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rax) false), 4⟩
abbrev i887 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x8#64}) (X86.Operand.reg (X86.GPR.rax) false), 5⟩
abbrev i892 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x10#64}) (X86.Operand.imm 0x1#64), 9⟩
abbrev i901 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rsi) false) (X86.Operand.reg (X86.GPR.rbp) false), 3⟩
abbrev i904 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdi) false) (X86.Operand.reg (X86.GPR.rbx) false), 3⟩
abbrev i907 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rdx) false) (X86.Operand.reg (X86.GPR.rsp) false), 3⟩
abbrev i910 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.reg (X86.GPR.r13) false), 3⟩
abbrev i913 : Instr := ⟨X86.Op.call (X86.JmpTarget.rel 0xfffffffffffffc6a#64), 5⟩
abbrev i918 : Instr := ⟨X86.Op.bin (X86.BinKind.test) (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 3⟩
abbrev i921 : Instr := ⟨X86.Op.jcc (X86.Cc.ne) 0x1d#64, 2⟩
abbrev i923 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}), 5⟩
abbrev i928 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rax), index := none, scale := X86.Scale.s1, disp := 0x0#64}), 3⟩
abbrev i931 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x30#64}) (X86.Operand.reg (X86.GPR.rcx) false), 5⟩
abbrev i936 : Instr := ⟨X86.Op.un (X86.UnKind.inc) (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x38#64}), 5⟩
abbrev i941 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0xffffffffffffff94#64), 2⟩
abbrev i943 : Instr := ⟨X86.Op.bin (X86.BinKind.xor) (X86.Size.d) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.reg (X86.GPR.rax) false), 2⟩
abbrev i945 : Instr := ⟨X86.Op.jmp (X86.JmpTarget.rel 0xe#64), 2⟩
abbrev i947 : Instr := ⟨X86.Op.mov (X86.Size.d) (X86.Operand.reg (X86.GPR.rax) false) (X86.Operand.imm 0x1f#64), 5⟩
abbrev i952 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.reg (X86.GPR.rcx) false) (X86.Operand.mem { base := some (X86.GPR.rsp), index := none, scale := X86.Scale.s1, disp := 0x48#64}), 5⟩
abbrev i957 : Instr := ⟨X86.Op.mov (X86.Size.q) (X86.Operand.mem { base := some (X86.GPR.r13), index := none, scale := X86.Scale.s1, disp := 0x0#64}) (X86.Operand.reg (X86.GPR.rcx) false), 4⟩
abbrev i961 : Instr := ⟨X86.Op.bin (X86.BinKind.add) (X86.Size.q) (X86.Operand.reg (X86.GPR.rsp) false) (X86.Operand.imm 0x58#64), 4⟩
abbrev i965 : Instr := ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r15) false), 2⟩
abbrev i967 : Instr := ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r14) false), 2⟩
abbrev i969 : Instr := ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r13) false), 2⟩
abbrev i971 : Instr := ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.r12) false), 2⟩
abbrev i973 : Instr := ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.rbp) false), 1⟩
abbrev i974 : Instr := ⟨X86.Op.pop (X86.Size.q) (X86.Operand.reg (X86.GPR.rbx) false), 1⟩
abbrev i975 : Instr := ⟨X86.Op.ret, 1⟩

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
theorem i31_l : listed ev 31 [i31] = true := by decide +kernel
theorem i34_l : listed ev 34 [i34] = true := by decide +kernel
theorem i38_l : listed ev 38 [i38] = true := by decide +kernel
theorem i42_l : listed ev 42 [i42] = true := by decide +kernel
theorem i46_l : listed ev 46 [i46] = true := by decide +kernel
theorem i51_l : listed ev 51 [i51] = true := by decide +kernel
theorem i54_l : listed ev 54 [i54] = true := by decide +kernel
theorem i56_l : listed ev 56 [i56] = true := by decide +kernel
theorem i60_l : listed ev 60 [i60] = true := by decide +kernel
theorem i66_l : listed ev 66 [i66] = true := by decide +kernel
theorem i69_l : listed ev 69 [i69] = true := by decide +kernel
theorem i73_l : listed ev 73 [i73] = true := by decide +kernel
theorem i75_l : listed ev 75 [i75] = true := by decide +kernel
theorem i80_l : listed ev 80 [i80] = true := by decide +kernel
theorem i83_l : listed ev 83 [i83] = true := by decide +kernel
theorem i85_l : listed ev 85 [i85] = true := by decide +kernel
theorem i89_l : listed ev 89 [i89] = true := by decide +kernel
theorem i95_l : listed ev 95 [i95] = true := by decide +kernel
theorem i99_l : listed ev 99 [i99] = true := by decide +kernel
theorem i101_l : listed ev 101 [i101] = true := by decide +kernel
theorem i104_l : listed ev 104 [i104] = true := by decide +kernel
theorem i108_l : listed ev 108 [i108] = true := by decide +kernel
theorem i112_l : listed ev 112 [i112] = true := by decide +kernel
theorem i116_l : listed ev 116 [i116] = true := by decide +kernel
theorem i121_l : listed ev 121 [i121] = true := by decide +kernel
theorem i123_l : listed ev 123 [i123] = true := by decide +kernel
theorem i126_l : listed ev 126 [i126] = true := by decide +kernel
theorem i128_l : listed ev 128 [i128] = true := by decide +kernel
theorem i133_l : listed ev 133 [i133] = true := by decide +kernel
theorem i138_l : listed ev 138 [i138] = true := by decide +kernel
theorem i142_l : listed ev 142 [i142] = true := by decide +kernel
theorem i145_l : listed ev 145 [i145] = true := by decide +kernel
theorem i150_l : listed ev 150 [i150] = true := by decide +kernel
theorem i155_l : listed ev 155 [i155] = true := by decide +kernel
theorem i160_l : listed ev 160 [i160] = true := by decide +kernel
theorem i165_l : listed ev 165 [i165] = true := by decide +kernel
theorem i168_l : listed ev 168 [i168] = true := by decide +kernel
theorem i171_l : listed ev 171 [i171] = true := by decide +kernel
theorem i175_l : listed ev 175 [i175] = true := by decide +kernel
theorem i180_l : listed ev 180 [i180] = true := by decide +kernel
theorem i185_l : listed ev 185 [i185] = true := by decide +kernel
theorem i190_l : listed ev 190 [i190] = true := by decide +kernel
theorem i194_l : listed ev 194 [i194] = true := by decide +kernel
theorem i196_l : listed ev 196 [i196] = true := by decide +kernel
theorem i199_l : listed ev 199 [i199] = true := by decide +kernel
theorem i204_l : listed ev 204 [i204] = true := by decide +kernel
theorem i208_l : listed ev 208 [i208] = true := by decide +kernel
theorem i210_l : listed ev 210 [i210] = true := by decide +kernel
theorem i213_l : listed ev 213 [i213] = true := by decide +kernel
theorem i217_l : listed ev 217 [i217] = true := by decide +kernel
theorem i221_l : listed ev 221 [i221] = true := by decide +kernel
theorem i225_l : listed ev 225 [i225] = true := by decide +kernel
theorem i230_l : listed ev 230 [i230] = true := by decide +kernel
theorem i232_l : listed ev 232 [i232] = true := by decide +kernel
theorem i235_l : listed ev 235 [i235] = true := by decide +kernel
theorem i237_l : listed ev 237 [i237] = true := by decide +kernel
theorem i242_l : listed ev 242 [i242] = true := by decide +kernel
theorem i246_l : listed ev 246 [i246] = true := by decide +kernel
theorem i248_l : listed ev 248 [i248] = true := by decide +kernel
theorem i251_l : listed ev 251 [i251] = true := by decide +kernel
theorem i255_l : listed ev 255 [i255] = true := by decide +kernel
theorem i259_l : listed ev 259 [i259] = true := by decide +kernel
theorem i263_l : listed ev 263 [i263] = true := by decide +kernel
theorem i267_l : listed ev 267 [i267] = true := by decide +kernel
theorem i271_l : listed ev 271 [i271] = true := by decide +kernel
theorem i276_l : listed ev 276 [i276] = true := by decide +kernel
theorem i278_l : listed ev 278 [i278] = true := by decide +kernel
theorem i281_l : listed ev 281 [i281] = true := by decide +kernel
theorem i283_l : listed ev 283 [i283] = true := by decide +kernel
theorem i288_l : listed ev 288 [i288] = true := by decide +kernel
theorem i292_l : listed ev 292 [i292] = true := by decide +kernel
theorem i295_l : listed ev 295 [i295] = true := by decide +kernel
theorem i297_l : listed ev 297 [i297] = true := by decide +kernel
theorem i301_l : listed ev 301 [i301] = true := by decide +kernel
theorem i305_l : listed ev 305 [i305] = true := by decide +kernel
theorem i310_l : listed ev 310 [i310] = true := by decide +kernel
theorem i316_l : listed ev 316 [i316] = true := by decide +kernel
theorem i319_l : listed ev 319 [i319] = true := by decide +kernel
theorem i324_l : listed ev 324 [i324] = true := by decide +kernel
theorem i329_l : listed ev 329 [i329] = true := by decide +kernel
theorem i335_l : listed ev 335 [i335] = true := by decide +kernel
theorem i340_l : listed ev 340 [i340] = true := by decide +kernel
theorem i342_l : listed ev 342 [i342] = true := by decide +kernel
theorem i345_l : listed ev 345 [i345] = true := by decide +kernel
theorem i350_l : listed ev 350 [i350] = true := by decide +kernel
theorem i355_l : listed ev 355 [i355] = true := by decide +kernel
theorem i359_l : listed ev 359 [i359] = true := by decide +kernel
theorem i362_l : listed ev 362 [i362] = true := by decide +kernel
theorem i367_l : listed ev 367 [i367] = true := by decide +kernel
theorem i372_l : listed ev 372 [i372] = true := by decide +kernel
theorem i376_l : listed ev 376 [i376] = true := by decide +kernel
theorem i380_l : listed ev 380 [i380] = true := by decide +kernel
theorem i383_l : listed ev 383 [i383] = true := by decide +kernel
theorem i388_l : listed ev 388 [i388] = true := by decide +kernel
theorem i393_l : listed ev 393 [i393] = true := by decide +kernel
theorem i397_l : listed ev 397 [i397] = true := by decide +kernel
theorem i402_l : listed ev 402 [i402] = true := by decide +kernel
theorem i411_l : listed ev 411 [i411] = true := by decide +kernel
theorem i416_l : listed ev 416 [i416] = true := by decide +kernel
theorem i421_l : listed ev 421 [i421] = true := by decide +kernel
theorem i423_l : listed ev 423 [i423] = true := by decide +kernel
theorem i427_l : listed ev 427 [i427] = true := by decide +kernel
theorem i432_l : listed ev 432 [i432] = true := by decide +kernel
theorem i440_l : listed ev 440 [i440] = true := by decide +kernel
theorem i442_l : listed ev 442 [i442] = true := by decide +kernel
theorem i447_l : listed ev 447 [i447] = true := by decide +kernel
theorem i449_l : listed ev 449 [i449] = true := by decide +kernel
theorem i453_l : listed ev 453 [i453] = true := by decide +kernel
theorem i456_l : listed ev 456 [i456] = true := by decide +kernel
theorem i460_l : listed ev 460 [i460] = true := by decide +kernel
theorem i465_l : listed ev 465 [i465] = true := by decide +kernel
theorem i474_l : listed ev 474 [i474] = true := by decide +kernel
theorem i477_l : listed ev 477 [i477] = true := by decide +kernel
theorem i481_l : listed ev 481 [i481] = true := by decide +kernel
theorem i484_l : listed ev 484 [i484] = true := by decide +kernel
theorem i487_l : listed ev 487 [i487] = true := by decide +kernel
theorem i490_l : listed ev 490 [i490] = true := by decide +kernel
theorem i493_l : listed ev 493 [i493] = true := by decide +kernel
theorem i496_l : listed ev 496 [i496] = true := by decide +kernel
theorem i501_l : listed ev 501 [i501] = true := by decide +kernel
theorem i504_l : listed ev 504 [i504] = true := by decide +kernel
theorem i510_l : listed ev 510 [i510] = true := by decide +kernel
theorem i515_l : listed ev 515 [i515] = true := by decide +kernel
theorem i517_l : listed ev 517 [i517] = true := by decide +kernel
theorem i526_l : listed ev 526 [i526] = true := by decide +kernel
theorem i531_l : listed ev 531 [i531] = true := by decide +kernel
theorem i536_l : listed ev 536 [i536] = true := by decide +kernel
theorem i542_l : listed ev 542 [i542] = true := by decide +kernel
theorem i546_l : listed ev 546 [i546] = true := by decide +kernel
theorem i551_l : listed ev 551 [i551] = true := by decide +kernel
theorem i559_l : listed ev 559 [i559] = true := by decide +kernel
theorem i561_l : listed ev 561 [i561] = true := by decide +kernel
theorem i565_l : listed ev 565 [i565] = true := by decide +kernel
theorem i570_l : listed ev 570 [i570] = true := by decide +kernel
theorem i573_l : listed ev 573 [i573] = true := by decide +kernel
theorem i576_l : listed ev 576 [i576] = true := by decide +kernel
theorem i580_l : listed ev 580 [i580] = true := by decide +kernel
theorem i586_l : listed ev 586 [i586] = true := by decide +kernel
theorem i591_l : listed ev 591 [i591] = true := by decide +kernel
theorem i593_l : listed ev 593 [i593] = true := by decide +kernel
theorem i597_l : listed ev 597 [i597] = true := by decide +kernel
theorem i600_l : listed ev 600 [i600] = true := by decide +kernel
theorem i604_l : listed ev 604 [i604] = true := by decide +kernel
theorem i607_l : listed ev 607 [i607] = true := by decide +kernel
theorem i611_l : listed ev 611 [i611] = true := by decide +kernel
theorem i616_l : listed ev 616 [i616] = true := by decide +kernel
theorem i625_l : listed ev 625 [i625] = true := by decide +kernel
theorem i628_l : listed ev 628 [i628] = true := by decide +kernel
theorem i632_l : listed ev 632 [i632] = true := by decide +kernel
theorem i635_l : listed ev 635 [i635] = true := by decide +kernel
theorem i638_l : listed ev 638 [i638] = true := by decide +kernel
theorem i641_l : listed ev 641 [i641] = true := by decide +kernel
theorem i644_l : listed ev 644 [i644] = true := by decide +kernel
theorem i647_l : listed ev 647 [i647] = true := by decide +kernel
theorem i652_l : listed ev 652 [i652] = true := by decide +kernel
theorem i655_l : listed ev 655 [i655] = true := by decide +kernel
theorem i661_l : listed ev 661 [i661] = true := by decide +kernel
theorem i666_l : listed ev 666 [i666] = true := by decide +kernel
theorem i671_l : listed ev 671 [i671] = true := by decide +kernel
theorem i675_l : listed ev 675 [i675] = true := by decide +kernel
theorem i678_l : listed ev 678 [i678] = true := by decide +kernel
theorem i680_l : listed ev 680 [i680] = true := by decide +kernel
theorem i685_l : listed ev 685 [i685] = true := by decide +kernel
theorem i687_l : listed ev 687 [i687] = true := by decide +kernel
theorem i693_l : listed ev 693 [i693] = true := by decide +kernel
theorem i698_l : listed ev 698 [i698] = true := by decide +kernel
theorem i702_l : listed ev 702 [i702] = true := by decide +kernel
theorem i706_l : listed ev 706 [i706] = true := by decide +kernel
theorem i710_l : listed ev 710 [i710] = true := by decide +kernel
theorem i715_l : listed ev 715 [i715] = true := by decide +kernel
theorem i717_l : listed ev 717 [i717] = true := by decide +kernel
theorem i720_l : listed ev 720 [i720] = true := by decide +kernel
theorem i722_l : listed ev 722 [i722] = true := by decide +kernel
theorem i727_l : listed ev 727 [i727] = true := by decide +kernel
theorem i733_l : listed ev 733 [i733] = true := by decide +kernel
theorem i739_l : listed ev 739 [i739] = true := by decide +kernel
theorem i744_l : listed ev 744 [i744] = true := by decide +kernel
theorem i748_l : listed ev 748 [i748] = true := by decide +kernel
theorem i753_l : listed ev 753 [i753] = true := by decide +kernel
theorem i762_l : listed ev 762 [i762] = true := by decide +kernel
theorem i765_l : listed ev 765 [i765] = true := by decide +kernel
theorem i768_l : listed ev 768 [i768] = true := by decide +kernel
theorem i771_l : listed ev 771 [i771] = true := by decide +kernel
theorem i774_l : listed ev 774 [i774] = true := by decide +kernel
theorem i779_l : listed ev 779 [i779] = true := by decide +kernel
theorem i782_l : listed ev 782 [i782] = true := by decide +kernel
theorem i788_l : listed ev 788 [i788] = true := by decide +kernel
theorem i792_l : listed ev 792 [i792] = true := by decide +kernel
theorem i797_l : listed ev 797 [i797] = true := by decide +kernel
theorem i802_l : listed ev 802 [i802] = true := by decide +kernel
theorem i804_l : listed ev 804 [i804] = true := by decide +kernel
theorem i808_l : listed ev 808 [i808] = true := by decide +kernel
theorem i813_l : listed ev 813 [i813] = true := by decide +kernel
theorem i818_l : listed ev 818 [i818] = true := by decide +kernel
theorem i822_l : listed ev 822 [i822] = true := by decide +kernel
theorem i826_l : listed ev 826 [i826] = true := by decide +kernel
theorem i835_l : listed ev 835 [i835] = true := by decide +kernel
theorem i840_l : listed ev 840 [i840] = true := by decide +kernel
theorem i845_l : listed ev 845 [i845] = true := by decide +kernel
theorem i847_l : listed ev 847 [i847] = true := by decide +kernel
theorem i851_l : listed ev 851 [i851] = true := by decide +kernel
theorem i856_l : listed ev 856 [i856] = true := by decide +kernel
theorem i859_l : listed ev 859 [i859] = true := by decide +kernel
theorem i862_l : listed ev 862 [i862] = true := by decide +kernel
theorem i866_l : listed ev 866 [i866] = true := by decide +kernel
theorem i868_l : listed ev 868 [i868] = true := by decide +kernel
theorem i873_l : listed ev 873 [i873] = true := by decide +kernel
theorem i875_l : listed ev 875 [i875] = true := by decide +kernel
theorem i878_l : listed ev 878 [i878] = true := by decide +kernel
theorem i883_l : listed ev 883 [i883] = true := by decide +kernel
theorem i887_l : listed ev 887 [i887] = true := by decide +kernel
theorem i892_l : listed ev 892 [i892] = true := by decide +kernel
theorem i901_l : listed ev 901 [i901] = true := by decide +kernel
theorem i904_l : listed ev 904 [i904] = true := by decide +kernel
theorem i907_l : listed ev 907 [i907] = true := by decide +kernel
theorem i910_l : listed ev 910 [i910] = true := by decide +kernel
theorem i913_l : listed ev 913 [i913] = true := by decide +kernel
theorem i918_l : listed ev 918 [i918] = true := by decide +kernel
theorem i921_l : listed ev 921 [i921] = true := by decide +kernel
theorem i923_l : listed ev 923 [i923] = true := by decide +kernel
theorem i928_l : listed ev 928 [i928] = true := by decide +kernel
theorem i931_l : listed ev 931 [i931] = true := by decide +kernel
theorem i936_l : listed ev 936 [i936] = true := by decide +kernel
theorem i941_l : listed ev 941 [i941] = true := by decide +kernel
theorem i943_l : listed ev 943 [i943] = true := by decide +kernel
theorem i945_l : listed ev 945 [i945] = true := by decide +kernel
theorem i947_l : listed ev 947 [i947] = true := by decide +kernel
theorem i952_l : listed ev 952 [i952] = true := by decide +kernel
theorem i957_l : listed ev 957 [i957] = true := by decide +kernel
theorem i961_l : listed ev 961 [i961] = true := by decide +kernel
theorem i965_l : listed ev 965 [i965] = true := by decide +kernel
theorem i967_l : listed ev 967 [i967] = true := by decide +kernel
theorem i969_l : listed ev 969 [i969] = true := by decide +kernel
theorem i971_l : listed ev 971 [i971] = true := by decide +kernel
theorem i973_l : listed ev 973 [i973] = true := by decide +kernel
theorem i974_l : listed ev 974 [i974] = true := by decide +kernel
theorem i975_l : listed ev 975 [i975] = true := by decide +kernel

end Ssz.X86_64.ssz_encode_value
