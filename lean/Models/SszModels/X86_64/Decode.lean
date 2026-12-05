import SszModels.X86_64.Image
import X86.Semantics

/-! Decoder for the legacy long mode forms in the asm-ssz x86-64 image.
It reads one instruction from a byte array: optional `f3`, optional REX,
the opcode, ModR/M, SIB, displacement and immediate. Every operation it
returns is an upstream `X86.Op`; `X86.step` gives its meaning.
The forms are those of the baseline x86-64-v1 instructions in ssz.s. -/
namespace Ssz.X86_64
open X86

abbrev Reader := StateT Nat Option

def byte (bytes : Array UInt8) : Reader Nat := do
  let pos ← get
  let some value := bytes[pos]? | failure
  set (pos + 1)
  return value.toNat

/-- A little endian immediate of `count` bytes, sign extended to 64 bits. -/
def immediate (bytes : Array UInt8) (count : Nat) : Reader Val := do
  let mut v := 0
  for i in [:count] do
    v := v + (← byte bytes) * 256 ^ i
  return (BitVec.ofNat (8 * count) v).signExtend 64

def gpr (n : Nat) : GPR := GPR.ofIndex (Fin.ofNat 16 n)

/-- Register `n` at width `sz`. Without REX, byte registers 4 to 7 are AH to BH. -/
def regOperand (sz : Size) (rex : Option Nat) (n : Nat) : Operand :=
  if sz = .b ∧ rex = none ∧ 4 ≤ n ∧ n < 8 then .reg (gpr (n - 4)) true else .reg (gpr n)

structure ModRM where
  /-- The reg field with REX.R; its low three bits are the group digit. -/
  reg : Nat
  /-- The r/m operand. -/
  rm : Operand

def modrm (bytes : Array UInt8) (rex : Option Nat) (sz : Size) : Reader ModRM := do
  let r := rex.getD 0
  let m ← byte bytes
  let mode := m / 64
  let reg := m / 8 % 8 + (r / 4 % 2) * 8
  let rm := m % 8
  let b := r % 2 * 8
  if mode == 3 then return ⟨reg, regOperand sz rex (rm + b)⟩
  if mode == 0 && rm == 5 then
    return ⟨reg, .mem { ripRel := true, disp := ← immediate bytes 4 }⟩
  let mut ea : Ea := { base := some (gpr (rm + b)) }
  if rm == 4 then
    let sib ← byte bytes
    let idx := sib / 8 % 8 + r / 2 % 2 * 8
    let scale := #[Scale.s1, .s2, .s4, .s8][sib / 64]!
    -- The no-base SIB form is not used.
    guard (!(mode == 0 && sib % 8 == 5))
    ea := { base := some (gpr (sib % 8 + b)), index := if idx == 4 then none else some (gpr idx), scale }
  let disp ← immediate bytes (if mode == 1 then 1 else if mode == 2 then 4 else 0)
  return ⟨reg, .mem { ea with disp }⟩

def conditions : Array Cc := #[.o, .no, .b, .ae, .e, .ne, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]

def cc (n : Nat) : Cc := conditions[n % 16]!

/-- ALU kinds in opcode order: `00`-`3f` and the digit of group 1. -/
def aluKinds : Array BinKind := #[.add, .or, .adc, .sbb, .and, .sub, .xor, .cmp]

def alu (n : Nat) : BinKind := aluKinds[n % 8]!

def operation (bytes : Array UInt8) : Reader Op := do
  let first ← byte bytes
  if first == 0xf3 then
    -- `rep movsb` is the only prefixed form.
    guard ((← byte bytes) == 0xa4)
    return .repstrop .rep .movs .b
  let rex : Option Nat := if 0x40 ≤ first && first ≤ 0x4f then some (first - 0x40) else none
  let op ← if rex.isSome then byte bytes else pure first
  let r := rex.getD 0
  let sz : Size := if r ≥ 8 then .q else .d
  let low := op % 8 + r % 2 * 8
  if 0x50 ≤ op && op < 0x58 then return .push .q (.reg (gpr low))
  if 0x58 ≤ op && op < 0x60 then return .pop .q (.reg (gpr low))
  if 0xb8 ≤ op && op < 0xc0 then
    guard (r < 8)
    return .mov .d (.reg (gpr low)) (.imm (← immediate bytes 4))
  if 0x70 ≤ op && op < 0x80 then return .jcc (cc op) (← immediate bytes 1)
  if op < 0x40 && op % 8 < 6 then
    let kind := alu (op / 8)
    match op % 8 with
    | 0 => let f ← modrm bytes rex .b; return .bin kind .b f.rm (regOperand .b rex f.reg)
    | 1 => let f ← modrm bytes rex sz; return .bin kind sz f.rm (.reg (gpr f.reg))
    | 2 => let f ← modrm bytes rex .b; return .bin kind .b (regOperand .b rex f.reg) f.rm
    | 3 => let f ← modrm bytes rex sz; return .bin kind sz (.reg (gpr f.reg)) f.rm
    | 4 => return .bin kind .b (.reg .rax) (.imm (← immediate bytes 1))
    | _ => return .bin kind sz (.reg .rax) (.imm (← immediate bytes 4))
  match op with
  | 0xc3 => return .ret
  | 0xe8 => return .call (.rel (← immediate bytes 4))
  | 0xe9 => return .jmp (.rel (← immediate bytes 4))
  | 0xeb => return .jmp (.rel (← immediate bytes 1))
  | 0xa8 => return .bin .test .b (.reg .rax) (.imm (← immediate bytes 1))
  | 0x0f =>
    let second ← byte bytes
    if 0x80 ≤ second && second < 0x90 then return .jcc (cc second) (← immediate bytes 4)
    if 0x40 ≤ second && second < 0x50 then
      let f ← modrm bytes rex sz
      return .cmov (cc second) sz (gpr f.reg) f.rm
    if 0x90 ≤ second && second < 0xa0 then
      let f ← modrm bytes rex .b
      guard (f.reg % 8 == 0)
      return .setcc (cc second) f.rm
    match second with
    | 0xa3 => let f ← modrm bytes rex sz; return .bit .bt sz f.rm (.reg (gpr f.reg))
    | 0xac =>
      let f ← modrm bytes rex sz
      return .dshift .shrd sz f.rm (gpr f.reg) (.imm8 (BitVec.ofNat 8 (← byte bytes)))
    | 0xaf => let f ← modrm bytes rex sz; return .imulr sz (gpr f.reg) f.rm none
    | 0xb6 => let f ← modrm bytes rex .b; return .movx .zero sz .b (gpr f.reg) f.rm
    | 0xbd => let f ← modrm bytes rex sz; return .bitcnt .bsr sz (gpr f.reg) f.rm
    | _ => failure
  | 0x6b =>
    let f ← modrm bytes rex sz
    return .imulr sz (gpr f.reg) f.rm (some (← immediate bytes 1))
  | 0x80 =>
    let f ← modrm bytes rex .b
    return .bin (alu f.reg) .b f.rm (.imm (← immediate bytes 1))
  | 0x81 =>
    let f ← modrm bytes rex sz
    return .bin (alu f.reg) sz f.rm (.imm (← immediate bytes 4))
  | 0x83 =>
    let f ← modrm bytes rex sz
    return .bin (alu f.reg) sz f.rm (.imm (← immediate bytes 1))
  | 0x84 => let f ← modrm bytes rex .b; return .bin .test .b f.rm (regOperand .b rex f.reg)
  | 0x85 => let f ← modrm bytes rex sz; return .bin .test sz f.rm (.reg (gpr f.reg))
  | 0x88 => let f ← modrm bytes rex .b; return .mov .b f.rm (regOperand .b rex f.reg)
  | 0x89 => let f ← modrm bytes rex sz; return .mov sz f.rm (.reg (gpr f.reg))
  | 0x8b => let f ← modrm bytes rex sz; return .mov sz (.reg (gpr f.reg)) f.rm
  | 0x8d =>
    let f ← modrm bytes rex sz
    let .mem ea := f.rm | failure
    return .lea sz (gpr f.reg) ea
  | 0xc1 | 0xd1 | 0xd3 =>
    let f ← modrm bytes rex sz
    let amount ← match op with
      | 0xc1 => do pure (ShiftAmt.imm8 (BitVec.ofNat 8 (← byte bytes)))
      | 0xd1 => pure (ShiftAmt.imm8 1)
      | _ => pure ShiftAmt.cl
    match f.reg % 8 with
    | 4 => return .shift .shl sz f.rm amount
    | 5 => return .shift .shr sz f.rm amount
    | _ => failure
  | 0xc6 =>
    let f ← modrm bytes rex .b
    guard (f.reg % 8 == 0)
    return .mov .b f.rm (.imm (← immediate bytes 1))
  | 0xc7 =>
    let f ← modrm bytes rex sz
    guard (f.reg % 8 == 0)
    return .mov sz f.rm (.imm (← immediate bytes 4))
  | 0xf7 =>
    let f ← modrm bytes rex sz
    match f.reg % 8 with
    | 0 => return .bin .test sz f.rm (.imm (← immediate bytes 4))
    | 2 => return .un .not sz f.rm
    | 4 => return .muldiv .mul sz f.rm
    | 6 => return .muldiv .div sz f.rm
    | _ => failure
  | 0xff =>
    let f ← modrm bytes rex sz
    match f.reg % 8 with
    | 0 => return .un .inc sz f.rm
    | 1 => return .un .dec sz f.rm
    | _ => failure
  | _ => failure

/-- The instruction that starts at `offset`, with its length. -/
def decodeAt (bytes : Array UInt8) (offset : Nat) : Option Instr := do
  let (op, stop) ← (operation bytes).run offset
  guard (offset < stop && stop - offset ≤ 15)
  return ⟨op, stop - offset⟩

end Ssz.X86_64
