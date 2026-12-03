import Models.RISCV64HMACSHA256

/-! Symbolic RV64 instructions of the linked asm-ssz image.

The vocabulary extends the checked asm-crypto HMAC vocabulary (which itself
extends the SHA-256 vocabulary) with the integer instructions that only asm-ssz
uses. Every instruction of the linked image is listed in `Program` and the
generated Sail certificates prove that the pinned Sail decoder produces it. -/

namespace Ssz.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Access Width)

/-- The checked asm-crypto vocabulary: SHA-256 scalar instructions plus `sub`,
`lui` and `jal`. -/
abbrev BaseOp := Crypto.HMACSHA256.RISCV64.Op

inductive Alu
  | sltu | sll | srl
  deriving DecidableEq, Repr

inductive AluI
  | sltiu | xori
  deriving DecidableEq, Repr

inductive Op where
  | base (op : BaseOp)
  | alu (kind : Alu) (dst lhs rhs : Reg)
  | alui (kind : AluI) (dst src : Reg) (imm : Addr)
  /-- `mul` (low 64 bits) or `mulhu` (high 64 bits of the unsigned product). -/
  | mul (high : Bool) (dst lhs rhs : Reg)
  | divu (dst lhs rhs : Reg)
  | remu (dst lhs rhs : Reg)
  | bge (lhs rhs : Reg) (imm : Addr)
  | lwu (dst base : Reg) (imm : Addr)
  deriving DecidableEq

def Op.width : Op → Nat
  | .base op => op.width
  | _ => 4

def Alu.eval : Alu → Addr → Addr → Addr
  | .sltu, a, b => if a.toNat < b.toNat then 1 else 0
  | .sll, a, b => a <<< (b.setWidth 6).toNat
  | .srl, a, b => a >>> (b.setWidth 6).toNat

def AluI.eval : AluI → Addr → Addr → Addr
  | .sltiu, a, b => if a.toNat < b.toNat then 1 else 0
  | .xori, a, b => a ^^^ b

/-- RV64M unsigned division: division by zero gives all ones. -/
def divuValue (a b : Addr) : Addr := if b = 0 then -1 else BitVec.ofNat 64 (a.toNat / b.toNat)

/-- RV64M unsigned remainder: the remainder by zero is the dividend. -/
def remuValue (a b : Addr) : Addr := if b = 0 then a else BitVec.ofNat 64 (a.toNat % b.toNat)

def Op.step (op : Op) (s : CPU) : CPU :=
  let next := s.advance 4
  match op with
  | .base op => op.step s
  | .alu k d x y => next.put d (k.eval (s.reg x) (s.reg y))
  | .alui k d x imm => next.put d (k.eval (s.reg x) imm)
  | .mul high d x y =>
    let product := (s.reg x).toNat * (s.reg y).toNat
    next.put d (BitVec.ofNat 64 (if high then product / 2 ^ 64 else product))
  | .divu d x y => next.put d (divuValue (s.reg x) (s.reg y))
  | .remu d x y => next.put d (remuValue (s.reg x) (s.reg y))
  | .bge x y imm =>
    if (s.reg y).toInt ≤ (s.reg x).toInt then { s with pc := s.pc + imm } else next
  | .lwu d b imm => next.put d ((s.mem.read32 (s.reg b + imm)).zeroExtend 64)

/-- Data accesses of one instruction. -/
def Op.dataAccesses (op : Op) (s : CPU) : List Access :=
  match op with
  | .base (.scalar i) => i.op.accesses s
  | .lwu _ b imm => [.read (s.reg b + imm) .word]
  | _ => []

/-- The fetch and data accesses of one instruction, in order. -/
def Op.accesses (op : Op) (s : CPU) : List Access :=
  .fetch s.pc op.width :: op.dataAccesses s

/-- Control flow of one instruction, relative to its own offset. -/
inductive Flow where
  | next
  | branch (displacement : Int)
  | jump (displacement : Int)
  | call (displacement : Int)
  | ret
  deriving DecidableEq, Repr

def Op.flow : Op → Option Flow
  | .base (.scalar ⟨.branch _ _ _ d, _⟩) => some (.branch d.toInt)
  | .base (.scalar ⟨.jump d, _⟩) => some (.jump d.toInt)
  | .base (.scalar ⟨.ret, _⟩) => some .ret
  | .base (.jal r d) => if r = 1 then some (.call d.toInt) else none
  | .bge _ _ d => some (.branch d.toInt)
  | _ => some .next

end Ssz.RISCV64
