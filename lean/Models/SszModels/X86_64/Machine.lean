import SszModels.X86_64.Decode
import Models.X86SHA256Decode

/-! The linked x86-64 machine for asm-ssz: the asm-ssz `.text` at `link.base`
and the asm-crypto SHA-256 image at `link.sha`, one pinned model `X86.step`.

An instruction is fetched at RIP from whichever image holds RIP. It is
executed only when the loaded bytes in memory equal the image bytes, so a run
is a run of the built code under the load mapping of
check_x86_64_ssz_artifacts.py. The two `crypto_sha256` call operands hold
`link.sha - (field + 4)`. -/
namespace Ssz.X86_64
open X86

structure Link where
  /-- Address of `.text` byte 0. -/
  base : Val
  /-- Address of `crypto_sha256`, byte 0 of the asm-crypto image. -/
  sha : Val

/-- The rel32 value a linker writes into a `crypto_sha256` call operand. -/
def fieldValue (link : Link) (field : Nat) : BitVec 32 :=
  (link.sha - (link.base + BitVec.ofNat 64 (field + 4))).setWidth 32

/-- The loaded byte at text offset `off`, whose image byte is `b`. -/
def loadedByte (link : Link) (off : Nat) (b : UInt8) : BitVec 8 :=
  match shaFields.find? (fun f => f ≤ off && off < f + 4) with
  | some f => (fieldValue link f).extractLsb' (8 * (off - f)) 8
  | none => b.toBitVec

def routineAt (off : Nat) : Option Routine :=
  routines.find? fun r => r.offset ≤ off && off < r.offset + r.bytes.size

/-- The instruction at offset `j` of routine `r`, as loaded. A `crypto_sha256`
call has the displacement its loaded operand holds; the decoder reads that
operand as a sign extended rel32. -/
def instrAt (link : Link) (r : Routine) (j : Nat) : Option Instr := do
  let i ← decodeAt r.bytes j
  if r.offset + j + 1 ∈ shaFields then
    return ⟨.call (.rel ((fieldValue link (r.offset + j + 1)).signExtend 64)), i.len⟩
  return i

def fetch (link : Link) (s : Cpu) : Option Instr := do
  let off := (s.rip - link.base).toNat
  let r ← routineAt off
  let j := off - r.offset
  let i ← instrAt link r j
  guard (j + i.len ≤ r.bytes.size)
  guard ((List.range i.len).all fun k =>
    s.mem.read (s.rip + BitVec.ofNat 64 k) == loadedByte link (off + k) (r.bytes[j + k]!))
  return i

/-- The asm-ssz text first, else the asm-crypto image with its own fetch. -/
def fetchLinked (link : Link) (s : Cpu) : Option Instr :=
  (fetch link s).or (Crypto.X86_64.fetch link.sha s)

/-- A run of fetched instructions. Each entry is the RIP and the instruction. -/
inductive Run (link : Link) : Cpu → List (Val × Instr) → Cpu → Prop where
  | nil (s : Cpu) : Run link s [] s
  | step {s : Cpu} {i : Instr} {trace : List (Val × Instr)} {out : Cpu}
      (live : s.ms = none) (fetched : fetchLinked link s = some i)
      (rest : Run link (X86.step i s) trace out) : Run link s ((s.rip, i) :: trace) out

theorem Run.append {link : Link} {a b c : Cpu} {x y : List (Val × Instr)}
    (left : Run link a x b) (right : Run link b y c) : Run link a (x ++ y) c := by
  induction left with
  | nil => exact right
  | step live fetched _ ih => exact .step live fetched (ih right)

/-- The text bytes are in memory as the linker placed them. -/
def TextLoaded (link : Link) (mem : Mem) : Prop :=
  ∀ r ∈ routines, ∀ j < r.bytes.size,
    mem.read (link.base + BitVec.ofNat 64 (r.offset + j)) = loadedByte link (r.offset + j) r.bytes[j]!

/-- The zero hash table is in memory. -/
def ZeroLoaded (link : Link) (mem : Mem) : Prop :=
  ∀ j < zeroHashes.size, mem.read (link.base + BitVec.ofNat 64 (zeroHashesOffset + j)) = zeroHashes[j]!.toBitVec

/-- Load-mapping conditions. The two images do not wrap and do not overlap,
every code byte is canonical, and each call operand reaches `crypto_sha256`. -/
structure Link.Valid (link : Link) : Prop where
  text : link.base.toNat + textSize ≤ 2 ^ 64
  sha : link.sha.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64
  apart : link.base.toNat + textSize ≤ link.sha.toNat ∨ link.sha.toNat + Crypto.X86_64.image.size ≤ link.base.toNat
  canonicalText : ∀ j < textSize, canonical (link.base + BitVec.ofNat 64 j) = true
  canonicalSha : ∀ j < Crypto.X86_64.image.size, canonical (link.sha + BitVec.ofNat 64 j) = true
  reach : ∀ f ∈ shaFields, (fieldValue link f).signExtend 64 = link.sha - (link.base + BitVec.ofNat 64 (f + 4))

/-- The asm-crypto SHA-256 image is in memory at `link.sha`. -/
def ShaLoaded (link : Link) (mem : Mem) : Prop :=
  ∀ i, i < Crypto.X86_64.image.size → mem.read (link.sha + BitVec.ofNat 64 i) = Crypto.X86_64.image[i]!.toBitVec

/-- All code and constants are loaded. -/
structure Loaded (link : Link) (mem : Mem) : Prop where
  text : TextLoaded link mem
  zero : ZeroLoaded link mem
  sha : ShaLoaded link mem

end Ssz.X86_64
