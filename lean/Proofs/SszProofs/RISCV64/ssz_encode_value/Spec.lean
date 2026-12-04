import SszProofs.RISCV64.MachineL
import SszProofs.RISCV64.ssz_encode_value.Listed
import SszReference.Contract.ssz_encode_value
import SszProofs.Reference.CallSiteMeasure
import SszProofs.Reference.FrameMerkle

/-! The statement layer of the RISC-V `ssz_encode_value` proof.

The recursion needs a stack region per level: a call of node `i` uses one 144-byte frame
and its children use at most `levels − 1` more, so it is proved against the machine with
stack bound `B` for every `B` with `144 × levels(i) ≤ B ≤ 1728` (`EncAt`). A child call
at `sp − 144` then gets the bound `B − 144`, whose region lies inside the parent's. The
contract machine is the one with `B = 1728` (`Contract.EncodeValue.stack`).

`TraceAt` is the trace part that callers use for their public trace: the accesses, the
step count and the calls of a run depend only on `base`, the entry `sp`, the arguments and
the bytes of `pubRead` (descriptor, the words of `Ctx`, slot and cursor it reads, value). It names fewer bytes than
the contract's readable set (no `sha` buffer, no zero table), so a caller that writes the
`sha` buffer's header but not its input still fixes the callee's trace. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.MachineL (Admissible EqualAt)

/-- The contract's argument list. -/
def args (a : Args) : List Nat := [a.ctx, a.node, a.slot, a.cursor]

/-- One frame: ENTER 48. -/
def frameBytes : Nat := 144

/-- The contract machine's stack bound: 12 frames. -/
def bound : Nat := 1728

theorem bound_eq : bound = stack .riscv64 := rfl

/-- The general machine with stack bound `B`. -/
def machineB (B : Nat) : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_encode_value args B readable writable

/-- The contract machine. -/
def machine : Ssz.Contract.Machine Args := machineB bound

abbrev AdmB (B : Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  Admissible Image.ssz_encode_value (args a) B (readable m a) (writable m a) e m

/-- The nesting depth of the node's type (the builder's `levels`). -/
def levels (m : Bytes) (a : Args) : Nat :=
  Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) (nodeIndex m a)

/-- The step bound for an encoding of `len` bytes of a type with `lv` levels. -/
def stepsFor (len lv : Nat) : Nat := 256 * (len + 1) * 3 ^ lv

def stepBound (m : Bytes) (a : Args) : Nat := stepsFor (encodedLength m a) (levels m a)

/-- The bytes that fix the trace: the descriptor, the three `Ctx` words the code reads
(`nodes`, `fields`, `write`), the three `Slot` words (`p`, `b`, `form`), `cursor.out`, and
the value. A caller writes only these words of the slot and the cursor on its stack. -/
def pubRead (m : Bytes) (a : Args) (p : Crypto.Baseline.Address) : Prop :=
  Within a.desc (descriptorAt m a.desc).size p ∨ Within a.ctx 24 p ∨ Within a.slot 24 p ∨
    Within a.cursor 8 p ∨ Ssz.Contract.L0.slotSpan (D m a) m (nodeIndex m a) (slotRef m a) p

/-- The trace of every run from an entry that agrees with `m` on `pubRead` is fixed by
`base` and the entry `sp`. -/
def TraceAt (B : Nat) (m : Bytes) (a : Args) : Prop :=
  ∀ base sp : Addr, ∃ (A : List Access) (n : Nat) (cs : List String),
    ∀ (e : Env) (m' : Bytes), e.base = base → e.cpu.reg 2 = sp → entry m' a → AdmB B e m' a →
      (∀ p, pubRead m a p → m' p = m p) →
      ∀ fuel out trace, Ssz.RISCV64.runCall e.base e.cpu 0 fuel = some (out, trace) →
        Machine.accesses trace = A ∧ trace.length = n ∧ Machine.calls e.base trace = cs

/-- What the recursion proves at one entry and one stack bound. -/
def EncAt (B : Nat) (m : Bytes) (a : Args) : Prop :=
  EqualAt spec .riscv64 stepBound (machineB B) m a ∧ TraceAt B m a

/-- The statement the recursion proves: every entry and every bound that holds the frames
of the node's levels. -/
def EncAll : Prop :=
  ∀ B m a, entry m a → frameBytes * levels m a ≤ B → B ≤ bound → EncAt B m a

/-! ## Facts of the measure -/

theorem levelsOf_same {D D' : Descriptor} (h : Ssz.Proofs.Reference.Frame.DescSame D D') (i : Nat) :
    Ssz.Proofs.Reference.CallSite.Measure.levelsOf D' i = Ssz.Proofs.Reference.CallSite.Measure.levelsOf D i := by
  unfold Ssz.Proofs.Reference.CallSite.Measure.levelsOf
  rw [Ssz.Proofs.Reference.Frame.fuel_same h, Ssz.Proofs.Reference.Frame.info_same h]

theorem stepsFor_mono {l l' v v' : Nat} (hl : l ≤ l') (hv : v ≤ v') : stepsFor l v ≤ stepsFor l' v' := by
  unfold stepsFor
  have : 3 ^ v ≤ 3 ^ v' := Nat.pow_le_pow_right (by decide) hv
  have h1 : 256 * (l + 1) ≤ 256 * (l' + 1) := by omega
  exact Nat.mul_le_mul h1 this

end Ssz.RISCV64.ssz_encode_value
