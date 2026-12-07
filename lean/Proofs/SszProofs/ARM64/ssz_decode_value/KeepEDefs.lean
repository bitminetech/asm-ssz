import SszProofs.ARM64.ssz_decode_value.PathE1
import SszProofs.ARM64.ssz_decode_value.KeepLabels

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At)
open Ssz.Reference (DState DecChild decStep decFinish decPart decElems nodeRec partRefWrite)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

section
variable (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args)

/-- The facts of every state of the group: the part, its kind, its registers. -/
structure PEAtK (u : State) (r b : Nat) (stp : DState) extends PEAt m a u r b stp : Prop where
  kept : KeepsUnstored m a u stp

/-- 6684 (label 55): an empty part, its `PartRef` with count 0. -/
def PE55K : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 200 → u.pc = e.base + BitVec.ofNat 64 6684 →
    PEAtK m a u r b stp →
    decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp =
      .ok (stp.store (partRefWrite r stp.next b 0)) → DoneKeeping e m a stB

/-- 6568: `count = scope / ssz_size` fixed size elements, after the checks. -/
def PE6568K : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 200 → u.pc = e.base + BitVec.ofNat 64 6568 →
    PEAtK m a u r b stp → (en m a).sszSize ≠ 0 → scope m a ≠ 0 → scope m a % (en m a).sszSize = 0 →
    scope m a / (en m a).sszSize ≤ (nd m a).length →
    u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (scope m a / (en m a).sszSize) → DoneKeeping e m a stB

/-- 6860 (label 64): the offset table of `count` entries at `pos`, before the checks of
label 65. -/
def PE6860K : Prop :=
  ∀ u evs r b stp count, Core e m a u evs → evs.length ≤ 200 → u.pc = e.base + BitVec.ofNat 64 6860 →
    PEAtK m a u r b stp → (en m a).sszSize = 0 →
    ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0) →
    varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count →
    u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count →
    u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) → DoneKeeping e m a stB

/-- 6916 (label 67): after the checks of label 65. -/
def PE6916K : Prop :=
  ∀ u evs r b stp count, Core e m a u evs → evs.length + 64 * count ≤ 2 ^ 71 →
    u.pc = e.base + BitVec.ofNat 64 6916 →
    PEAtK m a u r b stp → (en m a).sszSize = 0 →
    ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0) →
    varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count →
    Ssz.Reference.checkOffsets m (pos m a) (scope m a) count = .ok () →
    u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count →
    u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) → DoneKeeping e m a stB


def PEVarK : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 96 → u.pc = e.base + BitVec.ofNat 64 6712 →
    PEAtK m a u r b stp → (en m a).sszSize = 0 → DoneKeeping e m a stB
end

theorem PEAtK.keep {m : Bytes} {a : Args} {u v : State} {r b : Nat} {stp : DState} (h : PEAtK m a u r b stp)
    (k : ∀ j : BitVec 5, j = 22#5 ∨ j = 23#5 ∨ j = 24#5 ∨ j = 25#5 ∨ j = 26#5 →
      v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) (hm : v.mem = u.mem) : PEAtK m a v r b stp :=
  ⟨h.toPEAt.keep k hm, h.kept.mem_eq hm⟩

end Ssz.ARM64.ssz_decode_value
