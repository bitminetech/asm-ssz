import SszReference.Contract.ssz_child_level
import SszReference.Contract.ssz_value_level
import SszProofs.Reference.ChildSlot
import SszProofs.Reference.FrameContractLevel

/-! The memory frame that `ssz_child_level` needs at its call of `ssz_value_level`.
This file states it; nothing here is proved or assumed.

At the `jal` the memory `mc` is the entry memory `m` with these bytes changed:
the 128-byte frame below the entry `sp` (saved registers and the child slot at the
call's `sp`), and in `SSZ_MODE_VARIABLE` the walk fields of `level`
(`walkBytes a.level`). The callee's contract speaks of `descriptorAt mc desc`, whose
readers (`Descriptor.node?`, `Descriptor.field?`) read `mc`, and of the value bytes in `mc`.
To use the callee's `equal` through `LocalCallL.call`, the caller needs, for the callee
arguments `b` (`ctx`, the child node address, the slot at the call `sp`, `child`, `desc`):

1. `ValueLevel.entry mc b`;
2. the callee result at `mc` is the child level of the entry:
   `valueLevel (ValueLevel.D mc b) mc (ValueLevel.nodeIndex mc b) (ValueLevel.slotRef mc b) =
     (childLevel (ChildLevel.D m a) m (ChildLevel.L m a) (ChildLevel.idx m a)).1`;
3. the callee's readable bytes are the caller's readable bytes or the slot.

Each needs a frame property of the reference readers (`DescriptorValid`, `CtxFor`,
`IsNodeAddr`, `SlotValid`, `slotSpan`, `valueLevel`): their value does not change when
only bytes outside the descriptor, the `Ctx`, the `sha` header, the zero hashes and the
value's bytes change. `CalleeFrame` is that need; `calleeFrame_holds` proves it from the
reference frame lemma `Ssz.Proofs.Reference.Frame.calleeFrame`. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0

/-- The callee arguments of the call: the child node address `node`, the slot at `slot`. -/
def calleeArgs (a : Ssz.Contract.ChildLevel.Args) (node slot : Nat) : Ssz.Contract.ValueLevel.Args :=
  ⟨a.ctx, node, slot, a.child, a.desc⟩

/-- The frame need at the call (see the module comment). `changed` is the set of bytes the
caller wrote before the call; it lies outside every byte the reference reads for `m`
and `a`, except the slot, whose three words hold the child slot `childSlot`. -/
def CalleeFrame : Prop :=
  ∀ (m mc : Memory) (a : Ssz.Contract.ChildLevel.Args) (slot : Nat) (changed : Address → Prop),
    Ssz.Contract.ChildLevel.entry m a →
    (∀ p, changed p → ¬sharedReads m a.ctx a.desc p ∧
      ¬slotSpan (Ssz.Contract.ChildLevel.D m a) m a.node a.slot p ∧ ¬Within a.child levelSize p) →
    (∀ p, ¬changed p → mc p = m p) →
    (∀ p, Within slot 32 p → changed p) →
    slot % 8 = 0 → Fits slot 32 →
    let D := Ssz.Contract.ChildLevel.D m a
    let c := Ssz.Proofs.Reference.ChildSlot.childSlot D m (Ssz.Contract.ChildLevel.L m a) (Ssz.Contract.ChildLevel.idx m a)
    slotAt mc slot = c.2 →
    let b := calleeArgs a (D.nodeAddr c.1) slot
    Ssz.Contract.ValueLevel.entry mc b ∧
      valueLevel (Ssz.Contract.ValueLevel.D mc b) mc (Ssz.Contract.ValueLevel.nodeIndex mc b)
          (Ssz.Contract.ValueLevel.slotRef mc b) =
        (childLevel D m (Ssz.Contract.ChildLevel.L m a) (Ssz.Contract.ChildLevel.idx m a)).1 ∧
      ∀ p, Ssz.Contract.ValueLevel.readable mc b p →
        Ssz.Contract.ChildLevel.readable m a p ∨ Within slot 32 p

/-- The frame need holds (reference frame lemmas, FrameContractLevel.lean). -/
theorem calleeFrame_holds : CalleeFrame := Ssz.Proofs.Reference.Frame.calleeFrame

end Ssz.RISCV64.ssz_child_level
