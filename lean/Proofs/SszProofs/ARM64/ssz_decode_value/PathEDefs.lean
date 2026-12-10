import SszProofs.ARM64.ssz_decode_value.Leaf

/-!
Group (e), labels 50 to 69: the continuations inside the group and the facts of the part.

- `peWalk`: the walk of a call at label 50 is `decElems` of the part.
- `pe_pos`: a part's state has the entry `pos`.
- `pe_seq`: the node at label 50 is a `Vector` or a `List`; `pe_elem`: its element node is
  a node of the descriptor.
- The continuations (each one gives `Done` from every state at its label):
  `PE55` (7932, an empty part: the `PartRef` with count 0), `PE6568` (7816, the fixed size
  elements after the `SCOPE_UNDIVIDED` and `LIMIT` checks), `PE6860` (8108, the offset
  checks of label 65), `PE6916` (8164, after the offset checks).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At)
open Ssz.Reference (DState DecChild decStep decFinish decPart decElems nodeRec partRefWrite)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The walk of the call reaches label 50 with the part `r`, `b`, `stp`. -/
def peWalk (m : Bytes) (a : Args) (r b : Nat) (stp : DState) : Prop :=
  decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
    decFinish (slotRef m a) (decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp)

/-- The element node of the call's node. -/
abbrev en (m : Bytes) (a : Args) : Ssz.Layout.TypeNode := nodeRec (D m a) (nd m a).element

section
variable (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args)

/-- The facts of every state of the group: the part, its kind, its registers. -/
structure PEAt (u : State) (r b : Nat) (stp : DState) : Prop where
  part : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp
  walk : peWalk m a r b stp
  seq : (nd m a).kind = Ssz.Layout.kindVector ∨ (nd m a).kind = Ssz.Layout.kindList
  regs : PartRegs m a u r b
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element)
  cur : CurAt m a u stp

/-- 7932 (label 55): an empty part, its `PartRef` with count 0. -/
def PE55 : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 200 → u.pc = e.base + BitVec.ofNat 64 7932 →
    PEAt m a u r b stp →
    decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp =
      .ok (stp.store (partRefWrite r stp.next b 0)) → Done e m a stB

/-- 7816: `count = scope / ssz_size` fixed size elements, after the checks. -/
def PE6568 : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 200 → u.pc = e.base + BitVec.ofNat 64 7816 →
    PEAt m a u r b stp → (en m a).sszSize ≠ 0 → scope m a ≠ 0 → scope m a % (en m a).sszSize = 0 →
    scope m a / (en m a).sszSize ≤ (nd m a).length →
    u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (scope m a / (en m a).sszSize) → Done e m a stB

/-- 8108 (label 64): the offset table of `count` entries at `pos`, before the checks of
label 65. -/
def PE6860 : Prop :=
  ∀ u evs r b stp count, Core e m a u evs → evs.length ≤ 200 → u.pc = e.base + BitVec.ofNat 64 8108 →
    PEAt m a u r b stp → (en m a).sszSize = 0 →
    ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0) →
    varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count →
    u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count →
    u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) → Done e m a stB

/-- 8164 (label 67): after the checks of label 65. -/
def PE6916 : Prop :=
  ∀ u evs r b stp count, Core e m a u evs → evs.length + 64 * count ≤ 2 ^ 71 →
    u.pc = e.base + BitVec.ofNat 64 8164 →
    PEAt m a u r b stp → (en m a).sszSize = 0 →
    ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0) →
    varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count →
    Ssz.Reference.checkOffsets m (pos m a) (scope m a) count = .ok () →
    u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count →
    u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) → Done e m a stB

end

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem pe_pos {r b : Nat} {stp : DState} (h : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) :
    stp.pos = pos m a := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

theorem pe_walk {r b : Nat} {stp : DState} (h : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hk1 : (nd m a).kind ≠ Ssz.Layout.kindContainer) (hk2 : (nd m a).kind ≠ Ssz.Layout.kindByteList)
    (hk3 : (nd m a).kind ≠ Ssz.Layout.kindBitList) : peWalk m a r b stp := by
  unfold peWalk
  rw [Ssz.Proofs.Reference.CallSite.DecodeRel.step_part h,
    Ssz.Proofs.Reference.CallSite.DecodeRel.part_elems _ hk1 hk2 hk3]

theorem pe_seq (he : entry m a) {r b : Nat} {stp : DState}
    (h : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hk1 : (nd m a).kind ≠ Ssz.Layout.kindContainer) (hk2 : (nd m a).kind ≠ Ssz.Layout.kindByteList)
    (hk3 : (nd m a).kind ≠ Ssz.Layout.kindBitList) :
    (nd m a).kind = Ssz.Layout.kindVector ∨ (nd m a).kind = Ssz.Layout.kindList := by
  obtain ⟨hco, hN, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  rw [Ssz.Proofs.Reference.CallSite.DecodeChild.valueFuel_eq] at hco
  exact Ssz.Proofs.Reference.CallSite.DecodeRel.part_seq hN hco h hk1 hk2 hk3

theorem pe_allValid (he : entry m a) : Ssz.Proofs.Reference.MerkleSeq.AllValid (D m a) :=
  (Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []).2.1

theorem pe_elem (he : entry m a)
    (hs : (nd m a).kind = Ssz.Layout.kindVector ∨ (nd m a).kind = Ssz.Layout.kindList) :
    (nd m a).element < (D m a).nodesCount := by
  have hi := (node_of he).1
  exact (Ssz.Proofs.Reference.DecodeEntry2.elem_order (pe_allValid he)
    (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hi) hs).2

end

end Ssz.ARM64.ssz_decode_value
