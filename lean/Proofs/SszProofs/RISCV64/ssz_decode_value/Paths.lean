import SszProofs.RISCV64.ssz_decode_value.Step

/-! `Body` split into path groups that later work can prove in parallel, and the lemma
that assembles `Body` from them (`body_of_paths`, `equal_of_paths`).

The body starts at 0x1582 and dispatches (walk `stepInner`) to one of four labels:
- the leaf (0x159c..0x161e, walk `decLeaf`), inside group A;
- label 20 at 0x1620: a vector of fixed elements in place (`Out20`, group C);
- label 30 at 0x1668: a variable-size value in a part (`decPart`, `Out30`), split by kind:
  container (group D), `ByteList` or `BitList` (group B), list or vector (group E);
- label 40 at 0x17e8: a container (`decFields`, `Out40`, group F).

Group A is the dispatch and the leaf: the leaf paths in full, and for each label the
dispatch run from 0x1582 to it, as an implication from that label's outcome.

Every label outcome (`Outcome`) has the budget `kL C = bodyBudget C − 16`: the dispatch
adds at most 16 instructions. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)

local notation "ofN" => BitVec.ofNat 64

/-! ## The parts of a call -/

/-- The node record of the call. -/
def nd (C : Call) : TypeNode := nodeRec (D C.m C.a) (nodeIndex C.m C.a)

/-- The slot of the call. -/
def sl (C : Call) : SlotRef := slotRef C.m C.a

/-- The child calls of the walk. -/
def childOf (C : Call) : DecChild := decWalk (D C.m C.a) C.m (endAddr C.m C.a) (childFuel (D C.m C.a))

/-- The walk state at labels 30 and 40: a value not in place starts its parts at
`p + value_fixed` (0x1586..0x158c store it to `cursor.next`). -/
def stA (C : Call) : DState :=
  if (sl C).form ≠ formPlace then { st0 C with next := (sl C).p + (nd C).valueFixed } else st0 C

/-- The `PartRef` address at label 30 (`s4`). -/
def rA (C : Call) : Nat := if (sl C).form ≠ formPlace then (sl C).p + 8 else (sl C).p

/-- The base of the offsets at label 30 (`s5`). -/
def bA (C : Call) : Nat := if (sl C).form ≠ formPlace then (sl C).p else (sl C).b

/-- The outcome of a run from `N`: on the verdict `.ok st` it reaches 0x1c62 with `st`, on
`.error c` it reaches 0x1cbe with the status (below 2^64). -/
def Outcome (C : Call) (N : Nat) (R : Regs) (M : Memory → Prop) (v : Except Nat DState) (k : Nat) : Prop :=
  (∀ st, v = .ok st → RunC C N R M 0x1c62 (viewOk C) (fun mem => Frm C mem ∧ Cur C st mem) k) ∧
  (∀ c, v = .error c → c < 2 ^ 64 ∧ RunC C N R M 0x1cbe (viewErr C c) (Frm C) k)

theorem body_iff (C : Call) (k : Nat) :
    Body C k ↔ Outcome C 0x1582 (view0 C) (fun mem => Frm C mem ∧ Cur C (st0 C) mem) (inner C) k := Iff.rfl

/-- The budget of a label outcome. -/
def kL (C : Call) : Nat := bodyBudget C - 16

/-! ## The views at the labels -/

/-- At label 20 (0x1620): s2 node, s4 p, s5 b, s6 kind, s7 scope, t1 `ssz_size`. -/
def V20 (C : Call) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (sl C).p), (21, ofN (sl C).b), (22, ofN (nd C).kind),
    (23, ofN (scope C.m C.a)), (6, ofN (nd C).sszSize)])

/-- At label 30 (0x1668): s2 node, s4 the `PartRef` address, s5 the offset base, s6 kind,
s7 scope. -/
def V30 (C : Call) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (rA C)), (21, ofN (bA C)), (22, ofN (nd C).kind), (23, ofN (scope C.m C.a))])

/-- At label 40 (0x17e8): s2 node, s4 p, s6 kind, s7 scope. -/
def V40 (C : Call) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (sl C).p), (22, ofN (nd C).kind), (23, ofN (scope C.m C.a))])

/-! ## The label outcomes -/

/-- The verdict at label 20 (the vector branch of `stepInner`). -/
def vec20 (C : Call) : Except Nat DState :=
  if scope C.m C.a ≠ (nd C).sszSize then .error Status.SCOPE
  else
    let en := nodeRec (D C.m C.a) (nd C).element
    decFixedEntries (childOf C) (nd C).element (nd C).length (sl C).p en.memSize (sl C).b en.sszSize (st0 C)

def Out20 (C : Call) (k : Nat) : Prop :=
  Outcome C 0x1620 (V20 C) (fun mem => Frm C mem ∧ Cur C (st0 C) mem) (vec20 C) k

def Out30 (C : Call) (k : Nat) : Prop :=
  Outcome C 0x1668 (V30 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem)
    (decPart (D C.m C.a) C.m (childOf C) (nodeIndex C.m C.a) (nd C) (rA C) (bA C) (scope C.m C.a)
      (endAddr C.m C.a) (stA C)) k

def Out40 (C : Call) (k : Nat) : Prop :=
  Outcome C 0x17e8 (V40 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem)
    (decFields (D C.m C.a) C.m (childOf C) (nd C) (sl C).p (scope C.m C.a) (endAddr C.m C.a) (stA C)) k

/-! ## The case conditions -/

/-- A leaf in place: fixed size, not a container, not a vector. -/
def IsLeaf (C : Call) : Prop :=
  (sl C).form = formPlace ∧ (nd C).sszSize ≠ 0 ∧ (nd C).kind ≠ kindContainer ∧ (nd C).kind ≠ kindVector

/-- Label 20: a vector of fixed size in place. -/
def Is20 (C : Call) : Prop :=
  (sl C).form = formPlace ∧ (nd C).sszSize ≠ 0 ∧ (nd C).kind ≠ kindContainer ∧ (nd C).kind = kindVector

/-- Label 30: a variable-size value in place, or a value not in place that is no container. -/
def Is30 (C : Call) : Prop :=
  ((sl C).form = formPlace ∧ (nd C).sszSize = 0) ∨ ((sl C).form ≠ formPlace ∧ (nd C).kind ≠ kindContainer)

/-- Label 40: a container of fixed size in place, or a container not in place. -/
def Is40 (C : Call) : Prop :=
  ((sl C).form = formPlace ∧ (nd C).sszSize ≠ 0 ∧ (nd C).kind = kindContainer) ∨
    ((sl C).form ≠ formPlace ∧ (nd C).kind = kindContainer)

/-! ## The path groups -/

/-- **Group A**: the dispatch and the leaf. The leaf paths (refusals 201 to 204 and the
copy) in full; for each label, the dispatch run from 0x1582 to it. -/
def GroupA : Prop := ∀ C, Good C →
  (IsLeaf C → Body C (bodyBudget C)) ∧
  (Is20 C → Out20 C (kL C) → Body C (bodyBudget C)) ∧
  (Is30 C → Out30 C (kL C) → Body C (bodyBudget C)) ∧
  (Is40 C → Out40 C (kL C) → Body C (bodyBudget C))

/-- **Group B**: label 30 for a `ByteList` (label 31) or a `BitList` (labels 33 to 36). -/
def GroupB : Prop := ∀ C, Good C → Is30 C → (nd C).kind ≠ kindContainer →
  ((nd C).kind = kindByteList ∨ (nd C).kind = kindBitList) → Out30 C (kL C)

/-- **Group C**: label 20, a vector of fixed elements in place (a child call per entry). -/
def GroupC : Prop := ∀ C, Good C → Is20 C → Out20 C (kL C)

/-- **Group D**: label 30 for a container (a nested child call and its `PartRef`). -/
def GroupD : Prop := ∀ C, Good C → Is30 C → (nd C).kind = kindContainer → Out30 C (kL C)

/-- **Group E**: label 30 for a list or a vector in a part (labels 50, 55, 60, 65, 67, 68). -/
def GroupE : Prop := ∀ C, Good C → Is30 C → (nd C).kind ≠ kindContainer →
  (nd C).kind ≠ kindByteList → (nd C).kind ≠ kindBitList → Out30 C (kL C)

/-- **Group F**: label 40, a container (passes 41, 44, 46, 47, 49). -/
def GroupF : Prop := ∀ C, Good C → Is40 C → Out40 C (kL C)

/-! ## The assembly -/

theorem out30_of (hB : GroupB) (hD : GroupD) (hE : GroupE) {C : Call} (g : Good C) (h : Is30 C) :
    Out30 C (kL C) := by
  by_cases k1 : (nd C).kind = kindContainer
  · exact hD C g h k1
  · by_cases k2 : (nd C).kind = kindByteList
    · exact hB C g h k1 (Or.inl k2)
    · by_cases k3 : (nd C).kind = kindBitList
      · exact hB C g h k1 (Or.inr k3)
      · exact hE C g h k1 k2 k3

/-- **`Body` from the path groups.** -/
theorem body_of_paths (hA : GroupA) (hB : GroupB) (hC : GroupC) (hD : GroupD) (hE : GroupE) (hF : GroupF) :
    ∀ C, Good C → Body C (bodyBudget C) := by
  intro C g
  obtain ⟨aLeaf, a20, a30, a40⟩ := hA C g
  by_cases hp : (sl C).form = formPlace
  · by_cases hs : (nd C).sszSize = 0
    · exact a30 (Or.inl ⟨hp, hs⟩) (out30_of hB hD hE g (Or.inl ⟨hp, hs⟩))
    · by_cases hk : (nd C).kind = kindContainer
      · exact a40 (Or.inl ⟨hp, hs, hk⟩) (hF C g (Or.inl ⟨hp, hs, hk⟩))
      · by_cases hv : (nd C).kind = kindVector
        · exact a20 ⟨hp, hs, hk, hv⟩ (hC C g ⟨hp, hs, hk, hv⟩)
        · exact aLeaf ⟨hp, hs, hk, hv⟩
  · by_cases hk : (nd C).kind = kindContainer
    · exact a40 (Or.inr ⟨hp, hk⟩) (hF C g (Or.inr ⟨hp, hk⟩))
    · exact a30 (Or.inr ⟨hp, hk⟩) (out30_of hB hD hE g (Or.inr ⟨hp, hk⟩))

/-- **`equal` from the path groups**, with the two hypotheses of the size store. -/
theorem equal_of_paths (hAl : AlignW) (hR : NestedRoom)
    (hA : GroupA) (hB : GroupB) (hC : GroupC) (hD : GroupD) (hE : GroupE) (hF : GroupF) :
    spec.Equal .riscv64 stepBound machine :=
  equal_of_body hAl hR (body_of_paths hA hB hC hD hE hF)

end Ssz.RISCV64.ssz_decode_value
