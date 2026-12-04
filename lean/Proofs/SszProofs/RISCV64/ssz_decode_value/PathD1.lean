import SszProofs.RISCV64.ssz_decode_value.PathD0

/-! Group D, the facts of the path: label 30 for a container. With `Is30` and kind
container the value is a variable-size container in place (`stA = st0`, `rA = p`,
`bA = b`). The walk (`decPart`, container): one nested child call for the same node at
`cursor.next`, then the `PartRef` store `(p, u64 (next − b) ++ u64 1)`.

Contract finding D1 (`PartBase`, now proved as `partBase` from the entry's new conjunct 24): the entry did not require `slot.b ≤
cursor.next` for a variable-size value in place. The routine stores `next − b` mod 2^64
(`sub a6, s8, s5`), the reference stores `u64Bytes (next − b)` with truncated subtraction;
for `b > next` in write mode they differ. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- Contract finding D1, as a hypothesis: a variable-size value in place has its offset base
at or below `cursor.next` (write mode). -/
def PartBase : Prop :=
  ∀ m a, entry m a → writes m a = true → (slotRef m a).form = formPlace → (nodeOf m a).sszSize = 0 →
    (slotRef m a).b ≤ next m a

/-- `PartBase` holds: the entry now states `slot.b ≤ slot.p` (conjunct 24, `placeBase_of_entry`) and
`slot.p + 16 ≤ cursor.next` for a variable-size value in place. -/
theorem partBase : PartBase := by
  intro m a he _ hpl hs
  have h1 := Ssz.Proofs.Reference.DecodeEntry3.placeBase_of_entry m a he hpl hs
  have h2 : (slotRef m a).p + 16 ≤ next m a := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he
    exact h hpl hs
  omega

theorem stepsFor_pred {r : Nat} (hr : 1 ≤ r) (k : Nat) (hk : k ≤ 2 ^ 70) :
    stepsFor (r - 1) + k + 66 ≤ stepsFor r := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  unfold stepsFor
  rw [show r' + 1 - 1 = r' by omega, show 72 * (r' + 1 + 1) = 72 * (r' + 1) + 72 by omega, Nat.pow_add]
  have : 1 ≤ 2 ^ (72 * (r' + 1)) := Nat.one_le_two_pow
  have e : (2 : Nat) ^ 72 = 2 ^ 70 * 4 := by norm_num
  rw [e]
  omega

section
variable {C : Call} (g : Good C)
include g

theorem Good.aligned : WriteAligned C.m C.a :=
  Ssz.Proofs.Reference.DecodeEntry3.writeAligned_of_entry C.m C.a g.ent

theorem Good.nd_eq : nodeOf C.m C.a = nd C :=
  Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq C.m C.a g.node_eq.2

/-- The facts of group D. -/
structure DFacts (C : Call) : Prop where
  pl : (sl C).form = formPlace
  s0 : (nd C).sszSize = 0
  stA : stA C = st0 C
  rA : rA C = (sl C).p
  bA : bA C = (sl C).b
  call : TopCall C.m C.a (nodeIndex C.m C.a) ⟨next C.m C.a, next C.m C.a, formNested⟩ (scope C.m C.a) (st0 C)
  nx : next C.m C.a < 2 ^ 64
  ps : pos C.m C.a < 2 ^ 64
  sc : scope C.m C.a < 2 ^ 64
  p64 : (sl C).p < 2 ^ 64
  b64 : (sl C).b < 2 ^ 64

theorem Good.dFacts (h30 : Is30 C) (hk : (nd C).kind = kindContainer) : DFacts C := by
  have hpl : (sl C).form = formPlace ∧ (nd C).sszSize = 0 := by
    rcases h30 with h | ⟨_, h⟩
    · exact h
    · exact absurd hk h
  have hst : stA C = st0 C := by unfold stA; rw [if_neg (by rw [hpl.1]; decide)]
  have hend : endAddr C.m C.a ≤ 2 ^ 63 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := g.ent; exact h
  have hpe : pos C.m C.a ≤ endAddr C.m C.a := by
    obtain ⟨_, _, _, _, _, _, h, _⟩ := g.ent; exact h
  refine ⟨hpl.1, hpl.2, hst, by unfold rA; rw [if_neg (by rw [hpl.1]; decide)],
    by unfold bA; rw [if_neg (by rw [hpl.1]; decide)], ?_, Ssz.Proofs.Reference.DecodeEntry3.next_lt _ _,
    by omega, MerkleRec.u64_lt _ _, MerkleRec.u64_lt _ _, MerkleRec.u64_lt _ _⟩
  exact Ssz.Proofs.Reference.CallSite.DecodeRel.DecCall.contPart hpl.1 hpl.2 hk

/-- Write mode: the 16 `PartRef` bytes at `p` are writable, apart from the cursor, aligned. -/
theorem Good.partBytes (d : DFacts C) (hw : writes C.m C.a = true) :
    (sl C).p % 8 = 0 ∧ (sl C).p + 16 ≤ 2 ^ 64 ∧ (∀ i < 16, writable C.m C.a (ofN ((sl C).p + i))) ∧
      ∀ i < 16, ¬Within C.a.cursor 16 (ofN ((sl C).p + i)) := by
  have hinp : inPlace C.m C.a = 16 := by
    unfold inPlace
    rw [Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq C.m C.a g.node_eq.2]
    show (if (nd C).sszSize ≠ 0 then _ else _) = _
    rw [if_neg (by rw [d.s0]; decide)]
  have hwr := Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry C.m C.a g.ent
  obtain ⟨hfit, _⟩ := (writeRegion_iff C.m C.a).mp hwr hw
  have hpl : (slotRef C.m C.a).form = formPlace := d.pl
  rw [if_pos hpl, hinp] at hfit
  have hal := ((writeAligned_iff C.m C.a).mp g.aligned hw).2 hpl (by rw [g.nd_eq]; exact d.s0)
  have hp16 : (sl C).p + 16 ≤ 2 ^ 64 := hfit.1
  have hvr : ∀ i < 16, VR C (ofN ((sl C).p + i)) := fun i hi => by
    apply (vr_iff C _).mpr
    unfold valueRegion
    rw [if_pos hpl, hinp]
    left
    unfold Within
    rw [toNat_ofN_small (by omega)]
    exact ⟨by unfold sl; omega, by unfold sl; omega⟩
  exact ⟨hal.1, hp16, fun i hi => wOf hw (hvr i hi), fun i hi => g.regionCursor hw (hvr i hi)⟩

/-- Two slot words at different offsets: a store to one keeps the other. -/
theorem Good.slotKeep {mem : Memory} {k j : Nat} (hk : k + 8 ≤ 32) (hj : j + 8 ≤ 192) (hd : j + 8 ≤ k ∨ k + 8 ≤ j)
    (v : Addr) : (mem.write64 (sp1 C + ofN k) v).read64 (sp1 C + ofN j) = mem.read64 (sp1 C + ofN j) := by
  have h1 := g.sp1_toNat; have h2 := g.spBig
  have e : ∀ x, x < 192 → (sp1 C + ofN x).toNat = (sp1 C).toNat + x := fun x hx => toNat_add_small _ (by omega)
  apply read64_away (X := fun p : Addr => (sp1 C).toNat + k ≤ p.toNat ∧ p.toNat < (sp1 C).toNat + k + 8) mem
  · intro i hi
    show _ ∧ _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, e _ (by omega)]; omega
  · intro i hi hx
    have hx' := hx
    simp only at hx'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, e _ (by omega)] at hx'; omega

end

end Ssz.RISCV64.ssz_decode_value
