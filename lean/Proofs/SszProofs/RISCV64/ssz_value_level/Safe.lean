import SszProofs.RISCV64.ssz_value_level.Leaves
import SszProofs.Reference.MerkleWalkBounds2

/-! The entry of `ssz_value_level` gives the side conditions `Safe` of every load on the
path of its public values: the slot, node and `Ctx` words, the `PartRef` of a variable-size
value, and the element node of a vector or list. -/

namespace Ssz.RISCV64.ssz_value_level

open Crypto.RISCV64
open Ssz.Contract.ValueLevel
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.Proofs.Reference

local notation "ofN" => BitVec.ofNat 64

/-- A u64 inside a readable range apart from `level` is `ReadSafe`. -/
theorem rs_of {m : Bytes} {a : Args} {x B n : Nat} (hx : x % 8 = 0) (hB : B ≤ x) (hn : x + 8 ≤ B + n)
    (hfit : B + n ≤ 2 ^ 64) (hrd : ∀ p, Within B n p → readable m a p)
    (hap : ∀ p, Within B n p → ¬Within a.level levelSize p) : ReadSafe m a x := by
  have hw : ∀ i < 8, Within B n (ofN (x + i)) := by
    intro i hi; unfold Within; rw [toNat_of (by omega)]; omega
  exact ⟨hx, by omega, fun i hi => hrd _ (hw i hi), fun i hi => hap _ (hw i hi)⟩

/-- The descriptor facts of the entry. -/
structure DFacts (m : Bytes) (a : Args) (i : Nat) : Prop where
  dA : a.desc % 8 = 0
  dF : a.desc + (D m a).size ≤ 2 ^ 64
  noA : (D m a).nodesOffset % 8 = 0
  nodesEnd : (D m a).nodesOffset + 72 * (D m a).nodesCount ≤ (D m a).size
  all : MerkleSeq.AllValid (D m a)
  hi : i < (D m a).nodesCount
  node : a.node = (D m a).nodeAddr i
  ctxA : a.ctx % 8 = 0
  ctxF : a.ctx + 64 ≤ 2 ^ 64
  nodes : ctxNodes m a.ctx = a.desc + (D m a).nodesOffset
  foA : (D m a).fieldsOffset % 8 = 0
  fieldsEnd : (D m a).fieldsOffset + 32 * (D m a).fieldsCount ≤ (D m a).size
  fields : ctxFields m a.ctx = a.desc + (D m a).fieldsOffset

theorem dfacts {m : Bytes} {a : Args} (ent : entry m a) : ∃ i, DFacts m a i := by
  obtain ⟨⟨hv, hc⟩, ⟨i, hi, hn⟩, -⟩ := ent
  obtain ⟨dA, dF, -, noA, h1, foA, h2, -, hN, -⟩ := hv
  obtain ⟨cA, cF, cN, cFl, -⟩ := hc
  simp only [nodeStride, fieldStride] at h1 h2
  exact ⟨i, dA, dF, noA, by unfold D; omega, hN, hi, hn, cA, cF, cN, foA, by unfold D; omega, cFl⟩

theorem nodeIndex_eq {m : Bytes} {a : Args} {i : Nat} (F : DFacts m a i) : nodeIndex m a = i := by
  unfold nodeIndex Descriptor.nodeIndex
  rw [F.node]; unfold Descriptor.nodeAddr nodeStride; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]

theorem nodeAddr_base {m : Bytes} {a : Args} : (D m a).base = a.desc := rfl

/-- A node record of the descriptor is `ReadSafe`, word by word. -/
theorem rs_node {m : Bytes} {a : Args} (ent : entry m a) {i : Nat} (F : DFacts m a i) {j : Nat} (hj : j < (D m a).nodesCount)
    {k : Nat} (hk : k ≤ 64) (hk8 : k % 8 = 0) : ReadSafe m a ((D m a).nodeAddr j + k) := by
  have ap := ent.2.2.2.2.2.2.2.1.1
  unfold Descriptor.nodeAddr nodeStride
  rw [nodeAddr_base]
  have := F.nodesEnd
  have h72 : 72 * j + 72 ≤ 72 * (D m a).nodesCount := by omega
  refine rs_of (B := a.desc) (n := (D m a).size) ?_ (by omega) (by omega) F.dF
    (fun p hp => Or.inl (Or.inl hp)) (fun p hp hw => ?_)
  · have := F.dA; have := F.noA; omega
  · simp only [D] at *; unfold Apart at ap; unfold Within at hp hw; unfold levelSize at hw ap; omega

theorem rs_slot {m : Bytes} {a : Args} (ent : entry m a) {k : Nat} (hk : k ≤ 24) (hk8 : k % 8 = 0) :
    ReadSafe m a (a.slot + k) := by
  obtain ⟨-, -, sA, sF, -, -, -, -, ap, -⟩ := ent
  refine rs_of (B := a.slot) (n := 32) (by omega) (by omega) (by omega) sF
    (fun p hp => Or.inr (Or.inl hp)) (fun p hp hw => ?_)
  unfold Apart at ap; unfold Within at hp hw; unfold levelSize at hw ap; omega

theorem rs_ctx {m : Bytes} {a : Args} (ent : entry m a) {i : Nat} (F : DFacts m a i) {k : Nat} (hk : k ≤ 56)
    (hk8 : k % 8 = 0) : ReadSafe m a (a.ctx + k) := by
  have ap := ent.2.2.2.2.2.2.2.1.2.1
  have := F.ctxA
  refine rs_of (B := a.ctx) (n := 64) (by omega) (by omega) (by omega) F.ctxF
    (fun p hp => Or.inl (Or.inr (Or.inl hp))) (fun p hp hw => ?_)
  unfold Apart at ap; unfold Within at hp hw; unfold levelSize at hw ap; omega

/-- The `flags` word of the last field record of a valid container node is `ReadSafe`, and the
record lies in the field table. -/
theorem rs_lastFlag {m : Bytes} {a : Args} (ent : entry m a) {i : Nat} (F : DFacts m a i) {elem len : Nat}
    (hlen : 1 ≤ len) (hend : elem + len ≤ (D m a).fieldsCount) :
    a.desc + (D m a).fieldsOffset + 32 * (elem + len - 1) + 24 + 8 ≤ 2 ^ 64 ∧
      ReadSafe m a (a.desc + (D m a).fieldsOffset + 32 * (elem + len - 1) + 24) := by
  have ap := ent.2.2.2.2.2.2.2.1.1
  have dF := F.dF
  have fe := F.fieldsEnd
  have fo := F.foA
  have dA := F.dA
  refine ⟨by omega, ?_⟩
  refine rs_of (B := a.desc) (n := (D m a).size) (by omega) (by omega) (by omega) F.dF
    (fun p hp => Or.inl (Or.inl hp)) (fun p hp hw => ?_)
  simp only [D] at *; unfold Apart at ap; unfold Within at hp hw; unfold levelSize at hw ap; omega

end Ssz.RISCV64.ssz_value_level
