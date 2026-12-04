import SszProofs.RISCV64.ssz_encode_value.Copy
import SszProofs.Reference.CallSiteEncodeChildReads2
import SszProofs.Reference.CallSiteEncodeChildFields

/-! Facts of the reference entry `entry m a` that the machine proof reads: the bytes of
the descriptor, the slot and the value are in `pubRead` and apart from `cursor.out`; the
node address is node `nodeIndex`; the `Ctx` holds the node and field tables. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.Contract.L0 (slotSpan ApartFromValue)
open Ssz.Proofs.Reference.CallSite.EncodeChild (InSpan)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 2000000

/-- Pub bytes, apart from `cursor.out`. -/
abbrev PubNc (m : Bytes) (a : Args) (x n : Nat) : Prop :=
  ∀ i < n, pubRead m a (addr (x + i)) ∧ ¬Within a.cursor 8 (addr (x + i))

section
variable {m : Bytes} {a : Args} (he : entry m a)
include he

theorem span_nc {p : Crypto.Baseline.Address} (h : slotSpan (D m a) m (nodeIndex m a) (slotRef m a) p) :
    pubRead m a p ∧ ¬Within a.cursor 8 p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hv, -⟩ := id he
  refine ⟨?_, fun hc => hv p h ⟨hc.1, by have := hc.2; omega⟩⟩
  unfold pubRead
  exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem inSpan_pub {x n : Nat} (h : InSpan (D m a) m (nodeIndex m a) (slotRef m a) x n) : PubNc m a x n := by
  intro i hi
  apply span_nc he
  apply h.2
  unfold Within addr; rw [toNat_of (by have := h.1; omega)]; omega

theorem desc_nc {x n : Nat} (hx : a.desc ≤ x) (hn : x + n ≤ a.desc + (descriptorAt m a.desc).size) : PubNc m a x n := by
  obtain ⟨⟨⟨-, hf, -⟩, -⟩, -, -, -, -, -, -, ⟨hap, -⟩, -⟩ := id he
  unfold Fits at hf
  intro i hi
  have e : (addr (x + i)).toNat = x + i := toNat_of (by omega)
  refine ⟨Or.inl ?_, ?_⟩ <;> unfold Within <;> rw [e]
  · omega
  · unfold Apart at hap; omega

theorem slot_nc {k : Nat} (hk : k + 8 ≤ 24) : PubNc m a (a.slot + k) 8 := by
  obtain ⟨-, -, -, hf, -, -, -, -, hap, -⟩ := id he
  unfold Fits at hf
  intro i hi
  have e : (addr (a.slot + k + i)).toNat = a.slot + k + i := toNat_of (by omega)
  refine ⟨Or.inr (Or.inr (Or.inl ?_)), ?_⟩ <;> unfold Within <;> rw [e]
  · omega
  · unfold Apart at hap; omega

theorem desc_layout : a.desc % 8 = 0 ∧ a.desc + (descriptorAt m a.desc).size ≤ 2 ^ 64 ∧
    48 ≤ (descriptorAt m a.desc).nodesOffset ∧ (descriptorAt m a.desc).nodesOffset % 8 = 0 ∧
    (descriptorAt m a.desc).nodesOffset + 72 * (descriptorAt m a.desc).nodesCount ≤
      (descriptorAt m a.desc).fieldsOffset ∧ (descriptorAt m a.desc).fieldsOffset % 8 = 0 ∧
    (descriptorAt m a.desc).fieldsOffset + 32 * (descriptorAt m a.desc).fieldsCount ≤ (descriptorAt m a.desc).size := by
  obtain ⟨⟨⟨h8, hf, ho, hoa, hnf, hfa, hff, -⟩, -⟩, -⟩ := id he
  exact ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩

/-- A word of node record `j`. -/
theorem node_nc {j : Nat} (hj : j < (D m a).nodesCount) {k : Nat} (hk : k + 8 ≤ 72) :
    PubNc m a ((D m a).nodeAddr j + k) 8 := by
  obtain ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩ := desc_layout he
  have : 72 * j + 72 ≤ 72 * (D m a).nodesCount := by omega
  apply desc_nc he
  · unfold Descriptor.nodeAddr D; simp only [descriptorAt]; omega
  · unfold Descriptor.nodeAddr D nodeStride at *; simp only [descriptorAt] at *; omega

/-- A word of field record `k`. -/
theorem field_nc {j : Nat} (hj : j < (D m a).fieldsCount) {k : Nat} (hk : k + 8 ≤ 32) :
    PubNc m a ((D m a).fieldAddr j + k) 8 := by
  obtain ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩ := desc_layout he
  have : 32 * j + 32 ≤ 32 * (D m a).fieldsCount := by omega
  apply desc_nc he
  · unfold Descriptor.fieldAddr D; simp only [descriptorAt]; omega
  · unfold Descriptor.fieldAddr D fieldStride at *; simp only [descriptorAt] at *; omega

theorem node_eq : a.node = (D m a).nodeAddr (nodeIndex m a) ∧ nodeIndex m a < (D m a).nodesCount := by
  obtain ⟨-, ⟨j, hj, hn⟩, -⟩ := id he
  have : nodeIndex m a = j := by
    unfold nodeIndex; rw [hn, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  rw [this]; exact ⟨hn, hj⟩

theorem ctx_tables : ctxNodes m a.ctx = a.desc + (D m a).nodesOffset ∧
    ctxFields m a.ctx = a.desc + (D m a).fieldsOffset := by
  obtain ⟨⟨-, -, -, hn, hf, -⟩, -⟩ := id he
  exact ⟨hn, hf⟩

/-- `nodeRec` reads the node record words. -/
theorem nodeRec_words (j : Nat) :
    (nodeRec (D m a) j).kind = u64At m ((D m a).nodeAddr j) ∧
    (nodeRec (D m a) j).length = u64At m ((D m a).nodeAddr j + 8) ∧
    (nodeRec (D m a) j).element = u64At m ((D m a).nodeAddr j + 16) ∧
    (nodeRec (D m a) j).sszSize = u64At m ((D m a).nodeAddr j + 24) ∧
    (nodeRec (D m a) j).memSize = u64At m ((D m a).nodeAddr j + 32) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem slotRef_words : (slotRef m a).p = u64At m a.slot ∧ (slotRef m a).b = u64At m (a.slot + 8) ∧
    (slotRef m a).form = u64At m (a.slot + 16) := ⟨rfl, rfl, rfl⟩

end

end Ssz.RISCV64.ssz_encode_value
