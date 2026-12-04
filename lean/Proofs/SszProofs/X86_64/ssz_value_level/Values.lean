import SszProofs.X86_64.ssz_value_level.Level
import SszProofs.X86_64.ssz_value_level.Reader

/-! The contract facts of an entry that the run needs: the node and its fields, the
`Ctx`, the slot, the `PartRef` and the element node, each readable and below 2^64,
and their loads through memory that changed only inside `level`. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel Ssz.Contract.L0 Ssz.Reference

/-- A variable-size node that is not a container has `value_fixed` 24 (copy of
`DecodeComposes.var_vf24`). -/
theorem var_vf24 {D : Descriptor} (hN : Ssz.X86_64.ssz_value_level.Reader.AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hs : n.sszSize = 0)
    (hk : n.kind = kindByteList ∨ n.kind = kindBitList ∨ n.kind = kindVector ∨ n.kind = kindList) :
    n.valueFixed = 24 := by
  obtain ⟨n', info, hn', hi, hs', _, _, hvf, _⟩ := hN i (Ssz.X86_64.ssz_value_level.Reader.node_lt hn)
  rw [hn] at hn'; cases hn'
  have hi' : Builder.info D (D.nodesCount + 1) i = some info := hi
  rw [Builder.info, hn] at hi'
  simp only [Option.bind_some, bind, pure] at hi'
  rw [hvf]
  rcases hk with hk | hk | hk | hk
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hi'
    cases hi'; rfl
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide),
      if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hi'
    cases hi'; rfl
  all_goals
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := Ssz.X86_64.ssz_value_level.Reader.kind_ne_basic (k := n.kind) (by omega)
    rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_pos (by omega)] at hi'
    simp only [bind, Option.bind_eq_some_iff] at hi'
    obtain ⟨en, _, x, _, hx⟩ := hi'
    split at hx
    · cases hx
      simp only [Builder.finish] at hs' ⊢
      rw [← hs']
      simp [hs]
    · cases hx; rfl

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem valid : DescriptorValid m a.desc := h.entry.1.1
theorem ctxFor : CtxFor m a.ctx a.desc := h.entry.1.2
theorem slotValid : SlotValid (D m a) m (nodeIndex m a) (slotRef m a) := h.entry.2.2.2.2.1
theorem allValid : Ssz.X86_64.ssz_value_level.Reader.AllValid (D m a) := h.valid.2.2.2.2.2.2.2.2.1

/-- The descriptor's records lie inside it, and it lies below 2^64. -/
theorem layout : a.desc + (D m a).size ≤ 2 ^ 64 ∧
    (D m a).nodesOffset + 72 * (D m a).nodesCount ≤ (D m a).size := by
  obtain ⟨_, hfit, _, _, h1, _, h2, _⟩ := h.valid
  exact ⟨hfit, by unfold nodeStride fieldStride at *; simp only [D]; omega⟩

theorem nodeAddr_fit (j : Nat) (hj : j < (D m a).nodesCount) :
    a.desc ≤ (D m a).nodeAddr j ∧ (D m a).nodeAddr j + 72 ≤ a.desc + (D m a).size := by
  have := h.layout.2
  unfold Descriptor.nodeAddr nodeStride
  have : (D m a).base = a.desc := rfl
  constructor
  · omega
  · have : 72 * j + 72 ≤ 72 * (D m a).nodesCount := by omega
    omega

theorem readable_node (j : Nat) (hj : j < (D m a).nodesCount) (k : Nat) (hk : k < 72) :
    readable m a (BitVec.ofNat 64 ((D m a).nodeAddr j + k)) := by
  have f := h.nodeAddr_fit j hj
  have l := h.layout.1
  have e : (D m a).size = (descriptorAt m a.desc).size := rfl
  exact Or.inl (Or.inl (within_of (by rw [← e]; exact l) (by omega) (by omega)))

theorem readable_slot (k : Nat) (hk : k < 32) : readable m a (BitVec.ofNat 64 (a.slot + k)) :=
  Or.inr (Or.inl (within_of h.slotFits (by omega) (by omega)))

theorem ctxFits : a.ctx + 64 ≤ 2 ^ 64 := h.ctxFor.2.1

theorem readable_ctx (k : Nat) (hk : k < 64) : readable m a (BitVec.ofNat 64 (a.ctx + k)) :=
  Or.inl (Or.inr (Or.inl (within_of h.ctxFits (by omega) (by omega))))

theorem ctx_nodes : u64At m a.ctx = a.desc + (D m a).nodesOffset := h.ctxFor.2.2.1

/-- The node argument is node `nodeIndex m a`. -/
theorem node_index : nodeIndex m a < (D m a).nodesCount ∧ a.node = (D m a).nodeAddr (nodeIndex m a) := by
  obtain ⟨j, hj, hn⟩ := h.entry.2.1
  have : nodeIndex m a = j := by
    show (D m a).nodeIndex a.node = j
    rw [hn]; exact Ssz.X86_64.ssz_value_level.Reader.nodeIndex_nodeAddr _ _
  rw [this]; exact ⟨hj, hn⟩

theorem node_some : (D m a).node? (nodeIndex m a) = some (nodeAt m a.node) := by
  unfold Descriptor.node?
  rw [if_pos h.node_index.1, ← h.node_index.2]; rfl

theorem node_eq : ((D m a).node? (nodeIndex m a)).getD default = nodeAt m a.node := by
  rw [h.node_some]; rfl

/-- A load of 8 readable bytes `[x, x + 8)` as the run forms its address. -/
theorem load {M : Mem} (hk : Keep e a M) (x : Nat) (d : Val) (fit : x + d.toNat + 8 ≤ 2 ^ 64)
    (r : ∀ j < 8, readable m a (BitVec.ofNat 64 (x + d.toNat + j))) :
    M.readSize .q (BitVec.ofNat 64 x + d) = BitVec.ofNat 64 (u64At m (x + d.toNat)) := by
  rw [ofNat_add_val]; exact h.read_u64 hk _ fit r

theorem load_node {M : Mem} (hk : Keep e a M) (j : Nat) (hj : j < (D m a).nodesCount) (d : Val)
    (hd : d.toNat + 8 ≤ 72) :
    M.readSize .q (BitVec.ofNat 64 ((D m a).nodeAddr j) + d) =
      BitVec.ofNat 64 (u64At m ((D m a).nodeAddr j + d.toNat)) := by
  have f := h.nodeAddr_fit j hj
  have l := h.layout.1
  exact h.load hk _ d (by omega) (fun k hk => by rw [Nat.add_assoc]; exact h.readable_node j hj _ (by omega))

theorem load_slot {M : Mem} (hk : Keep e a M) (d : Val) (hd : d.toNat + 8 ≤ 32) :
    M.readSize .q (BitVec.ofNat 64 a.slot + d) = BitVec.ofNat 64 (u64At m (a.slot + d.toNat)) := by
  have := h.slotFits
  exact h.load hk _ d (by omega) (fun k hk => by rw [Nat.add_assoc]; exact h.readable_slot _ (by omega))

theorem load_ctx {M : Mem} (hk : Keep e a M) :
    M.readSize .q (BitVec.ofNat 64 a.ctx + 0) = BitVec.ofNat 64 (a.desc + (D m a).nodesOffset) := by
  have := h.ctxFits
  rw [h.load hk _ 0 (by simp; omega) (fun k hk => by simpa using h.readable_ctx k (by omega)), ← h.ctx_nodes]; rfl

end Setup

end Ssz.X86_64.ssz_value_level
