import SszProofs.X86_64.ssz_active_fields_word.Entry

/-! What a valid progressive container node gives `ssz_active_fields_word`: the field records
`element .. element + length - 1` lie in the field table, and the layout positions of the
contract are the flags words of those records divided by 256. -/
namespace Ssz.X86_64.ssz_active_fields_word
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ActiveFieldsWord Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem mapM_some {α : Type} (f : Nat → Option α) (g : Nat → α) :
    ∀ l : List Nat, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := mapM_some f g l (fun y hy => h y (by simp [hy]))
    simp [List.mapM_cons, h1, h2]

/-- The layout positions of `n` records from the record at `x`: the flags word divided by 256. -/
def pos (m : Bytes) (x : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => (u64At m (x + 24) / 256) :: pos m (x + 32) n

theorem pos_eq (m : Bytes) : ∀ (n x : Nat),
    (List.range n).map (fun k => u64At m (x + 32 * k + 24) / 256) = pos m x n
  | 0, _ => rfl
  | n + 1, x => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, pos, ← pos_eq m n (x + 32)]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [Function.comp]
    rw [show x + 32 * (k + 1) + 24 = x + 32 + 32 * k + 24 by omega]

/-- The data accesses of `n` turns from the record at `x`, as functions of the descriptor bytes. -/
def accP (m : Bytes) (out : Nat) : Nat → Nat → List DataAccess
  | _, 0 => []
  | x, n + 1 =>
    [⟨false, nv x + 0x18, 8⟩, ⟨false, nv out + (nv (u64At m (x + 24)) >>> 8 >>> 3), 1⟩,
     ⟨true, nv out + (nv (u64At m (x + 24)) >>> 8 >>> 3), 1⟩] ++ accP m out (x + 32) n

theorem fieldAddr_add (D : Descriptor) (k j : Nat) : D.fieldAddr (k + j) = D.fieldAddr k + 32 * j := by
  unfold Descriptor.fieldAddr fieldStride; omega

theorem fields_some {D : Descriptor} {i : Nat} (hv : D.NodeValid i) {n : TypeNode} (hn : D.node? i = some n)
    (hk : n.kind = kindContainer) : ∃ fs, D.fieldsOf n = some fs := by
  obtain ⟨n', info, hn', _, _, _, _, _, _, _, _, hcont, _⟩ := hv
  rw [hn] at hn'
  cases hn'
  obtain ⟨_, fs, hfs, _⟩ := hcont hk
  exact ⟨fs, hfs⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The field count of the node. -/
abbrev Ln (m : Bytes) (a : Args) : Nat := u64At m (a.node + 8)
/-- The first field record of the node. -/
abbrev El (m : Bytes) (a : Args) : Nat := u64At m (a.node + 16)

theorem layout : a.desc + (descriptorAt m a.desc).size ≤ 2 ^ 64 ∧ descFixed ≤ (descriptorAt m a.desc).nodesOffset ∧
    (descriptorAt m a.desc).nodesOffset + 72 * (descriptorAt m a.desc).nodesCount ≤
      (descriptorAt m a.desc).fieldsOffset ∧
    (descriptorAt m a.desc).fieldsOffset + 32 * (descriptorAt m a.desc).fieldsCount ≤ (descriptorAt m a.desc).size := by
  obtain ⟨_, hfit, h1, _, h2, _, h3, _⟩ := h.entry.1.1
  exact ⟨hfit, h1, by unfold nodeStride at h2; exact h2, by unfold fieldStride at h3; exact h3⟩

theorem node_valid : ∃ i, i < (D m a).nodesCount ∧ a.node = (D m a).nodeAddr i ∧ (D m a).NodeValid i := by
  obtain ⟨i, hi, he⟩ := h.entry.2.1
  exact ⟨i, hi, he, h.entry.1.1.2.2.2.2.2.2.2.2.1 i hi⟩

/-- The node's 72 bytes lie in the descriptor. -/
theorem node_in : a.desc ≤ a.node ∧ a.node + 72 ≤ a.desc + (descriptorAt m a.desc).size := by
  obtain ⟨i, hi, he, _⟩ := h.node_valid
  have l := h.layout
  have : a.node = a.desc + (descriptorAt m a.desc).nodesOffset + 72 * i := by
    rw [he]; unfold Descriptor.nodeAddr nodeStride; rfl
  have hi' : i < (descriptorAt m a.desc).nodesCount := hi
  omega

theorem node_eq : ∃ i, (D m a).node? i = some (nodeAt m a.node) ∧ (D m a).NodeValid i := by
  obtain ⟨i, hi, he, hv⟩ := h.node_valid
  refine ⟨i, ?_, hv⟩
  unfold Descriptor.node?
  rw [if_pos hi, he]
  rfl

/-- The record count, the first record, the positions. -/
theorem facts :
    1 ≤ Ln m a ∧ El m a + Ln m a ≤ (descriptorAt m a.desc).fieldsCount ∧
    (∀ k < Ln m a, u64At m ((D m a).fieldAddr (El m a) + 32 * k + 24) / 256 < 256) ∧
    positions m a = pos m ((D m a).fieldAddr (El m a)) (Ln m a) := by
  obtain ⟨i, hn, hv⟩ := h.node_eq
  have hk := h.entry.2.2.1
  have hs := h.entry.2.2.2.1
  obtain ⟨hl0, hle⟩ := Descriptor.NodeValid.container_fields hv hn hk
  change 0 < Ln m a at hl0
  change El m a + Ln m a ≤ (D m a).fieldsCount at hle
  obtain ⟨fs, hfs⟩ := fields_some hv hn hk
  have hP := Descriptor.NodeValid.positions hv hn hk hs hfs
  have hrec : (D m a).fieldsOf (nodeAt m a.node) =
      some ((List.range (Ln m a)).map fun k => fieldAt m ((D m a).fieldAddr (El m a + k))) := by
    unfold Descriptor.fieldsOf
    apply mapM_some
    intro k hk'
    have hk2 : El m a + k < (D m a).fieldsCount := by have hk3 : k < Ln m a := List.mem_range.1 hk'; omega
    show (D m a).field? (El m a + k) = _
    simp [Descriptor.field?, hk2]
    rfl
  have hfs' : fs = (List.range (Ln m a)).map fun k => fieldAt m ((D m a).fieldAddr (El m a + k)) :=
    Option.some.inj (hfs.symm.trans hrec)
  have hpos : positions m a =
      (List.range (Ln m a)).map fun k => u64At m ((D m a).fieldAddr (El m a) + 32 * k + 24) / 256 := by
    unfold positions Descriptor.positionsOf
    rw [hrec]
    simp only [Option.getD_some, List.map_map]
    apply List.map_congr_left
    intro k _
    simp only [Function.comp, TypeField.position, fieldAt, fieldPositionShift, fieldAddr_add]
  refine ⟨hl0, hle, ?_, by rw [hpos, pos_eq]⟩
  intro k hk'
  have mem : (fieldAt m ((D m a).fieldAddr (El m a + k))).position ∈ fs.map TypeField.position := by
    rw [hfs']
    exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨k, List.mem_range.2 hk', rfl⟩, rfl⟩
  have := hP.2 _ mem
  simp only [TypeField.position, fieldAt, fieldPositionShift, fieldAddr_add] at this
  simpa using this

end Setup

end Ssz.X86_64.ssz_active_fields_word
