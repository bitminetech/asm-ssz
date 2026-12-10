import SszProofs.RISCV64.ssz_get_generalized_index.Equal

/-! The contract memory restricted to the readable bytes, for the public-trace theorem:
two memories that agree on the readable bytes have the same restriction, and the
machine facts hold with the restriction as public data. -/

namespace Ssz.RISCV64.ssz_get_generalized_index

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.Contract.GetGeneralizedIndex
open Ssz.RISCV64.GG

open Classical in
/-- The readable bytes of `m`, and 0 elsewhere. -/
noncomputable def mask (m : Bytes) (a : Args) : Bytes := fun p => if readable m a p then m p else 0

theorem u64_agree {m₁ m₂ : Bytes} {x : Nat}
    (h : ∀ i, i < 8 → m₁ (BitVec.ofNat 64 (x + i)) = m₂ (BitVec.ofNat 64 (x + i))) : u64At m₁ x = u64At m₂ x := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [u64At, readLE, byteAt, addr, Nat.add_assoc] at *
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

section
variable {m V : Bytes} {a : Args} (b : Addr)

/-- `V` agrees with `m` on every field the loop reads. -/
def Agree (m V : Bytes) (a : Args) (b : Addr) : Prop := ∀ q, ReadQ (pubOf b m a) q → u64At V q = u64At m q

theorem hdr_rq (ent : entry m a) {k : Nat} (hk : k ≤ 40) : ReadQ (pubOf b m a) (a.type + k) := by
  obtain ⟨⟨-, -, no, -, nf, -, fs, -⟩, -⟩ := ent
  left; unfold pubOf Pub.D; simp only; unfold descFixed at no; omega

theorem path_rq (ent : entry m a) {k : Nat} (hk : k ≤ 16) : ReadQ (pubOf b m a) (a.path + k) := by
  right; left; unfold pubOf; simp only; omega

theorem desc_eq (ent : entry m a) (hU : Agree m V a b) :
    (pubOf b V a).D = { (pubOf b m a).D with mem := V } := by
  have e0 := hU _ (hdr_rq b ent (k := 0) (by omega))
  have e8 := hU _ (hdr_rq b ent (k := 8) (by omega))
  have e16 := hU _ (hdr_rq b ent (k := 16) (by omega))
  have e24 := hU _ (hdr_rq b ent (k := 24) (by omega))
  have e32 := hU _ (hdr_rq b ent (k := 32) (by omega))
  have e40 := hU _ (hdr_rq b ent (k := 40) (by omega))
  simp only [Nat.add_zero] at e0
  simp only [pubOf, Pub.D, descriptorAt, e0, e8, e16, e24, e32, e40]

theorem node_rq (ent : entry m a) {i k : Nat} (hi : i < (pubOf b m a).D.nodesCount) (hk : k ≤ 64) :
    ReadQ (pubOf b m a) ((pubOf b m a).D.nodeAddr i + k) := by
  obtain ⟨⟨-, -, no, -, nf, -, fs, -⟩, -⟩ := ent
  left
  show a.type ≤ a.type + (descriptorAt m a.type).nodesOffset + 72 * i + k ∧
    a.type + (descriptorAt m a.type).nodesOffset + 72 * i + k + 8 ≤ a.type + (descriptorAt m a.type).size
  have hi' : i < (descriptorAt m a.type).nodesCount := hi
  have := Nat.mul_le_mul_left 72 (show i + 1 ≤ (descriptorAt m a.type).nodesCount by omega)
  unfold nodeStride at nf
  constructor <;> omega

theorem field_rq (ent : entry m a) {j k : Nat} (hj : j < (pubOf b m a).D.fieldsCount) (hk : k ≤ 24) :
    ReadQ (pubOf b m a) ((pubOf b m a).D.fieldAddr j + k) := by
  obtain ⟨⟨-, -, no, -, nf, -, fs, -⟩, -⟩ := ent
  left
  show a.type ≤ a.type + (descriptorAt m a.type).fieldsOffset + 32 * j + k ∧
    a.type + (descriptorAt m a.type).fieldsOffset + 32 * j + k + 8 ≤ a.type + (descriptorAt m a.type).size
  have hj' : j < (descriptorAt m a.type).fieldsCount := hj
  have := Nat.mul_le_mul_left 32 (show j + 1 ≤ (descriptorAt m a.type).fieldsCount by omega)
  unfold fieldStride at fs
  constructor <;> omega

theorem node_eq (ent : entry m a) (hU : Agree m V a b) {i : Nat} (hi : i < (pubOf b m a).D.nodesCount) :
    nodeRec (pubOf b V a).D i = nodeRec (pubOf b m a).D i := by
  have q : ∀ k, k ≤ 64 → u64At V ((pubOf b m a).D.nodeAddr i + k) = u64At m ((pubOf b m a).D.nodeAddr i + k) :=
    fun k hk => hU _ (node_rq b ent hi hk)
  have q0 := q 0 (by omega)
  rw [Nat.add_zero] at q0
  rw [desc_eq b ent hU]
  show nodeAt V ((pubOf b m a).D.nodeAddr i) = nodeAt m ((pubOf b m a).D.nodeAddr i)
  unfold nodeAt
  rw [q0, q 8 (by omega), q 16 (by omega), q 24 (by omega), q 32 (by omega), q 40 (by omega), q 48 (by omega),
    q 56 (by omega), q 64 (by omega)]

theorem field_eq (ent : entry m a) (hU : Agree m V a b) {j : Nat} (hj : j < (pubOf b m a).D.fieldsCount) :
    fieldRec (pubOf b V a).D j = fieldRec (pubOf b m a).D j := by
  have q : ∀ k, k ≤ 24 → u64At V ((pubOf b m a).D.fieldAddr j + k) = u64At m ((pubOf b m a).D.fieldAddr j + k) :=
    fun k hk => hU _ (field_rq b ent hj hk)
  have q0 := q 0 (by omega)
  rw [Nat.add_zero] at q0
  rw [desc_eq b ent hU]
  show fieldAt V ((pubOf b m a).D.fieldAddr j) = fieldAt m ((pubOf b m a).D.fieldAddr j)
  unfold fieldAt
  rw [q0, q 8 (by omega), q 16 (by omega), q 24 (by omega)]

theorem pathHdr_eq (ent : entry m a) (hU : Agree m V a b) :
    pathSize V a.path = pathSize m a.path ∧ pathOffset V a.path = pathOffset m a.path ∧
      pathCount V a.path = pathCount m a.path := by
  have e0 := hU _ (path_rq b ent (k := 0) (by omega))
  simp only [Nat.add_zero] at e0
  exact ⟨e0, hU _ (path_rq b ent (k := 8) (by omega)), hU _ (path_rq b ent (k := 16) (by omega))⟩

theorem readQ_eq (ent : entry m a) (hU : Agree m V a b) (q : Nat) :
    ReadQ (pubOf b V a) q ↔ ReadQ (pubOf b m a) q := by
  obtain ⟨-, h1, h2⟩ := pathHdr_eq b ent hU
  unfold ReadQ Pub.p0 Pub.cnt
  rw [desc_eq b ent hU]
  simp only [pubOf] at *
  rw [h1, h2]

theorem good_transfer (ent : entry m a) (hU : Agree m V a b) : Good (pubOf b V a) := by
  have g := good_of b ent
  obtain ⟨h0, h1, h2⟩ := pathHdr_eq b ent hU
  have dD := desc_eq b ent hU
  have nc : (pubOf b V a).D.nodesCount = (pubOf b m a).D.nodesCount := by rw [dD]
  have fc : (pubOf b V a).D.fieldsCount = (pubOf b m a).D.fieldsCount := by rw [dD]
  obtain ⟨dA, dF, no, noA, nf, foA, fs, root, nodes, pA, pO, pOA, pS, pF, gA, gF⟩ := g
  refine ⟨dA, by rw [dD]; exact dF, by rw [dD]; exact no, by rw [dD]; exact noA, by rw [dD]; exact nf,
    by rw [dD]; exact foA, by rw [dD]; exact fs, by rw [dD]; exact root, ?_, pA,
    by simp only [pubOf] at *; rw [h1]; exact pO, by simp only [pubOf] at *; rw [h1]; exact pOA,
    by unfold Pub.cnt; simp only [pubOf] at *; rw [h1, h2, h0]; exact pS,
    by simp only [pubOf] at *; rw [h0]; exact pF, gA, gF⟩
  intro i hi
  rw [nc] at hi
  obtain ⟨lt, kd, sq, ct, sp⟩ := nodes i hi
  have ne := node_eq b ent hU hi
  refine ⟨by rw [nc]; exact lt, by rw [ne]; exact kd, ?_, ?_, by rw [ne]; exact sp⟩
  · rw [ne, nc]; exact sq
  · rw [ne, fc]
    intro h9
    obtain ⟨hf, hn⟩ := ct h9
    refine ⟨hf, fun j hj => ?_⟩
    rw [field_eq b ent hU (by omega), nc]
    exact hn j hj

/-- The restriction agrees with `m` on every field the loop reads. -/
theorem agree_mask (ent : entry m a) : Agree m (mask m a) a b := by
  intro q hq
  apply u64_agree
  intro i hi
  simp only [mask, if_pos ((readQ_facts ent b q hq).2 i hi)]

end

/-- Two memories that agree on the readable bytes have the same restriction. -/
theorem mask_same {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) : mask m₁ a = mask m₂ a := by
  have hU : Agree m₁ m₂ a 0 := fun q hq => (u64_agree fun i hi => agree _ ((readQ_facts ent₁ 0 q hq).2 i hi)).symm
  have dD := desc_eq 0 ent₁ hU
  obtain ⟨h0, h1, h2⟩ := pathHdr_eq 0 ent₁ hU
  have hr : ∀ p, readable m₁ a p ↔ readable m₂ a p := by
    intro p
    have sz : (descriptorAt m₂ a.type).size = (descriptorAt m₁ a.type).size := by
      have := congrArg Descriptor.size dD; simpa [pubOf, Pub.D] using this
    unfold readable descriptorBytes
    rw [sz, h1, h2]
  funext p
  unfold mask
  by_cases h : readable m₁ a p
  · rw [if_pos h, if_pos ((hr p).mp h), agree p h]
  · rw [if_neg h, if_neg (fun h' => h ((hr p).mpr h'))]


end Ssz.RISCV64.ssz_get_generalized_index
