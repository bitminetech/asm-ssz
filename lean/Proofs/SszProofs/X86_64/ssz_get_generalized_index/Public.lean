import SszProofs.X86_64.ssz_get_generalized_index.Equal
import SszProofs.X86_64.ssz_hash_pair.Equal

/-! `Ssz.X86_64.ssz_get_generalized_index.publicTrace`: reads, writes, callees and the
instruction count of two calls with the same public entry state and the same readable
bytes are equal. The access list `allAcc` and the length `allLen` of the whole run read
memory only through the descriptor header, the node and field records, the path header
and the steps, so two memories that agree on the readable bytes give the same lists. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

/-- Two descriptors with the same header and the same node and field records. -/
structure DAgree (D₁ D₂ : Descriptor) : Prop where
  base : D₁.base = D₂.base
  nOff : D₁.nodesOffset = D₂.nodesOffset
  nCnt : D₁.nodesCount = D₂.nodesCount
  fOff : D₁.fieldsOffset = D₂.fieldsOffset
  root : D₁.root = D₂.root
  node : ∀ i < D₁.nodesCount, nodeRec D₁ i = nodeRec D₂ i
  field : ∀ k < D₁.fieldsCount, fieldRec D₁ k = fieldRec D₂ k

namespace DAgree
variable {D₁ D₂ : Descriptor} (g : DAgree D₁ D₂)
include g

theorem nodeAddr_eq' (i : Nat) : D₁.nodeAddr i = D₂.nodeAddr i := by
  unfold Descriptor.nodeAddr; rw [g.base, g.nOff]

theorem fieldAddr_eq' (k : Nat) : D₁.fieldAddr k = D₂.fieldAddr k := by
  unfold Descriptor.fieldAddr; rw [g.base, g.fOff]

theorem st0_eq : st0 D₁ = st0 D₂ := by unfold st0; rw [g.root]

theorem leaf (st : GState) (n : TypeNode) (s : Nat) (hb : ¬n.kind ≤ kindBoolean) (k9 : n.kind ≤ 9)
    (hvl : n.kind = kindVector ∨ n.kind = kindList → n.element < D₁.nodesCount)
    (hct : n.kind = kindContainer → n.element + n.length ≤ D₁.fieldsCount) :
    gindexLeaf D₁ st n s = gindexLeaf D₂ st n s := by
  unfold gindexLeaf
  split_ifs <;> first
    | with_reducible rfl
    | (rw [g.field _ (by have := hct (by assumption); omega)])
    | (dsimp only
       rw [g.node _ (hvl (by
         simp only [kindBoolean, kindContainer, kindVector, kindList, kindByteVector, kindByteList, kindBitVector,
           kindBitList] at *
         omega))])

theorem step (hN : Ssz.Proofs.Reference.MerkleSeq.AllValid D₁) (st : GState) (s : Nat) (l : Bool)
    (hw : st.node < D₁.nodesCount) : asmStep D₁ st s l = asmStep D₂ st s l := by
  obtain ⟨k1, k9, hvl, hct⟩ := node_facts D₁ hN st.node hw
  unfold asmStep
  dsimp only
  rw [← g.node _ hw]
  by_cases hb : (nodeRec D₁ st.node).kind ≤ kindBoolean
  · simp only [hb, if_true]
  · rw [g.leaf st _ s hb k9 hvl (fun hc => (hct hc).1)]

theorem posAcc_eq (hN : Ssz.Proofs.Reference.MerkleSeq.AllValid D₁) (P i s : Nat) (hi : i < D₁.nodesCount)
    (hb : ¬(nodeRec D₁ i).kind ≤ kindBoolean) :
    posAcc P D₁ i s = posAcc P D₂ i s := by
  obtain ⟨k1, k9, hvl, hct⟩ := node_facts D₁ hN i hi
  unfold posAcc
  dsimp only
  rw [← g.node _ hi]
  simp only [← g.nodeAddr_eq', ← g.fieldAddr_eq']
  by_cases hv : (nodeRec D₁ i).kind = kindVector ∨ (nodeRec D₁ i).kind = kindList
  · rw [g.node _ (hvl hv)]
  · split_ifs <;> first
      | with_reducible rfl
      | (exfalso
         simp only [isPacked, kindBoolean, kindContainer, kindVector, kindList] at *
         omega)

theorem posLen_eq (hN : Ssz.Proofs.Reference.MerkleSeq.AllValid D₁) (i s : Nat) (hi : i < D₁.nodesCount)
    (hb : ¬(nodeRec D₁ i).kind ≤ kindBoolean) :
    posLen D₁ i s = posLen D₂ i s := by
  obtain ⟨k1, k9, hvl, hct⟩ := node_facts D₁ hN i hi
  unfold posLen
  dsimp only
  rw [← g.node _ hi]
  by_cases hv : (nodeRec D₁ i).kind = kindVector ∨ (nodeRec D₁ i).kind = kindList
  · rw [g.node _ (hvl hv)]
  · split_ifs <;> first
      | with_reducible rfl
      | (exfalso
         simp only [isPacked, kindBoolean, kindContainer, kindVector, kindList] at *
         omega)

theorem turnAcc_eq (hN : Ssz.Proofs.Reference.MerkleSeq.AllValid D₁) (P S : Nat) (st : GState) (s : Nat) (l : Bool)
    (hw : st.node < D₁.nodesCount) : turnAcc P S D₁ st s l = turnAcc P S D₂ st s l := by
  obtain ⟨k1, k9, hvl, hct⟩ := node_facts D₁ hN st.node hw
  unfold turnAcc
  rw [← g.node _ hw, ← g.nodeAddr_eq']
  by_cases hb : (nodeRec D₁ st.node).kind ≤ kindBoolean
  · simp only [hb, if_true]
  · rw [← g.posAcc_eq hN P st.node s hw hb, g.leaf st _ s hb k9 hvl (fun hc => (hct hc).1)]

theorem turnLen_eq (hN : Ssz.Proofs.Reference.MerkleSeq.AllValid D₁) (st : GState) (s : Nat) (l : Bool)
    (hw : st.node < D₁.nodesCount) : turnLen D₁ st s l = turnLen D₂ st s l := by
  obtain ⟨k1, k9, hvl, hct⟩ := node_facts D₁ hN st.node hw
  unfold turnLen
  rw [← g.node _ hw]
  by_cases hb : (nodeRec D₁ st.node).kind ≤ kindBoolean
  · simp only [hb, if_true]
  · rw [← g.posLen_eq hN st.node s hw hb, g.leaf st _ s hb k9 hvl (fun hc => (hct hc).1)]

theorem walk (hN : Ssz.Proofs.Reference.MerkleSeq.AllValid D₁) (P S : Nat) :
    ∀ (rest : List Nat) (k : Nat) (st : GState), WalkOk D₁ st → (∀ s ∈ rest, s < 2 ^ 64) →
    walkAcc P S D₁ k st rest = walkAcc P S D₂ k st rest ∧ walkLen D₁ st rest = walkLen D₂ st rest ∧
      asmRun D₁ st rest = asmRun D₂ st rest
  | [], _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | s :: rest, k, st, hw, hs => by
    simp only [walkAcc, walkLen, asmRun]
    rw [← g.step hN st s _ hw.1, ← g.turnAcc_eq hN P _ st s _ hw.1, ← g.turnLen_eq hN st s _ hw.1]
    generalize ho : asmStep D₁ st s rest.isEmpty = o
    cases o with
    | next st' =>
      obtain ⟨e1, e2, e3⟩ := walk hN P S rest (k + 1) st'
        (step_ok D₁ hN st st' s (hs s (by simp)) _ hw ho) (fun x hx => hs x (by simp [hx]))
      dsimp only
      exact ⟨by rw [e1], by rw [e2], e3⟩
    | stop _ => exact ⟨rfl, rfl, rfl⟩
    | fail _ => exact ⟨rfl, rfl, rfl⟩

end DAgree

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {m₂ : Bytes}
  (ag : ∀ p, readable m a p → m p = m₂ p)
include h ag

omit h in
theorem u64_agree (x : Nat) (hx : ∀ j < 8, readable m a (nv (x + j))) : u64At m x = u64At m₂ x :=
  ssz_hash_pair.readLE_congr m m₂ x 8 (fun i hi => ag _ (hx i hi))

theorem desc_agree' (x : Nat) (lo : a.type ≤ x) (hi : x + 8 ≤ a.type + (dOf m a).size) : u64At m x = u64At m₂ x :=
  u64_agree ag x (fun j hj => h.desc_readable _ (by omega) (by omega))

omit ag in
theorem field_in32 (k : Nat) (hk : k < (dOf m a).fieldsCount) (off : Nat) (ho : off + 8 ≤ 32) :
    a.type ≤ fieldsBase m a + 32 * k + off ∧ fieldsBase m a + 32 * k + off + 8 ≤ a.type + (dOf m a).size := by
  obtain ⟨h1, h2, h3⟩ := h.layout
  unfold fieldsBase
  unfold nodeStride fieldStride at *
  constructor
  · omega
  · have : 32 * k + 32 ≤ 32 * (dOf m a).fieldsCount := by omega
    omega

theorem dagree : DAgree (dOf m a) (dOf m₂ a) := by
  have lay := h.layout
  unfold descFixed nodeStride fieldStride at lay
  have hd (off : Nat) (ho : off + 8 ≤ 48) : u64At m (a.type + off) = u64At m₂ (a.type + off) :=
    h.desc_agree' ag _ (by omega) (by omega)
  have nOff : (dOf m a).nodesOffset = (dOf m₂ a).nodesOffset := hd 8 (by omega)
  have fOff : (dOf m a).fieldsOffset = (dOf m₂ a).fieldsOffset := hd 24 (by omega)
  refine ⟨rfl, nOff, hd 16 (by omega), fOff, hd 40 (by omega), ?_, ?_⟩
  · intro i hi
    have ad : (dOf m a).nodeAddr i = (dOf m₂ a).nodeAddr i := by
      unfold Descriptor.nodeAddr; rw [nOff]; rfl
    have gn (off : Nat) (ho : off + 8 ≤ 72) :
        u64At m ((dOf m a).nodeAddr i + off) = u64At m₂ ((dOf m a).nodeAddr i + off) := by
      rw [nodeAddr_eq]
      exact h.desc_agree' ag _ (h.node_in i hi off ho).1 (h.node_in i hi off ho).2
    have g0 := gn 0 (by omega)
    rw [Nat.add_zero] at g0
    show nodeAt m ((dOf m a).nodeAddr i) = nodeAt m₂ ((dOf m₂ a).nodeAddr i)
    rw [← ad]
    unfold nodeAt
    rw [g0, gn 8 (by omega), gn 16 (by omega), gn 24 (by omega), gn 32 (by omega), gn 40 (by omega),
      gn 48 (by omega), gn 56 (by omega), gn 64 (by omega)]
  · intro k hk
    have ad : (dOf m a).fieldAddr k = (dOf m₂ a).fieldAddr k := by
      unfold Descriptor.fieldAddr; rw [fOff]; rfl
    have gf (off : Nat) (ho : off + 8 ≤ 32) :
        u64At m ((dOf m a).fieldAddr k + off) = u64At m₂ ((dOf m a).fieldAddr k + off) := by
      rw [fieldAddr_eq]
      exact h.desc_agree' ag _ (h.field_in32 k hk off ho).1 (h.field_in32 k hk off ho).2
    have g0 := gf 0 (by omega)
    rw [Nat.add_zero] at g0
    show fieldAt m ((dOf m a).fieldAddr k) = fieldAt m₂ ((dOf m₂ a).fieldAddr k)
    rw [← ad]
    unfold fieldAt
    rw [g0, gf 8 (by omega), gf 16 (by omega), gf 24 (by omega)]

theorem cnt_agree : cnt m a = cnt m₂ a :=
  u64_agree ag _ (fun j hj => h.path_readable _ (by omega) (by omega))

theorem stepsBase_agree : stepsBase m a = stepsBase m₂ a := by
  have : pathOffset m a.path = pathOffset m₂ a.path :=
    u64_agree ag _ (fun j hj => h.path_readable _ (by omega) (by omega))
  unfold stepsBase; rw [this]

theorem stepsOf_agree : stepsOf m a = stepsOf m₂ a := by
  show (List.range (cnt m a)).map (stepAt m a) = (List.range (cnt m₂ a)).map (stepAt m₂ a)
  rw [← h.cnt_agree ag]
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  unfold stepAt
  rw [← h.stepsBase_agree ag]
  exact u64_agree ag _ (fun j hj => h.step_readable k hk j hj)

theorem walk_agree :
    walkAcc (sp e) (stepsBase m a) (dOf m a) 0 (st0 (dOf m a)) (stepsOf m a) =
        walkAcc (sp e) (stepsBase m a) (dOf m₂ a) 0 (st0 (dOf m a)) (stepsOf m a) ∧
      walkLen (dOf m a) (st0 (dOf m a)) (stepsOf m a) = walkLen (dOf m₂ a) (st0 (dOf m a)) (stepsOf m a) ∧
      asmRun (dOf m a) (st0 (dOf m a)) (stepsOf m a) = asmRun (dOf m₂ a) (st0 (dOf m a)) (stepsOf m a) :=
  (h.dagree ag).walk (allValid h.dvalid) _ _ _ 0 _
    ⟨h.dvalid.2.2.2.2.2.2.2.1, show (1 : Nat) < 2 ^ 64 by decide, fun _ => le_refl 1⟩
    (fun s hs => by
      simp only [stepsOf, List.mem_map] at hs
      obtain ⟨i, -, rfl⟩ := hs
      exact u64_lt _ _)

theorem runOf_agree : runOf m a = runOf m₂ a := by
  show asmRun (dOf m a) (st0 (dOf m a)) (stepsOf m a) = asmRun (dOf m₂ a) (st0 (dOf m₂ a)) (stepsOf m₂ a)
  rw [← (h.dagree ag).st0_eq, ← h.stepsOf_agree ag]
  exact (h.walk_agree ag).2.2

theorem allAcc_agree {e₂ : Env} (hr : e.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp) :
    allAcc e m a = allAcc e₂ m₂ a := by
  have spE : sp e₂ = sp e := by show (e₂.cpu.regs.get .rsp).toNat - 88 = (e.cpu.regs.get .rsp).toNat - 88; rw [hr]
  unfold allAcc
  rw [spE, ← hr, ← h.runOf_agree ag, ← (h.dagree ag).st0_eq, ← h.stepsOf_agree ag, ← h.stepsBase_agree ag,
    ← (h.walk_agree ag).1]

theorem allLen_agree : allLen m a = allLen m₂ a := by
  unfold allLen
  rw [← h.runOf_agree ag, ← (h.dagree ag).st0_eq, ← h.stepsOf_agree ag, ← (h.walk_agree ag).2.1]

end Setup

/-- `ssz_get_generalized_index` on x86-64: reads, writes, callees and the instruction
count are the same for two entries with the same public state and the same readable
bytes. -/
theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ entry₁ entry₂ adm₁ adm₂ same agree ex₁ ex₂
  have h₁ := setup_of entry₁ adm₁
  have h₂ := setup_of entry₂ adm₂
  obtain ⟨hl, hb, -, hr, -, -⟩ := same
  have ag : ∀ p, readable m₁ a p → m₁ p = m₂ p := fun p hp => agree p hp id
  obtain ⟨t₁, g₁, run₁, cl₁, acc₁, len₁, -, nc₁, -⟩ := whole h₁
  obtain ⟨t₂, g₂, run₂, cl₂, acc₂, len₂, -, nc₂, -⟩ := whole h₂
  obtain ⟨u₁, ru₁, cu₁, rfl⟩ := ex₁
  obtain ⟨u₂, ru₂, cu₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ ru₁ cu₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ ru₂ cu₂
  have hA : accessList (observe e₁.cpu (t₁.map Prod.snd)) = accessList (observe e₂.cpu (t₂.map Prod.snd)) := by
    rw [acc₁, acc₂, h₁.allAcc_agree ag hr]
  refine ⟨dataBytes_congr hl hr hb hA false, dataBytes_congr hl hr hb hA true, ?_, ?_⟩
  · show Machine.calls e₁.link _ = Machine.calls e₂.link _
    rw [calls_nil _ _ nc₁, calls_nil _ _ nc₂]
  · show t₁.length = t₂.length
    rw [len₁, len₂, h₁.allLen_agree ag]

end Ssz.X86_64.ssz_get_generalized_index
