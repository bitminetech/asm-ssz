import SszProofs.Reference.DecodeComposesConsume

/-!
`DecodeComposes`, label 41: pass 1 over a container's fields (`decFixedPass`) is
v0.1.0 `container.py` reading the fixed part (`V010.readFields`): a fixed field read
in place, a variable field's offset read as 4 bytes (TRUNCATED).
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes

variable {D : Descriptor} {m : Memory} {e pos0 F : Nat}

/-- Two lists related entry by entry. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

/-- The offsets of the variable fields, the fixed part starting at `a`. -/
def varOffs (D : Descriptor) (m : Memory) (a : Nat) : List TypeField → List Nat
  | [] => []
  | f :: rest => (if fieldVariable f then [u32At m a] else []) ++ varOffs D m (a + EncodeComposes.fw D f) rest

/-- A field record of container node `i` and its EthLib type. -/
def FieldOk (D : Descriptor) (i g : Nat) (f : TypeField) (d : Desc) : Prop :=
  D.desc g f.node = some d ∧ d.wellFormed = .ok () ∧ i < f.node ∧ f.node < D.nodesCount ∧
    fieldVariable f = decide ((nodeRec D f.node).sszSize = 0)

/-- A slot of the fixed part: none for a variable field, the value and its image for
a fixed field. -/
def SlotOk (D : Descriptor) (f : TypeField) : Option Value → Prop
  | none => fieldVariable f = true
  | some x => fieldVariable f = false ∧ ∃ img, ImgF D f.node x img ∧ img.size = (nodeRec D f.node).memSize

theorem fixedPass_cons (child : DecChild) (v e : Nat) (f : TypeField) (fs : List TypeField) (st : DState) :
    decFixedPass D child v e (f :: fs) st =
      match (if fieldVariable f then
          (if e < st.pos + 4 then .error Status.TRUNCATED else .ok { st with pos := st.pos + 4 })
        else child f.node ⟨v + f.memOffset, v, formPlace⟩ (nodeRec D f.node).sszSize st : Except Nat DState) with
      | .error c => .error c
      | .ok st' => decFixedPass D child v e fs st' := by
  unfold decFixedPass
  rw [List.foldlM_cons]
  cases (if fieldVariable f then
          (if e < st.pos + 4 then .error Status.TRUNCATED else .ok { st with pos := st.pos + 4 })
        else child f.node ⟨v + f.memOffset, v, formPlace⟩ (nodeRec D f.node).sszSize st : Except Nat DState) <;> rfl

theorem fixed_pass (hN : MerkleSeq.AllValid D) (hW : WalkOk D m e pos0 F) (i g : Nat)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (v : Nat) :
    ∀ (fs : List TypeField) (ds : List Desc), All2 (FieldOk D i g) fs ds →
      ∀ (rel : Nat) (st : DState), st.pos = pos0 + rel → rel ≤ e - pos0 →
        match V010.readFields ds (dat m pos0 e) rel with
        | .error c => decFixedPass D (decWalk D m e F) v e fs st = .error c
        | .ok (slots, offsets, nr, q) => ∃ st1, decFixedPass D (decWalk D m e F) v e fs st = .ok st1 ∧
            st1.pos = pos0 + q ∧ q ≤ e - pos0 ∧ st1.next = st.next ∧ q = rel + nr ∧
            nr = (fs.map (EncodeComposes.fw D)).sum ∧ offsets = varOffs D m (pos0 + rel) fs ∧
            All2 (SlotOk D) fs slots
  | [], [], .nil, rel, st, hpos, hrel => by
    rw [V010.readFields]
    exact ⟨st, rfl, by omega, hrel, rfl, by omega, rfl, rfl, .nil⟩
  | f :: fs, d :: ds, .cons hfd hrest, rel, st, hpos, hrel => by
    obtain ⟨hd, hwd, hif, hfN, hvar⟩ := hfd
    have hfix := desc_fixed D hN g f.node d hd hwd
    rw [V010.readFields, fixedPass_cons]
    by_cases h0 : (nodeRec D f.node).sszSize = 0
    · -- a variable field: its offset
      have hv : fieldVariable f = true := by rw [hvar]; simpa using h0
      rw [hfix, h0]
      simp only [szOf, if_true, hv]
      rw [read_eq]
      by_cases h4 : rel + 4 ≤ e - pos0
      · rw [if_pos h4, if_neg (by omega)]
        dsimp only
        have ih := fixed_pass hN hW i g hF v fs ds hrest (rel + 4) { st with pos := st.pos + 4 }
          (by simp [hpos]; omega) h4
        cases hr : V010.readFields ds (dat m pos0 e) (rel + 4) with
        | error c => rw [hr] at ih; simp only [Except.map]; exact ih
        | ok r =>
          obtain ⟨slots, offs', nr, q⟩ := r
          rw [hr] at ih
          obtain ⟨st1, h1, hp1, hq, hn1, hqr, hnr, hoff, hsl⟩ := ih
          simp only [Except.map]
          refine ⟨st1, h1, hp1, hq, hn1, by omega, ?_, ?_, .cons hv hsl⟩
          · rw [hnr]; simp [EncodeComposes.fw, EncodeComposes.headOf, h0]
          · rw [hoff, leNat_bytesAt]
            simp only [varOffs, hv, if_true, EncodeComposes.fw, EncodeComposes.headOf, h0]
            rw [show pos0 + (rel + 4) = pos0 + rel + 4 by omega]
            rfl
      · rw [if_neg h4, if_pos (by omega)]
    · -- a fixed field: decoded in place
      have hv : fieldVariable f = false := by rw [hvar]; simpa using h0
      rw [hfix]
      simp only [szOf, if_neg h0, hv, Bool.false_eq_true, if_false]
      have hc := hW f.node ⟨v + f.memOffset, v, formPlace⟩ (nodeRec D f.node).sszSize rel g st d hfN
        (by unfold needW; simp only [if_true]; omega) (Or.inl rfl) hd hwd hpos hrel
      cases hr : V010.deser d (dat m pos0 e) rel (nodeRec D f.node).sszSize with
      | error c => rw [hr] at hc; simp only [Res] at hc; rw [hc]
      | ok vp =>
        obtain ⟨x, p⟩ := vp
        rw [hr] at hc
        obtain ⟨st', h1, hp1, hpl, haft⟩ := hc
        unfold After at haft
        rw [if_pos rfl, if_pos h0] at haft
        obtain ⟨hn', img, himg, hsize⟩ := haft
        have hcons := (consumes d (nodeRec D f.node).sszSize (by rw [hfix]; simp [szOf, h0]) _ _ _ _ _ hr).1
        rw [h1]
        dsimp only
        have ih := fixed_pass hN hW i g hF v fs ds hrest p st' hp1 hpl
        cases hr2 : V010.readFields ds (dat m pos0 e) p with
        | error c => rw [hr2] at ih; simp only [Except.map]; exact ih
        | ok r =>
          obtain ⟨slots, offs', nr, q⟩ := r
          rw [hr2] at ih
          obtain ⟨st1, h2, hp2, hq, hn2, hqr, hnr, hoff, hsl⟩ := ih
          simp only [Except.map]
          refine ⟨st1, h2, hp2, hq, by rw [hn2, hn'], by omega, ?_, ?_, .cons ⟨hv, img, himg, hsize⟩ hsl⟩
          · rw [hnr]; simp [EncodeComposes.fw, EncodeComposes.headOf, h0]
          · rw [hoff, hcons]
            simp only [varOffs, hv, Bool.false_eq_true, if_false, List.nil_append, EncodeComposes.fw,
              EncodeComposes.headOf, h0]
            rw [show pos0 + (rel + (nodeRec D f.node).sszSize) = pos0 + rel + (nodeRec D f.node).sszSize by omega]

end Ssz.Proofs.Reference.DecodeComposes
