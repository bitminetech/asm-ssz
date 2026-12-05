import SszProofs.Reference.DecodeComposesFields

/-!
`DecodeComposes`, labels 47 and 49: a container's offsets are read at the variable
fields' SSZ offsets; the span checks (`checkSpans` over `varSpans`) are v0.1.0
`offset_table_spans`; the bodies (`decBodies`) are v0.1.0 `_read_bodies`.
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes

variable {D : Descriptor} {m : Memory} {e pos0 F : Nat}

/-- The offsets v0.1.0 read are those at the variable fields' SSZ offsets. -/
theorem varOffs_eq (a : Nat) : ∀ (fs : List TypeField) (c : Nat),
    (∀ k (hk : k < fs.length), fs[k].sszOffset = c + ((fs.take k).map (EncodeComposes.fw D)).sum) →
      varOffs D m (a + c) fs = (fs.filter fieldVariable).map (fun f => u32At m (a + f.sszOffset))
  | [], _, _ => rfl
  | f :: rest, c, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at h0
    have ih := varOffs_eq a rest (c + EncodeComposes.fw D f) (fun k hk => by
      have := h (k + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons] at this
      rw [this]; omega)
    simp only [varOffs]
    rw [← Nat.add_assoc] at ih
    rw [ih, List.filter_cons]
    by_cases hv : fieldVariable f = true
    · simp [hv, h0]
    · simp [hv]

/-- The span checks are `offset_table_spans`. -/
theorem spans_fields (encStart scope : Nat) : ∀ (vfs : List TypeField),
    V010.spans (vfs.map (fun f => u32At m (encStart + f.sszOffset))) scope =
      (checkSpans (varSpans m encStart scope vfs)).map
        (fun _ => (varSpans m encStart scope vfs).map (fun x => x.2.2 - x.2.1))
  | [] => rfl
  | [f] => by
    unfold V010.spans
    simp only [List.map_cons, List.map_nil, V010.spans.go, varSpans, checkSpans, List.isEmpty_nil, if_true]
    by_cases h : scope < u32At m (encStart + f.sszOffset)
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; rfl
  | f :: g :: rest => by
    have ih := spans_fields encStart scope (g :: rest)
    have hvs : varSpans m encStart scope (f :: g :: rest) =
        (f, u32At m (encStart + f.sszOffset), u32At m (encStart + g.sszOffset)) ::
          varSpans m encStart scope (g :: rest) := rfl
    have hne : (varSpans m encStart scope (g :: rest)).isEmpty = false := rfl
    rw [hvs]
    unfold V010.spans at ih ⊢
    simp only [List.map_cons] at ih ⊢
    simp only [V010.spans.go]
    simp only [checkSpans, hne]
    by_cases h : u32At m (encStart + g.sszOffset) < u32At m (encStart + f.sszOffset)
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]
      rw [ih]
      cases checkSpans (varSpans m encStart scope (g :: rest)) with
      | error x => rfl
      | ok u => rfl

/-- The types of the variable fields, picked by the slots v0.1.0 left empty. -/
def pickVar : List (Option Value) → List Desc → List Desc
  | none :: sl, d :: ds => d :: pickVar sl ds
  | some _ :: sl, _ :: ds => pickVar sl ds
  | _, _ => []

/-- `_read_bodies` over the variable fields only. -/
def readVar (data : ByteArray) : List Desc → Nat → List Nat → Except Nat (List Value × Nat)
  | d :: ds, pos, s :: ss =>
    match V010.deser d data pos s with
    | .error f => .error f
    | .ok (v, p) => (readVar data ds p ss).map fun (vs, q) => (v :: vs, q)
  | _, pos, _ => .ok ([], pos)

theorem readBodies_eq (data : ByteArray) : ∀ (slots : List (Option Value)) (ds : List Desc) (p : Nat)
    (ss : List Nat), slots.length = ds.length →
      V010.readBodies ds slots data p ss = readVar data (pickVar slots ds) p ss
  | [], [], p, ss, _ => by unfold V010.readBodies; rfl
  | some x :: sl, d :: ds, p, ss, h => by
    rw [V010.readBodies, readBodies_eq data sl ds p ss (by simpa using h)]
    rfl
  | none :: sl, d :: ds, p, s :: ss, h => by
    rw [V010.readBodies]
    simp only [pickVar, readVar]
    cases V010.deser d data p s with
    | error f => rfl
    | ok vp =>
      obtain ⟨v, q⟩ := vp
      dsimp only
      rw [readBodies_eq data sl ds q ss (by simpa using h)]
  | none :: sl, d :: ds, p, [], h => by
    unfold V010.readBodies; simp only [pickVar, readVar]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

theorem pick_fieldOk (i g : Nat) : ∀ (fs : List TypeField) (ds : List Desc) (slots : List (Option Value)),
    All2 (FieldOk D i g) fs ds → All2 (SlotOk D) fs slots →
      All2 (FieldOk D i g) (fs.filter fieldVariable) (pickVar slots ds)
  | [], [], [], _, _ => .nil
  | f :: fs, d :: ds, none :: sl, .cons h1 h2, .cons h3 h4 => by
    have hv : fieldVariable f = true := h3
    simp only [List.filter_cons, hv, if_true, pickVar]
    exact .cons h1 (pick_fieldOk i g fs ds sl h2 h4)
  | f :: fs, d :: ds, some x :: sl, .cons h1 h2, .cons h3 h4 => by
    have hv : fieldVariable f = false := h3.1
    simp only [List.filter_cons, hv, Bool.false_eq_true, if_false, pickVar]
    exact pick_fieldOk i g fs ds sl h2 h4

theorem all2_length {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, All2 R as bs →
    as.length = bs.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [all2_length h]

/-- The size of the part of `x` at node `j`. -/
def psz (D : Descriptor) (j : Nat) (x : Value) : Nat :=
  ((partImage D (2 * (D.nodesCount - j) + 2) j x).map (·.1.size)).getD 0

theorem psz_of (j : Nat) (x : Value) (pc : Image × Nat) (h : ImgP D j x pc) : psz D j x = pc.1.size := by
  unfold psz
  rw [h _ (by split <;> omega)]
  rfl

/-- The bodies grow `cursor.next` by each part, rounded up to 8. -/
def bodiesNext (D : Descriptor) : List TypeField → List Value → Nat
  | f :: fs, x :: xs => roundUp8 (psz D f.node x) + bodiesNext D fs xs
  | _, _ => 0

theorem decBodies_cons (child : DecChild) (v : Nat) (x : TypeField × Nat × Nat) (sp : List (TypeField × Nat × Nat))
    (st : DState) :
    decBodies child v (x :: sp) st =
      match child x.1.node ⟨v + x.1.memOffset, v, formPlace⟩ (x.2.2 - x.2.1) st with
      | .error c => .error c
      | .ok st' => decBodies child v sp st' := by
  obtain ⟨f, a, b⟩ := x
  unfold decBodies
  rw [List.foldlM_cons]
  dsimp only
  cases child f.node ⟨v + f.memOffset, v, formPlace⟩ (b - a) st <;> rfl

/-- The bodies of the variable fields, each read by a call at fuel `F`. -/
theorem bodies_loop (hW : WalkOk D m e pos0 F) (i g : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (v : Nat) :
    ∀ (sp : List (TypeField × Nat × Nat)) (vds : List Desc),
      All2 (fun x d => FieldOk D i g x.1 d ∧ fieldVariable x.1 = true) sp vds →
      ∀ (rel : Nat) (st : DState), st.pos = pos0 + rel → rel ≤ e - pos0 →
        LRes e pos0 sp.length st (fun _ => True)
          (fun bodies nx => nx = st.next + bodiesNext D (sp.map (·.1)) bodies ∧
            All2 (fun x b => ∃ pc, ImgP D x.1.node b pc) sp bodies)
          (readVar (dat m pos0 e) vds rel (sp.map (fun x => x.2.2 - x.2.1)))
          (decBodies (decWalk D m e F) v sp st)
  | [], [], .nil, rel, st, hpos, hrel => by
    simp only [List.map_nil]
    unfold readVar decBodies
    exact ⟨st, rfl, hpos, hrel, rfl, by simp, by simp [bodiesNext], .nil⟩
  | x :: sp, d :: vds, .cons ⟨⟨hd, hwd, hif, hfN, hvar⟩, hv⟩ hrest, rel, st, hpos, hrel => by
    have h0 : (nodeRec D x.1.node).sszSize = 0 := by
      rw [hv] at hvar; simpa using hvar.symm
    simp only [List.map_cons]
    rw [decBodies_cons]
    unfold readVar
    have hc := hW x.1.node ⟨v + x.1.memOffset, v, formPlace⟩ (x.2.2 - x.2.1) rel g st d hfN
      (by unfold needW; simp only [if_true]; omega) (Or.inl rfl) hd hwd hpos hrel
    cases hr : V010.deser d (dat m pos0 e) rel (x.2.2 - x.2.1) with
    | error c => rw [hr] at hc; simp only [Res] at hc; rw [hc]; rfl
    | ok vp =>
      obtain ⟨b, p⟩ := vp
      rw [hr] at hc
      obtain ⟨st', h1, hp1, hpl, haft⟩ := hc
      unfold After at haft
      rw [if_pos rfl, if_neg (by simpa using h0)] at haft
      obtain ⟨pc, hpc, hn', _⟩ := haft
      rw [h1]
      dsimp only
      have ih := bodies_loop hW i g hF v sp vds hrest p st' hp1 hpl
      cases hr2 : readVar (dat m pos0 e) vds p (sp.map (fun x => x.2.2 - x.2.1)) with
      | error c => rw [hr2] at ih; simp only [LRes] at ih; rw [ih]; rfl
      | ok r =>
        obtain ⟨bs, q⟩ := r
        rw [hr2] at ih
        obtain ⟨st2, h2, hp2, hq, hlen, _, hnx, hall⟩ := ih
        refine ⟨st2, h2, hp2, hq, by simp [hlen], by simp, ?_, .cons ⟨pc, hpc⟩ hall⟩
        show st2.next = st.next + bodiesNext D ((x :: sp).map (·.1)) (b :: bs)
        rw [hnx, hn']
        simp only [List.map_cons, bodiesNext, psz_of x.1.node b pc hpc]
        omega

end Ssz.Proofs.Reference.DecodeComposes
