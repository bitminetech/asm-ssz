import SszProofs.Reference.DecodeStoresVarImg

/-!
Stores of a container's fields: pass 1 (label 41) realizes the fixed fields' images
(`fixMacc`), the bodies (label 49) realize the variable fields' parts and `PartRef`s
(`varMacc`), each over what the stores before them realize.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor} {m : Memory} {e pos0 F : Nat}

theorem fixpass_stores (hN : MerkleSeq.AllValid D) (hW : WalkOk D m e pos0 F) (hS : SOk D m e pos0 F)
    (i g : Nat) (hF : 2 * (D.nodesCount - i) ≤ F + 1) (v : Nat) :
    ∀ (fs : List TypeField) (ds : List Desc), All2 (FieldOk D i g) fs ds →
      ∀ (rel : Nat) (st st1 : DState) (slots : List (Option Value)) (offsets : List Nat) (nr q : Nat),
        st.pos = pos0 + rel → rel ≤ e - pos0 →
        V010.readFields ds (dat m pos0 e) rel = .ok (slots, offsets, nr, q) →
        decFixedPass D (decWalk D m e F) v e fs st = .ok st1 →
        ∃ ws, st1.writes = st.writes ++ ws ∧ All2 (SlotG D) fs slots ∧
          ∀ (T : Mp) (ws0 : List (Nat × ByteArray)), Realizes ws0 T → Realizes (ws0 ++ ws) (fixMacc D v T fs slots)
  | [], [], .nil, rel, st, st1, slots, offsets, nr, q, _, _, hr, hw => by
    rw [V010.readFields] at hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    unfold decFixedPass at hw
    cases hw
    exact ⟨[], by simp, .nil, fun T ws0 h => by simpa [fixMacc] using h⟩
  | f :: fs, d :: ds, .cons hfd hrest, rel, st, st1, slots, offsets, nr, q, hpos, hrel, hr, hw => by
    obtain ⟨hd, hwd, hif, hfN, hvar⟩ := hfd
    have hfix := desc_fixed D hN g f.node d hd hwd
    rw [V010.readFields] at hr
    rw [fixedPass_cons] at hw
    by_cases h0 : (nodeRec D f.node).sszSize = 0
    · have hv : fieldVariable f = true := by rw [hvar]; simpa using h0
      rw [hfix, h0] at hr
      simp only [szOf, if_true] at hr
      rw [read_eq] at hr
      rw [if_pos hv] at hw
      by_cases h4 : rel + 4 ≤ e - pos0
      · rw [if_pos h4] at hr
        rw [if_neg (by omega)] at hw
        simp only at hr hw
        cases hr2 : V010.readFields ds (dat m pos0 e) (rel + 4) with
        | error c => rw [hr2] at hr; cases hr
        | ok r =>
          obtain ⟨sl, of, n', q'⟩ := r
          rw [hr2] at hr
          simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, _⟩ := hr
          obtain ⟨ws, hws, hsl, hreal⟩ := fixpass_stores hN hW hS i g hF v fs ds hrest (rel + 4)
            { st with pos := st.pos + 4 } st1 sl of n' q' (by simp [hpos]; omega) h4 hr2 hw
          refine ⟨ws, hws, .cons ⟨hv, fun x hx => by cases hx⟩ hsl, fun T ws0 h => ?_⟩
          simp only [fixMacc]
          exact hreal T ws0 h
      · rw [if_neg h4] at hr; cases hr
    · have hv : fieldVariable f = false := by rw [hvar]; simpa using h0
      rw [hfix] at hr
      simp only [szOf, if_neg h0] at hr
      rw [if_neg (by rw [hv]; decide)] at hw
      have hc := hW f.node ⟨v + f.memOffset, v, formPlace⟩ (nodeRec D f.node).sszSize rel g st d hfN
        (by unfold needW; simp only [if_true]; omega) (Or.inl rfl) hd hwd hpos hrel
      cases hd1 : V010.deser d (dat m pos0 e) rel (nodeRec D f.node).sszSize with
      | error c => rw [hd1] at hr; cases hr
      | ok vp =>
        obtain ⟨x, p⟩ := vp
        rw [hd1] at hr hc
        simp only at hr
        obtain ⟨st', h1, hp1, hpl, haft⟩ := hc
        unfold After at haft
        rw [if_pos rfl, if_pos h0] at haft
        obtain ⟨_, img, himg, hsize⟩ := haft
        rw [h1] at hw
        simp only at hw
        obtain ⟨ws1, hws1, hsr1⟩ := hS f.node ⟨v + f.memOffset, v, formPlace⟩ _ rel g st d hfN
          (by unfold needW; simp only [if_true]; omega) (Or.inl rfl) hd hwd hpos hrel
          (fun _ h => absurd h h0) x p st' hd1 h1
        unfold SRes at hsr1
        rw [if_pos rfl, if_pos h0] at hsr1
        obtain ⟨g1, r1⟩ := hsr1 img himg
        cases hr2 : V010.readFields ds (dat m pos0 e) p with
        | error c => rw [hr2] at hr; cases hr
        | ok r =>
          obtain ⟨sl, of, n', q'⟩ := r
          rw [hr2] at hr
          simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, _⟩ := hr
          obtain ⟨ws2, hws2, hsl, hreal⟩ := fixpass_stores hN hW hS i g hF v fs ds hrest p st' st1 sl of n' q'
            hp1 hpl hr2 hw
          have hio := imgOfF_of himg
          refine ⟨ws1 ++ ws2, by rw [hws2, hws1, List.append_assoc],
            .cons ⟨⟨hv, img, himg, hsize⟩, fun y hy => by cases hy; rw [hio]; exact g1⟩ hsl, fun T ws0 h => ?_⟩
          simp only [fixMacc]
          rw [hio, ← List.append_assoc]
          exact hreal _ _ (realizes_orM h r1)

theorem bodies_stores (hW : WalkOk D m e pos0 F) (hS : SOk D m e pos0 F) (i g : Nat)
    (hF : 2 * (D.nodesCount - i) ≤ F + 1) (v VF : Nat) :
    ∀ (sp : List (TypeField × Nat × Nat)) (vds : List Desc),
      All2 (fun x d => FieldOk D i g x.1 d ∧ fieldVariable x.1 = true) sp vds →
      (∀ x ∈ sp, x.1.memOffset + 16 ≤ VF) →
      ∀ (rel : Nat) (st st' : DState) (bodies : List Value) (q : Nat), st.pos = pos0 + rel → rel ≤ e - pos0 →
        v + VF ≤ st.next →
        DecodeComposes.readVar (dat m pos0 e) vds rel (sp.map (fun x => x.2.2 - x.2.1)) = .ok (bodies, q) →
        decBodies (decWalk D m e F) v sp st = .ok st' →
        ∃ ws, st'.writes = st.writes ++ ws ∧ All2 (BodyG D) (sp.map (·.1)) bodies ∧
          ∀ (T : Mp) (ws0 : List (Nat × ByteArray)), Realizes ws0 T →
            Realizes (ws0 ++ ws) (varMacc D v T st.next (sp.map (·.1)) bodies)
  | [], [], .nil, _, rel, st, st', bodies, q, _, _, _, hr, hw => by
    simp only [List.map_nil] at hr
    unfold DecodeComposes.readVar at hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    unfold decBodies at hw
    cases hw
    exact ⟨[], by simp, .nil, fun T ws0 h => by simpa [varMacc] using h⟩
  | x :: sp, d :: vds, .cons ⟨⟨hd, hwd, hif, hfN, hvar⟩, hv⟩ hrest, hoff, rel, st, st', bodies, q, hpos, hrel,
      hnx, hr, hw => by
    have h0 : (nodeRec D x.1.node).sszSize = 0 := by rw [hv] at hvar; simpa using hvar.symm
    simp only [List.map_cons] at hr
    unfold DecodeComposes.readVar at hr
    rw [decBodies_cons] at hw
    have hc := hW x.1.node ⟨v + x.1.memOffset, v, formPlace⟩ (x.2.2 - x.2.1) rel g st d hfN
      (by unfold needW; simp only [if_true]; omega) (Or.inl rfl) hd hwd hpos hrel
    have hx16 := hoff x (List.mem_cons_self ..)
    cases hd1 : V010.deser d (dat m pos0 e) (rel) (x.2.2 - x.2.1) with
    | error c => rw [hd1] at hr; cases hr
    | ok vp =>
      obtain ⟨b, p⟩ := vp
      rw [hd1] at hr hc
      simp only at hr
      obtain ⟨st1, h1, hp1, hpl, haft⟩ := hc
      unfold After at haft
      rw [if_pos rfl, if_neg (by simpa using h0)] at haft
      obtain ⟨pc, hpc, hn1, _⟩ := haft
      rw [h1] at hw
      simp only at hw
      obtain ⟨ws1, hws1, hsr1⟩ := hS x.1.node ⟨v + x.1.memOffset, v, formPlace⟩ _ rel g st d hfN
        (by unfold needW; simp only [if_true]; omega) (Or.inl rfl) hd hwd hpos hrel
        (fun _ _ => by dsimp only; omega) b p st1 hd1 h1
      unfold SRes at hsr1
      rw [if_pos rfl, if_neg (by simpa using h0)] at hsr1
      obtain ⟨g1, r1⟩ := hsr1 pc hpc
      cases hr2 : DecodeComposes.readVar (dat m pos0 e) vds p (sp.map (fun x => x.2.2 - x.2.1)) with
      | error c => rw [hr2] at hr; cases hr
      | ok r =>
        obtain ⟨bs, q'⟩ := r
        rw [hr2] at hr
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, _⟩ := hr
        obtain ⟨ws2, hws2, hbl, hreal⟩ := bodies_stores hW hS i g hF v VF sp vds hrest
          (fun y hy => hoff y (List.mem_cons_of_mem _ hy)) p st1 st' bs q' hp1 hpl (by rw [hn1]; omega) hr2 hw
        have hpo := partOf_of hpc
        refine ⟨ws1 ++ ws2, by rw [hws2, hws1, List.append_assoc], .cons ⟨pc, hpc, g1⟩ hbl, fun T ws0 h => ?_⟩
        simp only [List.map_cons, varMacc]
        rw [← List.append_assoc]
        have := hreal _ _ (realizes_orM h r1)
        rw [hn1, ← hpo] at this
        refine realizes_congr this (fun q => ?_)
        rfl

end Ssz.Proofs.Reference.DecodeStores
