import SszProofs.Reference.DecodeStoresContImg

/-!
The byte map of a variable-size container's body (`varImage` before its size header):
the variable fields' parts and `PartRef`s (`varMacc`) over the fixed fields' images
(`fixMacc`).
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor}

/-- `X` over `V` over `F` is `V` over `X` over `F` when `V` holds nothing where `X` does. -/
theorem orM_comm3 (X V F : Mp) (lo hi : Nat) (hV : Vanish V lo hi) (hX : ∀ p, (p < lo ∨ hi ≤ p) → X p = none)
    (p : Nat) : orM X (orM V F) p = orM V (orM X F) p := by
  unfold orM
  by_cases h : lo ≤ p ∧ p < hi
  · rw [hV p h.1 h.2]; rfl
  · rw [hX p (by omega)]; rfl

theorem var_fold_map (v VF G i : Nat) :
    ∀ (fs : List TypeField) (slots : List (Option Value)) (bodies : List Value) (acc acc' : Image) (V F : Mp)
      (e : Nat), All2 (SlotG D) fs slots → All2 (BodyG D) (fs.filter fieldVariable) bodies →
      (∀ f ∈ fs, FieldPlace D i VF f) → (∀ f ∈ fs, fieldVariable f = decide ((nodeRec D f.node).sszSize = 0)) →
      (∀ f ∈ fs, 2 * (D.nodesCount - f.node) + 2 ≤ G) → Seq D e fs →
      Good acc → acc.size % 8 = 0 → VF ≤ acc.size → (∀ p, imgT v acc p = orM V F p) →
      Vanish V (v + e) (v + VF) → Vanish F (v + e) (v + VF) →
      (fs.zip (V010.fillVariable slots bodies)).foldlM (varStep D G) acc = some acc' →
      Good acc' ∧ ∀ p, imgT v acc' p =
        orM (varMacc D v V (v + acc.size) (fs.filter fieldVariable) bodies) (fixMacc D v F fs slots) p
  | [], [], bodies, acc, acc', V, F, e, .nil, hb, _, _, _, _, hg, _, _, hT, _, _, hf => by
    rw [V010.fillVariable] at hf
    simp only [List.zip_nil_left, List.foldlM_nil, pure, Option.some.injEq] at hf
    subst hf
    cases hb
    exact ⟨hg, fun p => by rw [hT p]; rfl⟩
  | f :: fs, some x :: slots, bodies, acc, acc', V, F, e, .cons ⟨⟨hv, img, himg, hsize⟩, hgood⟩ hrest, hb,
      hp, hvar, hG, hseq, hg, h8, hvf, hT, hVv, hFv, hf => by
    obtain ⟨c, hc, hoff, _, _⟩ := hp f (List.mem_cons_self ..)
    have hcr := EncodeComposes.nodeRec_of hc
    have hc0 : c.sszSize ≠ 0 := by
      have := hvar f (List.mem_cons_self ..); rw [hv, hcr] at this; simpa using this
    have hb' : All2 (BodyG D) (fs.filter fieldVariable) bodies := by
      simp only [List.filter_cons, hv, Bool.false_eq_true, if_false] at hb; exact hb
    have hio := imgOfF_of himg
    have hgi : Good img := by rw [← hio]; exact hgood x rfl
    have hle : f.memOffset + img.size ≤ acc.size := by rw [hsize, hcr]; omega
    have hpl : (acc.placeImage f.memOffset img).size = acc.size := DecodeComposes.placeImage_size _ _ _ hle
    obtain ⟨hse, hseq'⟩ := hseq
    rw [V010.fillVariable, List.zip_cons_cons, List.foldlM_cons] at hf
    have hstep : varStep D G acc (f, x) = some (acc.placeImage f.memOffset img) := by
      simp [varStep, hc, hc0, himg G (hG f (List.mem_cons_self ..))]
    rw [hstep] at hf
    have hf' : (fs.zip (V010.fillVariable slots bodies)).foldlM (varStep D G) (acc.placeImage f.memOffset img) =
        some acc' := hf
    have hvanA : Vanish (imgT v acc) (v + f.memOffset) (v + f.memOffset + img.size) :=
      fun p h1 h2 => by
        rw [hT p]; unfold orM
        rw [hVv p (by omega) (by rw [hsize, hcr] at h2; omega), hFv p (by omega) (by rw [hsize, hcr] at h2; omega)]
        rfl
    have ih := var_fold_map v VF G i fs slots bodies (acc.placeImage f.memOffset img) acc' V
      (orM (imgT (v + f.memOffset) img) F) (f.memOffset + (nodeRec D f.node).memSize) hrest hb'
      (fun g hg => hp g (List.mem_cons_of_mem _ hg)) (fun g hg => hvar g (List.mem_cons_of_mem _ hg))
      (fun g hg => hG g (List.mem_cons_of_mem _ hg)) hseq' (good_placeImage _ _ _ hg hgi hle)
      (by rw [hpl]; exact h8) (by rw [hpl]; exact hvf)
      (fun p => by
        rw [imgT_placeImage acc img f.memOffset v hg.1 hgi.1 hle hvanA p]
        rw [← orM_comm3 _ V F (v + f.memOffset) (v + f.memOffset + img.size)
          (fun q h1 h2 => hVv q (by omega) (by rw [hsize, hcr] at h2; omega))
          (fun q hq => by
            rcases hq with hq | hq
            · exact imgT_lt img _ q hq
            · exact imgT_ge img hgi.1 _ q hq) p]
        simp only [orM]
        rw [hT p]
        rfl)
      (vanish_mono hVv (by omega))
      (vanish_or (imgT_vanish_after img hgi.1 _ _ _ (by rw [hsize]; omega)) (vanish_mono hFv (by omega))) hf'
    refine ⟨ih.1, fun p => ?_⟩
    rw [ih.2 p, hpl]
    simp only [List.filter_cons, hv, Bool.false_eq_true, if_false, fixMacc, hio]
  | f :: fs, none :: slots, b :: bodies, acc, acc', V, F, e, .cons ⟨hv, _⟩ hrest, hb,
      hp, hvar, hG, hseq, hg, h8, hvf, hT, hVv, hFv, hf => by
    have hv' : fieldVariable f = true := hv
    obtain ⟨c, hc, hoff, _, h16⟩ := hp f (List.mem_cons_self ..)
    have hcr := EncodeComposes.nodeRec_of hc
    have hc0 : c.sszSize = 0 := by
      have := hvar f (List.mem_cons_self ..); rw [hv', hcr] at this; simpa using this.symm
    have hm16 := h16 hc0
    simp only [List.filter_cons, hv', if_true] at hb
    cases hb with
    | cons hpc hb' =>
    obtain ⟨⟨part, count⟩, hpc, hgp⟩ := hpc
    have hpo := partOf_of hpc
    obtain ⟨hse, hseq'⟩ := hseq
    let acc0 := acc.place f.memOffset (partRefBytes acc.size count)
    let acc1 := (acc0.append part).pad8
    have hle0 : f.memOffset + (partRefBytes acc.size count).size ≤ acc.size := by
      rw [DecodeComposes.partRefBytes_size]; omega
    have hsz0 : acc0.size = acc.size := size_place _ _ _ hle0
    have hg0 : Good acc0 := good_place _ _ _ hg hle0
    have hg1 : Good acc1 := good_pad8 _ (good_append _ _ hg0 hgp)
    have hsz1 : acc1.size = acc.size + roundUp8 part.size := by
      simp only [acc1]
      rw [DecodeComposes.pad8_size, DecodeComposes.append_size, hsz0]
      unfold roundUp8; omega
    rw [V010.fillVariable, List.zip_cons_cons, List.foldlM_cons] at hf
    have hstep : varStep D G acc (f, b) = some acc1 := by
      simp [varStep, hc, hc0, hpc G (by split <;> have := hG f (List.mem_cons_self ..) <;> omega), acc1, acc0]
    rw [hstep] at hf
    have hf' : (fs.zip (V010.fillVariable slots bodies)).foldlM (varStep D G) acc1 = some acc' := hf
    have hpiece : ∀ p, imgT v acc1 p = orM (orM (varPiece D v (v + acc.size) f b) V) F p := by
      intro p
      simp only [acc1]
      rw [imgT_pad8 _ (good_append _ _ hg0 hgp).1, imgT_append _ _ hg0.1, hsz0]
      simp only [acc0]
      rw [imgT_place acc f.memOffset _ v hg.1 hle0 p]
      simp only [orM]
      rw [hT p]
      unfold varPiece
      rw [hpo, show v + acc.size - v = acc.size by omega]
      simp only [orM, or_assoc']
    have ih := var_fold_map v VF G i fs slots bodies acc1 acc' (orM (varPiece D v (v + acc.size) f b) V) F
      (f.memOffset + (nodeRec D f.node).memSize) hrest hb'
      (fun g hg => hp g (List.mem_cons_of_mem _ hg)) (fun g hg => hvar g (List.mem_cons_of_mem _ hg))
      (fun g hg => hG g (List.mem_cons_of_mem _ hg)) hseq' hg1
      (by rw [hsz1]; unfold roundUp8; omega) (by rw [hsz1]; omega) hpiece
      (by
        refine vanish_or ?_ (vanish_mono hVv (by omega))
        unfold varPiece
        rw [hpo]
        refine vanish_or (imgT_vanish_before _ _ _ _ (by omega)) ?_
        refine imgT_vanish_after _ (good_data _).1 _ _ _ ?_
        rw [DecodeComposes.data_size, DecodeComposes.partRefBytes_size, hcr, hm16]; omega)
      (vanish_mono hFv (by omega)) hf'
    refine ⟨ih.1, fun p => ?_⟩
    rw [ih.2 p, hsz1]
    simp only [List.filter_cons, hv', if_true, varMacc, fixMacc, hpo]
    rw [show v + (acc.size + roundUp8 part.size) = v + acc.size + roundUp8 part.size by omega]
  | f :: fs, none :: slots, [], acc, acc', V, F, e, .cons hv _, hb, _, _, _, _, _, _, _, _, _, _, _ => by
    have hv' : fieldVariable f = true := hv.1
    simp only [List.filter_cons, hv', if_true] at hb
    cases hb

end Ssz.Proofs.Reference.DecodeStores
