import SszProofs.Reference.DecodeStoresContSt

/-!
The images of a container as the folds `fix_fold` and `var_fold_map` describe them, and
the bytes below the first field.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor}

theorem imgF_cont_eq (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindContainer)
    (hs : n.sszSize ≠ 0) (fs : List TypeField) (hfs : D.fieldsOf n = some fs) (slots : List (Option Value))
    (imgs : List (Nat × Image))
    (himgs : ∀ G, 2 * (D.nodesCount - i) ≤ G → (fs.zip (slots.map (·.getD default))).mapM (fixStep D G) = some imgs) :
    ImgF D i (.seq (slots.map (·.getD default)))
      (imgs.foldl (fun acc (p : Nat × Image) => acc.placeImage p.1 p.2) (Image.zeros n.memSize)) := by
  intro G hG
  obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
  have hf := himgs G' (by omega)
  have hfs' : (fun x : TypeField × Value => (fixedImage D G' x.fst.node x.snd).bind fun img =>
      some (x.fst.memOffset, img)) = fixStep D G' := by
    funext ⟨f, x⟩; rfl
  simp [fixedImage, hn, hs, hk, hfs, show ¬kindContainer = kindVector by decide]
  rw [hfs', hf]; rfl

theorem imgV_cont_eq (i : Nat) (n : TypeNode) (hn : D.node? i = some n) (hk : n.kind = kindContainer)
    (hs : n.sszSize = 0) (fs : List TypeField) (hfs : D.fieldsOf n = some fs) (xs : List Value) (body : Image)
    (hbody : ∀ G, 2 * (D.nodesCount - i) ≤ G → (fs.zip xs).foldlM (varStep D G) (Image.zeros n.valueFixed) = some body) :
    ImgV D i (.seq xs) (body.place 0 (u64Bytes body.size)) := by
  intro G hG
  have hr := EncodeComposes.nodeRec_of hn
  rw [hr, if_pos hk] at hG
  obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
  have hf := hbody G' (by omega)
  have hst : varStep D G' = (fun (acc : Image) (x : TypeField × Value) =>
      (D.node? x.fst.node).bind fun c =>
        if c.sszSize = 0 then
          (partImage D G' x.fst.node x.snd).bind fun d =>
            some ((acc.place x.fst.memOffset (partRefBytes acc.size d.snd)).append d.fst).pad8
        else (fixedImage D G' x.fst.node x.snd).bind fun img => some (acc.placeImage x.fst.memOffset img)) := by
    funext acc x
    obtain ⟨f, y⟩ := x
    show varStep D G' acc (f, y) = _
    unfold varStep
    dsimp only
    cases D.node? f.node with
    | none => rfl
    | some c =>
      by_cases h0 : c.sszSize = 0
      · cases partImage D G' f.node y with
        | none => simp [h0, bind, pure]
        | some p => simp [h0, bind, pure]
      · cases fixedImage D G' f.node y with
        | none => simp [h0, bind, pure]
        | some p => simp [h0, bind, pure]
  rw [hst] at hf
  simp [varImage, hn, hs, hk, hfs]
  rw [hf]; rfl

/-! ## Below the first field -/

theorem fixMacc_before (v : Nat) : ∀ (fs : List TypeField) (sl : List (Option Value)) (T : Mp) (p : Nat),
    (∀ f ∈ fs, 8 ≤ f.memOffset) → p < v + 8 → fixMacc D v T fs sl p = T p
  | f :: fs, some x :: sl, T, p, h8, hp => by
    simp only [fixMacc]
    rw [fixMacc_before v fs sl _ p (fun g hg => h8 g (List.mem_cons_of_mem _ hg)) hp]
    unfold orM
    rw [imgT_lt _ _ _ (by have := h8 f (List.mem_cons_self ..); omega)]; rfl
  | _ :: fs, none :: sl, T, p, h8, hp => by
    simp only [fixMacc]; exact fixMacc_before v fs sl T p (fun g hg => h8 g (List.mem_cons_of_mem _ hg)) hp
  | [], _, T, p, _, _ => by simp [fixMacc]
  | _ :: _, [], T, p, _, _ => by simp [fixMacc]

theorem varMacc_before (v : Nat) : ∀ (fs : List TypeField) (xs : List Value) (T : Mp) (nx p : Nat),
    (∀ f ∈ fs, 8 ≤ f.memOffset) → v + 8 ≤ nx → p < v + 8 → varMacc D v T nx fs xs p = T p
  | f :: fs, x :: xs, T, nx, p, h8, hnx, hp => by
    simp only [varMacc]
    rw [varMacc_before v fs xs _ _ p (fun g hg => h8 g (List.mem_cons_of_mem _ hg)) (by omega) hp]
    unfold orM varPiece orM
    rw [imgT_lt _ _ _ (by omega), imgT_lt _ _ _ (by have := h8 f (List.mem_cons_self ..); omega)]; rfl
  | [], _, T, nx, p, _, _, _ => by simp [varMacc]
  | _ :: _, [], T, nx, p, _, _, _ => by simp [varMacc]

end Ssz.Proofs.Reference.DecodeStores
