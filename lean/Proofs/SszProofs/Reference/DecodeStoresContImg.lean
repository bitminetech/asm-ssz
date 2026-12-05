import SszProofs.Reference.DecodeStoresMaps

/-!
The byte map of a container's image, field by field:

- a fixed-size container: placing the fields' images over zeros gives the fixed fields'
  map (`fix_fold`);
- a variable-size container: the image fold gives the variable fields' parts and
  `PartRef`s over the fixed fields' map (`var_fold_map`).

Both use that the fields lie one after the other (`Seq`), so each field is placed over
bytes that hold nothing yet.
-/
namespace Ssz.Proofs.Reference.DecodeStores

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz Ssz.Proofs.Reference.DecodeComposes

variable {D : Descriptor}

/-- Fields one after the other from `e`. -/
def Seq (D : Descriptor) : Nat → List TypeField → Prop
  | _, [] => True
  | e, f :: fs => e ≤ f.memOffset ∧ Seq D (f.memOffset + (nodeRec D f.node).memSize) fs

theorem seq_of : ∀ (fs : List TypeField) (e : Nat),
    (∀ k (h : k + 1 < fs.length), fs[k].memOffset + (nodeRec D fs[k].node).memSize ≤ fs[k + 1].memOffset) →
    (∀ h : 0 < fs.length, e ≤ fs[0].memOffset) → Seq D e fs
  | [], _, _, _ => trivial
  | f :: fs, e, h1, h2 => by
    refine ⟨h2 (by simp), seq_of fs _ (fun k hk => h1 (k + 1) (by simp; omega)) (fun h => ?_)⟩
    exact h1 0 (by simp; omega)

/-- A fixed field's slot with a good image. -/
def SlotG (D : Descriptor) (f : TypeField) (s : Option Value) : Prop :=
  SlotOk D f s ∧ ∀ x, s = some x → Good (imgOfF D f.node x)

/-- A variable field's body with a good part. -/
def BodyG (D : Descriptor) (f : TypeField) (b : Value) : Prop :=
  ∃ pc, ImgP D f.node b pc ∧ Good pc.1

theorem vanish_or {A B : Mp} {lo hi : Nat} (ha : Vanish A lo hi) (hb : Vanish B lo hi) : Vanish (orM A B) lo hi :=
  fun p h1 h2 => by unfold orM; rw [ha p h1 h2, hb p h1 h2]; rfl

theorem vanish_mono {A : Mp} {lo hi lo' : Nat} (ha : Vanish A lo hi) (h : lo ≤ lo') : Vanish A lo' hi :=
  fun p h1 h2 => ha p (by omega) h2

theorem imgT_vanish_after (img : Image) (hI : img.written.size = img.bytes.size) (a lo hi : Nat)
    (h : a + img.size ≤ lo) : Vanish (imgT a img) lo hi :=
  fun p h1 _ => imgT_ge img hI a p (by omega)

theorem imgT_vanish_before (img : Image) (a lo hi : Nat) (h : hi ≤ a) : Vanish (imgT a img) lo hi :=
  fun p _ h2 => imgT_lt img a p (by omega)

theorem mapM_cons_some {α β : Type} (g : α → Option β) (a : α) (l : List α) (bs : List β)
    (h : (a :: l).mapM g = some bs) : ∃ b bs', g a = some b ∧ l.mapM g = some bs' ∧ bs = b :: bs' := by
  rw [List.mapM_cons] at h
  cases ha : g a with
  | none => simp [ha] at h
  | some b =>
    cases hl : l.mapM g with
    | none => simp [ha, hl] at h
    | some bs' =>
      simp [ha, hl] at h
      exact ⟨b, bs', rfl, rfl, h.symm⟩

/-! ## A fixed-size container -/

theorem fix_fold (v MS G : Nat) :
    ∀ (fs : List TypeField) (slots : List (Option Value)) (imgs : List (Nat × Image)) (acc : Image) (F : Mp)
      (e : Nat), All2 (SlotG D) fs slots → (∀ f ∈ fs, fieldVariable f = false) →
      (∀ f ∈ fs, f.memOffset + (nodeRec D f.node).memSize ≤ MS) →
      (∀ f ∈ fs, 2 * (D.nodesCount - f.node) + 2 ≤ G) → Seq D e fs →
      (fs.zip (slots.map (·.getD default))).mapM (fixStep D G) = some imgs →
      Good acc → acc.size = MS → (∀ p, imgT v acc p = F p) → Vanish F (v + e) (v + MS) →
      Good (imgs.foldl (fun acc (p : Nat × Image) => acc.placeImage p.1 p.2) acc) ∧
        ∀ p, imgT v (imgs.foldl (fun acc (p : Nat × Image) => acc.placeImage p.1 p.2) acc) p =
          fixMacc D v F fs slots p
  | [], [], imgs, acc, F, e, .nil, _, _, _, _, hm, hg, _, hT, _ => by
    simp only [List.zip_nil_left, List.mapM_nil, pure, Option.some.injEq] at hm
    subst hm
    exact ⟨hg, fun p => by rw [List.foldl_nil, hT p]; rfl⟩
  | f :: fs, none :: slots, _, _, _, _, .cons h1 _, hv, _, _, _, _, _, _, _, _ => by
    have : fieldVariable f = true := h1.1
    rw [hv f (List.mem_cons_self ..)] at this; cases this
  | f :: fs, some x :: slots, imgs, acc, F, e, .cons ⟨⟨_, img, himg, hsize⟩, hgood⟩ hrest, hv, hb, hG, hseq, hm,
      hg, hsz, hT, hvan => by
    simp only [List.map_cons, Option.getD_some, List.zip_cons_cons] at hm
    obtain ⟨b1, imgs', hb1, hm', rfl⟩ := mapM_cons_some _ _ _ _ hm
    have hfi : fixedImage D G f.node x = some img := himg G (hG f (List.mem_cons_self ..))
    simp only [fixStep, hfi, bind, Option.bind_some, pure, Option.some.injEq] at hb1
    subst hb1
    have hio := imgOfF_of himg
    have hgi : Good img := by rw [← hio]; exact hgood x rfl
    have hbf := hb f (List.mem_cons_self ..)
    have hle : f.memOffset + img.size ≤ acc.size := by rw [hsize, hsz]; exact hbf
    obtain ⟨hse, hseq'⟩ := hseq
    have hvan' : Vanish (imgT v acc) (v + f.memOffset) (v + f.memOffset + img.size) :=
      fun p h1 h2 => by rw [hT p]; exact hvan p (by omega) (by rw [hsize] at h2; omega)
    rw [List.foldl_cons]
    have ih := fix_fold v MS G fs slots imgs' (acc.placeImage f.memOffset img)
      (orM (imgT (v + f.memOffset) img) F) (f.memOffset + (nodeRec D f.node).memSize) hrest
      (fun g hg => hv g (List.mem_cons_of_mem _ hg)) (fun g hg => hb g (List.mem_cons_of_mem _ hg))
      (fun g hg => hG g (List.mem_cons_of_mem _ hg)) hseq' hm'
      (good_placeImage _ _ _ hg hgi hle) (by rw [DecodeComposes.placeImage_size _ _ _ hle, hsz])
      (fun p => by
        rw [imgT_placeImage acc img f.memOffset v hg.1 hgi.1 hle hvan' p]
        unfold orM; rw [hT p])
      (vanish_or (imgT_vanish_after img hgi.1 _ _ _ (by rw [hsize]; omega)) (vanish_mono hvan (by omega)))
    refine ⟨ih.1, fun p => ?_⟩
    rw [ih.2 p]
    simp only [fixMacc, hio]

end Ssz.Proofs.Reference.DecodeStores
