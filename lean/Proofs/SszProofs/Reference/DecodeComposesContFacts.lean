import SszProofs.Reference.DecodeComposesContImage

/-!
`DecodeComposes`: the facts of a container node the container case uses (its fields'
types, places and kinds), and the images of a container value at every fuel.
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes

variable {D : Descriptor}

/-- A variable-size node of a well-formed type is a byte list, bit list, vector, list or
container. -/
theorem var_kinds (hN : MerkleSeq.AllValid D) (g j : Nat) (d : Desc) (hd : D.desc g j = some d)
    (hw : d.wellFormed = .ok ()) (c : TypeNode) (hc : D.node? j = some c) (h0 : c.sszSize = 0) :
    c.kind = kindByteList ∨ c.kind = kindBitList ∨ c.kind = kindVector ∨ c.kind = kindList ∨
      c.kind = kindContainer := by
  have hfix := desc_fixed D hN g j d hd hw
  rw [EncodeComposes.nodeRec_of hc, h0] at hfix
  simp only [szOf, if_true] at hfix
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
    rw [desc_succ D g j c hc] at hd
    split at hd; · cases hd; simp [Desc.fixedSize] at hfix
    split at hd; · cases hd; simp [Desc.fixedSize] at hfix
    split at hd; · cases hd; simp [Desc.fixedSize] at hfix
    split at hd; · rename_i h; exact Or.inl h
    split at hd; · cases hd; simp [Desc.fixedSize] at hfix
    split at hd; · rename_i h; exact Or.inr (Or.inl h)
    split at hd; · rename_i h; exact Or.inr (Or.inr (Or.inl h))
    split at hd; · rename_i h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    split at hd; · rename_i h; exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    cases hd

theorem fieldOk_all (i g : Nat) : ∀ (fs : List TypeField) (ds : List Desc),
    fs.mapM (fun f => D.desc g f.node) = some ds → (∀ d ∈ ds, d.wellFormed = .ok ()) →
    (∀ f ∈ fs, i < f.node ∧ f.node < D.nodesCount ∧ fieldVariable f = decide ((nodeRec D f.node).sszSize = 0)) →
      All2 (FieldOk D i g) fs ds
  | [], ds, h, _, _ => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact .nil
  | f :: fs, ds, h, hw, hf => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨d, hd, ds', hds', rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := hf f (List.mem_cons_self ..)
    exact .cons ⟨hd, hw d (List.mem_cons_self ..), h1, h2, h3⟩
      (fieldOk_all i g fs ds' hds' (fun x hx => hw x (List.mem_cons_of_mem _ hx))
        (fun x hx => hf x (List.mem_cons_of_mem _ hx)))

theorem all2_varSpans (m : Memory) (encStart scope i g : Nat) :
    ∀ (vfs : List TypeField) (vds : List Desc), All2 (FieldOk D i g) vfs vds → (∀ f ∈ vfs, fieldVariable f = true) →
      All2 (fun x d => FieldOk D i g x.1 d ∧ fieldVariable x.1 = true) (varSpans m encStart scope vfs) vds
  | [], [], .nil, _ => .nil
  | f :: fs, d :: ds, .cons h1 h2, hv => by
    simp only [varSpans]
    exact .cons ⟨h1, hv f (List.mem_cons_self ..)⟩
      (all2_varSpans m encStart scope i g fs ds h2 (fun x hx => hv x (List.mem_cons_of_mem _ hx)))

theorem varSpans_fst (m : Memory) (encStart scope : Nat) :
    ∀ (vfs : List TypeField), (varSpans m encStart scope vfs).map (·.1) = vfs
  | [] => rfl
  | f :: fs => by simp only [varSpans, List.map_cons]; rw [varSpans_fst m encStart scope fs]

theorem all2_of_spans (m : Memory) (encStart scope : Nat) (P : TypeField → Value → Prop) :
    ∀ (vfs : List TypeField) (bs : List Value),
      All2 (fun x b => P x.1 b) (varSpans m encStart scope vfs) bs → All2 P vfs bs
  | [], [], .nil => .nil
  | f :: fs, b :: bs, h => by
    simp only [varSpans] at h
    cases h with
    | cons h1 h2 => exact .cons h1 (all2_of_spans m encStart scope P fs bs h2)

/-! ## Images of a container value -/

theorem bodiesNext_mod8 : ∀ (fs : List TypeField) (xs : List Value), bodiesNext D fs xs % 8 = 0
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, x :: xs => by
    simp only [bodiesNext]
    have := bodiesNext_mod8 fs xs
    unfold roundUp8; omega

theorem imgV_container (hN : MerkleSeq.AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindContainer) (hs : n.sszSize = 0) (fs : List TypeField) (hfs : D.fieldsOf n = some fs)
    (hplace : ∀ f ∈ fs, FieldPlace D i n.valueFixed f)
    (hvar : ∀ f ∈ fs, fieldVariable f = decide ((nodeRec D f.node).sszSize = 0))
    (slots : List (Option Value)) (bodies : List Value) (hsl : All2 (SlotOk D) fs slots)
    (hb : All2 (fun f b => ∃ pc, ImgP D f.node b pc) (fs.filter fieldVariable) bodies) :
    ∃ img, ImgV D i (.seq (V010.fillVariable slots bodies)) img ∧
      img.size = n.valueFixed + bodiesNext D (fs.filter fieldVariable) bodies ∧ img.size % 8 = 0 := by
  obtain ⟨vf8, vfge⟩ := varContainer_vf hN i n hn hk hs
  obtain ⟨body, hbody, hsize⟩ := var_fold i n.valueFixed fs slots bodies (Image.zeros n.valueFixed)
    hplace hsl hb hvar (by rw [zeros_size]; exact vf8) (by rw [zeros_size]; exact Nat.le_refl _)
  rw [zeros_size] at hsize
  have hpl : (body.place 0 (u64Bytes body.size)).size = body.size :=
    place_size _ _ _ (by rw [u64Bytes_size]; omega)
  have h8 := bodiesNext_mod8 (D := D) (fs.filter fieldVariable) bodies
  refine ⟨body.place 0 (u64Bytes body.size), fun G hG => ?_, by rw [hpl, hsize], by rw [hpl, hsize]; omega⟩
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

/-- One image of a fixed-size container's field (`fixedImage`). -/
def fixStep (D : Descriptor) (fuel : Nat) : TypeField × Value → Option (Nat × Image) :=
  fun (f, x) => do
    let img ← fixedImage D fuel f.node x
    pure (f.memOffset, img)

theorem fixed_imgs (i MS : Nat) : ∀ (fs : List TypeField) (slots : List (Option Value)),
    All2 (SlotOk D) fs slots → (∀ f ∈ fs, fieldVariable f = false) → (∀ f ∈ fs, FieldPlace D i MS f) →
      ∃ imgs : List (Nat × Image), (∀ G, 2 * (D.nodesCount - i) ≤ G →
        (fs.zip (slots.map (·.getD default))).mapM (fixStep D G) = some imgs) ∧
        ∀ p ∈ imgs, p.1 + p.2.size ≤ MS
  | [], [], .nil, _, _ => ⟨[], fun _ _ => rfl, by simp⟩
  | f :: fs, none :: slots, .cons h1 _, hv, _ => by
    have : fieldVariable f = true := h1
    rw [hv f (List.mem_cons_self ..)] at this; cases this
  | f :: fs, some x :: slots, .cons ⟨_, img, himg, hsize⟩ h2, hv, hp => by
    obtain ⟨c, hc, hoff, hif, _⟩ := hp f (List.mem_cons_self ..)
    have hfN := MerkleReaders.node_lt hc
    obtain ⟨imgs, h1, h3⟩ := fixed_imgs i MS fs slots h2 (fun g hg => hv g (List.mem_cons_of_mem _ hg))
      (fun g hg => hp g (List.mem_cons_of_mem _ hg))
    refine ⟨(f.memOffset, img) :: imgs, fun G hG => ?_, ?_⟩
    · simp [List.mapM_cons, fixStep, himg G (by omega), h1 G hG]
    · intro p hp'
      simp only [List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · simp only; rw [hsize, EncodeComposes.nodeRec_of hc]; exact hoff
      · exact h3 p hp'

theorem foldl_place_size : ∀ (imgs : List (Nat × Image)) (acc : Image), (∀ p ∈ imgs, p.1 + p.2.size ≤ acc.size) →
    (imgs.foldl (fun acc (p : Nat × Image) => acc.placeImage p.1 p.2) acc).size = acc.size
  | [], acc, _ => rfl
  | p :: rest, acc, h => by
    rw [List.foldl_cons]
    have h1 := placeImage_size acc p.2 p.1 (h p (List.mem_cons_self ..))
    rw [foldl_place_size rest _ (by rw [h1]; exact fun q hq => h q (List.mem_cons_of_mem _ hq)), h1]

theorem imgF_container (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindContainer) (hs : n.sszSize ≠ 0) (fs : List TypeField) (hfs : D.fieldsOf n = some fs)
    (hplace : ∀ f ∈ fs, FieldPlace D i n.memSize f) (hall : ∀ f ∈ fs, fieldVariable f = false)
    (slots : List (Option Value)) (hsl : All2 (SlotOk D) fs slots) :
    ∃ img, ImgF D i (.seq (slots.map (·.getD default))) img ∧ img.size = n.memSize := by
  obtain ⟨imgs, himgs, hle⟩ := fixed_imgs i n.memSize fs slots hsl hall hplace
  refine ⟨imgs.foldl (fun acc (p : Nat × Image) => acc.placeImage p.1 p.2) (Image.zeros n.memSize),
    fun G hG => ?_, by rw [foldl_place_size _ _ (by rw [zeros_size]; exact hle), zeros_size]⟩
  obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
  have hf := himgs G' (by omega)
  have hfs' : (fun x : TypeField × Value => (fixedImage D G' x.fst.node x.snd).bind fun img =>
      some (x.fst.memOffset, img)) = fixStep D G' := by
    funext ⟨f, x⟩; rfl
  simp [fixedImage, hn, hs, hk, hfs, show ¬kindContainer = kindVector by decide]
  rw [hfs', hf]; rfl

end Ssz.Proofs.Reference.DecodeComposes
