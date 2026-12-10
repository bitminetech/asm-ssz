import SszProofs.Reference.DecodeComposesBodies

/-!
`DecodeComposes`: the images of a container value. A variable-size container's image
is its fixed part (`valueFixed` bytes) and each variable field's part rounded up to 8,
so its size is what the walk adds to `cursor.next`; a fixed-size container's image is
its `mem_size` bytes.
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes

variable {D : Descriptor}

/-! ## Sizes of image operations -/

theorem placeImage_size (img src : Image) (off : Nat) (h : off + src.size ≤ img.size) :
    (img.placeImage off src).size = img.size := by
  simp only [Image.placeImage, Image.size, ByteArray.size_append, ByteArray.size_extract] at h ⊢
  omega

theorem place_size (img : Image) (src : ByteArray) (off : Nat) (h : off + src.size ≤ img.size) :
    (img.place off src).size = img.size := by
  simp only [Image.place, Image.size, ByteArray.size_append, ByteArray.size_extract] at h ⊢
  omega

theorem zeros_size (k : Nat) : (Image.zeros k).size = k := by
  simp [Image.zeros, Image.size, ByteArray.size]

theorem append_size (a b : Image) : (a.append b).size = a.size + b.size := by
  simp [Image.append, Image.size, ByteArray.size_append]

theorem pad8_size (img : Image) : img.pad8.size = roundUp8 img.size := by
  unfold Image.pad8
  rw [append_size, zeros_size]
  unfold roundUp8; omega

theorem partRefBytes_size (o c : Nat) : (partRefBytes o c).size = 16 := by
  simp [partRefBytes, u64Bytes, ByteArray.size_append, ← ByteArray.size_data]

theorem u64Bytes_size (v : Nat) : (u64Bytes v).size = 8 := by
  simp [u64Bytes, ← ByteArray.size_data]

/-! ## Node facts -/

/-- A variable-size container's fixed part is at least 8 bytes and a multiple of 8. -/
theorem varContainer_vf (hN : MerkleSeq.AllValid D) (i : Nat) (n : TypeNode) (hn : D.node? i = some n)
    (hk : n.kind = kindContainer) (hs : n.sszSize = 0) : n.valueFixed % 8 = 0 ∧ 8 ≤ n.valueFixed := by
  obtain ⟨n', x, hn', hx, hs', _, _, hvf, _, _, _, hcont, _, _, _⟩ := hN i (MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  obtain ⟨_, fs, hfs, _, _⟩ := hcont hk
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [info_succ D _ i n hn] at hx'
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ChildBuild.kind_ne_basic (Or.inr (Or.inr hk))
  have k7 : ¬(n.kind = kindVector ∨ n.kind = kindList) := by rw [hk]; decide
  rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_neg k7, if_pos hk] at hx'
  simp only [hfs, bind, Option.bind_some] at hx'
  split at hx'; · cases hx'
  rename_i hne
  cases hinf : fs.mapM (fun f => Builder.info D D.nodesCount f.node) with
  | none => simp [hinf] at hx'
  | some infos =>
  simp only [hinf, Option.bind_some, pure] at hx'
  obtain ⟨hil, higet⟩ := option_mapM_spec _ _ infos hinf
  have hal : ∀ f ∈ infos, 1 ≤ f.align := by
    intro f hf
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    exact ChildBuild.align_pos D _ _ _ (higet j (by omega) hj)
  obtain ⟨nr, e1, e2, e3, e4, e5, e6⟩ := ChildBuild.cf_fold infos
    ([], if infos.any (fun f => f.ssz = 0) then 8 else 0, 0, 1) hal
  rw [← ChildBuild.containerFields_eq] at e1 e3 e4 e5 e6
  generalize Builder.containerFields (infos.any fun f => f.ssz = 0) infos = cf at hx' e1 e3 e4 e5 e6
  obtain ⟨recs, at_, sz, lg⟩ := cf
  have hfl : 1 ≤ fs.length := by
    cases fs with
    | nil => simp at hne
    | cons _ _ => simp
  split at hx'
  · rename_i hvar
    cases hx'
    simp only [Builder.finish, Option.getD_some] at hvf
    simp only [hvar, if_true] at e3
    rw [hvf]
    exact ⟨ChildBuild.roundUp_mod _ _, by have := ChildBuild.roundUp_ge at_ 8 (by omega); omega⟩
  · cases hx'
    simp only [Builder.finish] at hs'
    simp only at e4
    omega

/-- A field of a container node `i` whose in-place storage ends within `bound`. -/
def FieldPlace (D : Descriptor) (i bound : Nat) (f : TypeField) : Prop :=
  ∃ c, D.node? f.node = some c ∧ f.memOffset + c.memSize ≤ bound ∧ i < f.node ∧
    (c.sszSize = 0 → c.memSize = 16)

/-! ## A variable-size container -/

/-- One step of the image of a variable-size container (`varImage`). -/
def varStep (D : Descriptor) (fuel : Nat) : Image → TypeField × Value → Option Image :=
  fun (acc : Image) (f, x) => do
    let c ← D.node? f.node
    if c.sszSize ≠ 0 then
      let img ← fixedImage D fuel f.node x
      pure (acc.placeImage f.memOffset img)
    else
      let (part, count) ← partImage D fuel f.node x
      let start := acc.size
      pure ((acc.place f.memOffset (partRefBytes start count)).append part).pad8

theorem var_fold (i VF : Nat) :
    ∀ (fs : List TypeField) (slots : List (Option Value)) (bodies : List Value) (acc : Image),
      (∀ f ∈ fs, FieldPlace D i VF f) → All2 (SlotOk D) fs slots →
      All2 (fun f b => ∃ pc, ImgP D f.node b pc) (fs.filter fieldVariable) bodies →
      (∀ f ∈ fs, fieldVariable f = decide ((nodeRec D f.node).sszSize = 0)) →
      acc.size % 8 = 0 → VF ≤ acc.size →
        ∃ acc', (∀ G, 2 * (D.nodesCount - i) ≤ G →
          (fs.zip (V010.fillVariable slots bodies)).foldlM (varStep D G) acc = some acc') ∧
          acc'.size = acc.size + bodiesNext D (fs.filter fieldVariable) bodies
  | [], [], bodies, acc, _, .nil, hb, _, _, _ => by
    refine ⟨acc, fun G _ => ?_, ?_⟩
    · rw [V010.fillVariable]; rfl
    · cases hb; simp [bodiesNext]
  | f :: fs, some x :: slots, bodies, acc, hp, .cons ⟨hv, img, himg, hsize⟩ hsl, hb, hvar, h8, hvf => by
    obtain ⟨c, hc, hoff, hif, _⟩ := hp f (List.mem_cons_self ..)
    have hcr := EncodeComposes.nodeRec_of hc
    have hfN := MerkleReaders.node_lt hc
    have hc0 : c.sszSize ≠ 0 := by
      have := hvar f (List.mem_cons_self ..); rw [hv, hcr] at this; simpa using this
    have hb' : All2 (fun f b => ∃ pc, ImgP D f.node b pc) (fs.filter fieldVariable) bodies := by
      simp only [List.filter_cons, hv, Bool.false_eq_true, if_false] at hb; exact hb
    have hle : f.memOffset + img.size ≤ acc.size := by rw [hsize, hcr]; omega
    have hpl : (acc.placeImage f.memOffset img).size = acc.size := placeImage_size _ _ _ hle
    obtain ⟨acc', h1, h2⟩ := var_fold i VF fs slots bodies (acc.placeImage f.memOffset img)
      (fun g hg => hp g (List.mem_cons_of_mem _ hg)) hsl hb'
      (fun g hg => hvar g (List.mem_cons_of_mem _ hg)) (by rw [hpl]; exact h8) (by rw [hpl]; exact hvf)
    refine ⟨acc', fun G hG => ?_, ?_⟩
    · rw [V010.fillVariable, List.zip_cons_cons, List.foldlM_cons]
      have hstep : varStep D G acc (f, x) = some (acc.placeImage f.memOffset img) := by
        simp [varStep, hc, hc0, himg G (by omega)]
      rw [hstep]; exact h1 G hG
    · rw [h2, hpl]
      simp [hv]
  | f :: fs, none :: slots, b :: bodies, acc, hp, .cons hv hsl, hb, hvar, h8, hvf => by
    have hv' : fieldVariable f = true := hv
    obtain ⟨c, hc, hoff, hif, h16⟩ := hp f (List.mem_cons_self ..)
    have hcr := EncodeComposes.nodeRec_of hc
    have hfN := MerkleReaders.node_lt hc
    have hc0 : c.sszSize = 0 := by
      have := hvar f (List.mem_cons_self ..); rw [hv', hcr] at this; simpa using this.symm
    simp only [List.filter_cons, hv', if_true] at hb
    cases hb with
    | cons hpc hb' =>
    obtain ⟨pc, hpc⟩ := hpc
    obtain ⟨part, count⟩ := pc
    let acc1 := ((acc.place f.memOffset (partRefBytes acc.size count)).append part).pad8
    have hm16 := h16 hc0
    have hpl1 : (acc.place f.memOffset (partRefBytes acc.size count)).size = acc.size :=
      place_size _ _ _ (by rw [partRefBytes_size]; omega)
    have hsz1 : acc1.size = acc.size + roundUp8 part.size := by
      simp only [acc1]
      rw [pad8_size, append_size, hpl1]
      unfold roundUp8; omega
    obtain ⟨acc', h1, h2⟩ := var_fold i VF fs slots bodies acc1
      (fun g hg => hp g (List.mem_cons_of_mem _ hg)) hsl hb'
      (fun g hg => hvar g (List.mem_cons_of_mem _ hg))
      (by rw [hsz1]; unfold roundUp8; omega) (by rw [hsz1]; omega)
    refine ⟨acc', fun G hG => ?_, ?_⟩
    · rw [V010.fillVariable, List.zip_cons_cons, List.foldlM_cons]
      have hstep : varStep D G acc (f, b) = some acc1 := by
        simp [varStep, hc, hc0, hpc G (by split <;> omega), acc1]
      rw [hstep]; exact h1 G hG
    · rw [h2, hsz1]
      simp only [List.filter_cons, hv', if_true, bodiesNext, psz_of f.node b (part, count) hpc]
      omega
  | f :: fs, none :: slots, [], acc, hp, .cons hv hsl, hb, hvar, h8, hvf => by
    have hv' : fieldVariable f = true := hv
    simp only [List.filter_cons, hv', if_true] at hb
    cases hb

end Ssz.Proofs.Reference.DecodeComposes
