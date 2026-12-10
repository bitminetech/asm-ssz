import SszProofs.Reference.EncodeComposesSer
import SszProofs.Reference.EncodeComposesBits
import SszProofs.Reference.EncodeComposesNodes

/-!
The induction statements of `EncodeComposes`, one per value reader, and the step
for in-place values of fixed-size types.

Each statement gives, for a value the reader reads at fuel `r` and the node's EthLib
type `d`: whether `d` is fixed-size; the bytes `bytes` that the walk with at least as
much fuel appends; the verdict of the v0.1.0 encoder, `bytes` or `RANGE`, with `bytes`
the layout with no offset check (`Enc d v ok bytes`); the same verdict for the walk with its refusals (`encWalkC`); and
a bound of `bytes.size` by the memory the value takes. A value of a fixed-size type is
never refused.
-/
namespace Ssz.Proofs.Reference.EncodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.MerkleReaders
  Ssz.Proofs.Reference.MerkleLevels Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.MerkleBits

/-- In-place values of fixed-size types. -/
def FixedE (D : Descriptor) (m : Memory) (r : Nat) : Prop :=
  ∀ i p v g d, readFixed D m r i p = some v → D.desc g i = some d →
    d.isFixed = true ∧ ∃ bytes, Enc d v true bytes ∧
      bytes.size = (nodeRec D i).sszSize ∧
        ∀ f, r ≤ f → ∀ q out, encWalk D m f i ⟨p, q, formPlace⟩ out = out ++ bytes ∧
          encWalkC D m f i ⟨p, q, formPlace⟩ out = .ok (out ++ bytes)

/-- Parts of variable-size types. -/
def PartE (D : Descriptor) (m : Memory) (r : Nat) : Prop :=
  ∀ i a cap cnt v g d, readPart D m r i a cap cnt = some v → D.desc g i = some d →
    d.isFixed = false ∧ ∃ bytes ok, Enc d v ok bytes ∧ bytes.size ≤ cap + 1 ∧
      ∀ f, r ≤ f + 1 → ∀ ref b out, a = b + partOffset m ref → cnt = partCount m ref →
        encPart D m (encWalk D m f) (nodeRec D i) ref b out = out ++ bytes ∧
          encPartC D m (encWalkC D m f) (nodeRec D i) ref b out = verdict ok (out ++ bytes)

/-- Values of variable-size types with a size header. -/
def VarE (D : Descriptor) (m : Memory) (r : Nat) : Prop :=
  ∀ i v s x g d, readVar D m r i v s = some x → D.desc g i = some d →
    d.isFixed = false ∧ ∃ bytes ok, Enc d x ok bytes ∧
      bytes.size + 7 ≤ s ∧
      ∀ f, r ≤ f → ∀ q form out, form ≠ formPlace →
        encWalk D m f i ⟨v, q, form⟩ out = out ++ bytes ∧
          encWalkC D m f i ⟨v, q, form⟩ out = verdict ok (out ++ bytes)

/-- Nested values. -/
def NestedE (D : Descriptor) (m : Memory) (r : Nat) : Prop :=
  ∀ i v cap x s, readNested D m r i v cap = some (x, s) → s = u64At m v ∧ s ≤ cap ∧
    ∀ g d, D.desc g i = some d → d.isFixed = false ∧
      ∃ bytes ok, Enc d x ok bytes ∧ bytes.size + 7 ≤ s ∧
        ∀ f, r ≤ f + 1 → ∀ out,
          encWalk D m f i ⟨v, v, formNested⟩ out = out ++ bytes ∧
            encWalkC D m f i ⟨v, v, formNested⟩ out = verdict ok (out ++ bytes)

/-- Consecutive nested values, stepped by their size headers. -/
def SeqE (D : Descriptor) (m : Memory) (r : Nat) : Prop :=
  ∀ e a cap cnt vs, readNestedSeq D m r e a cap cnt = some vs → vs.length = cnt ∧
    ∀ g d, D.desc g e = some d → ∃ (parts : List ByteArray) (oks : List Bool),
      parts.length = cnt ∧ oks.length = cnt ∧ (parts.map fun p => p.size + 7).sum ≤ cap ∧
      ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length) (h₃ : k < oks.length), d.isFixed = false ∧
        Enc d vs[k] oks[k] parts[k] ∧
        ∀ f, r ≤ f + 1 → ∀ out,
          encWalk D m f e ⟨walkFrom m k a, walkFrom m k a, formNested⟩ out = out ++ parts[k] ∧
            encWalkC D m f e ⟨walkFrom m k a, walkFrom m k a, formNested⟩ out = verdict oks[k] (out ++ parts[k])

/-! ## Walk steps in place -/

theorem walk_bytes (D : Descriptor) (m : Memory) (f i p q : Nat) (out : ByteArray)
    (hs : (nodeRec D i).sszSize ≠ 0) (hc : (nodeRec D i).kind ≠ kindContainer)
    (hv : (nodeRec D i).kind ≠ kindVector) :
    encWalk D m (f + 1) i ⟨p, q, formPlace⟩ out = out ++ bytesAt m p (nodeRec D i).sszSize := by
  simp [encWalk, encStep, hs, hc, hv]

theorem walk_vector (D : Descriptor) (m : Memory) (f i p q : Nat) (out : ByteArray)
    (hs : (nodeRec D i).sszSize ≠ 0) (hv : (nodeRec D i).kind = kindVector) :
    encWalk D m (f + 1) i ⟨p, q, formPlace⟩ out =
      encElems D m (encWalk D m f) (nodeRec D i).element (nodeRec D i).length p out := by
  have h2 : (kindVector = kindContainer) ↔ False := by decide
  simp [encWalk, encStep, hs, hv, h2]

theorem walk_container (D : Descriptor) (m : Memory) (f i p q : Nat) (out : ByteArray)
    (hs : (nodeRec D i).sszSize ≠ 0) (hc : (nodeRec D i).kind = kindContainer) :
    encWalk D m (f + 1) i ⟨p, q, formPlace⟩ out = encFields D (encWalk D m f) (nodeRec D i) p out := by
  simp [encWalk, encStep, hs, hc]

theorem walkC_bytes (D : Descriptor) (m : Memory) (f i p q : Nat) (out : ByteArray)
    (hs : (nodeRec D i).sszSize ≠ 0) (hc : (nodeRec D i).kind ≠ kindContainer)
    (hv : (nodeRec D i).kind ≠ kindVector) :
    encWalkC D m (f + 1) i ⟨p, q, formPlace⟩ out = .ok (out ++ bytesAt m p (nodeRec D i).sszSize) := by
  simp [encWalkC, encStepC, hs, hc, hv]

theorem walkC_vector (D : Descriptor) (m : Memory) (f i p q : Nat) (out : ByteArray)
    (hs : (nodeRec D i).sszSize ≠ 0) (hv : (nodeRec D i).kind = kindVector) :
    encWalkC D m (f + 1) i ⟨p, q, formPlace⟩ out =
      encElemsC D m (encWalkC D m f) (nodeRec D i).element (nodeRec D i).length p out := by
  have h2 : (kindVector = kindContainer) ↔ False := by decide
  simp [encWalkC, encStepC, hs, hv, h2]

theorem walkC_container (D : Descriptor) (m : Memory) (f i p q : Nat) (out : ByteArray)
    (hs : (nodeRec D i).sszSize ≠ 0) (hc : (nodeRec D i).kind = kindContainer) :
    encWalkC D m (f + 1) i ⟨p, q, formPlace⟩ out = encFieldsC D (encWalkC D m f) (nodeRec D i) p out := by
  simp [encWalkC, encStepC, hs, hc]

/-- A valid node of kind at most `Boolean` is basic. -/
theorem basic_of_le (D : Descriptor) (hN : AllValid D) (j : Nat) (en : TypeNode) (hn : D.node? j = some en)
    (hk : en.kind ≤ kindBoolean) : Descriptor.isBasicKind en.kind = true := by
  by_cases h1 : en.kind = kindUint
  · simp [Descriptor.isBasicKind, h1]
  by_cases h2 : en.kind = kindBoolean
  · simp [Descriptor.isBasicKind, h2]
  exfalso
  obtain ⟨info, hi, _⟩ := valid_info (hN j (node_lt hn)) hn
  rw [info_succ D _ j en hn] at hi
  have h0 : en.kind = 0 := by simp [kindUint, kindBoolean] at h1 h2 hk; omega
  simp [h0, kindBoolean, kindUint, kindByteVector, kindByteList, kindBitVector, kindBitList, kindVector,
    kindList, kindContainer] at hi

theorem kinds_simp : kindUint = 1 ∧ kindBoolean = 2 ∧ kindByteVector = 3 ∧ kindByteList = 4 ∧
    kindBitVector = 5 ∧ kindBitList = 6 ∧ kindVector = 7 ∧ kindList = 8 ∧ kindContainer = 9 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The fixed step -/

theorem fixed_step (D : Descriptor) (m : Memory) (hN : AllValid D) (hne : D.NoEmptyVector) (r : Nat)
    (ih : FixedE D m r) : FixedE D m (r + 1) := by
  intro i p v g d hr hd
  have hr0 := hr
  cases hn : D.node? i with
  | none => rw [readFixed, hn] at hr; cases hr
  | some n =>
  have hrec := nodeRec_of hn
  rw [readFixed_succ D m r i p n hn] at hr
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
  have hd0 := hd
  rw [desc_succ D g i n hn] at hd
  split at hr
  · cases hr
  rename_i hs
  -- a kind whose bytes are copied as they are
  have hleaf : ∀ bytes, bytes = bytesAt m p n.sszSize → n.kind ≠ kindContainer → n.kind ≠ kindVector →
      ∀ f, r + 1 ≤ f → ∀ q out, encWalk D m f i ⟨p, q, formPlace⟩ out = out ++ bytes ∧
        encWalkC D m f i ⟨p, q, formPlace⟩ out = .ok (out ++ bytes) := by
    intro bytes hb hc hv f hf q out
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [walk_bytes D m f i p q out (by rw [hrec]; exact hs) (by rw [hrec]; exact hc) (by rw [hrec]; exact hv),
      walkC_bytes D m f i p q out (by rw [hrec]; exact hs) (by rw [hrec]; exact hc) (by rw [hrec]; exact hv),
      hrec, hb]
    exact ⟨rfl, rfl⟩
  by_cases hb : Descriptor.isBasicKind n.kind = true
  · obtain ⟨hser, _, _, hbas, _⟩ := basic_read D m hN (r + 1) (g + 1) i p n v d hn hb hr0 hd0
    have hbk : n.kind = kindUint ∨ n.kind = kindBoolean := by
      simpa [Descriptor.isBasicKind] using hb
    exact ⟨isFixed_of_basic d hbas, _, enc_basic d v _ hbas hser, by rw [bytesAt_size, hrec],
      hleaf _ rfl (by rcases hbk with h | h <;> rw [h] <;> decide) (by rcases hbk with h | h <;> rw [h] <;> decide)⟩
  have hu : n.kind ≠ kindUint := fun h => hb (by simp [Descriptor.isBasicKind, h])
  have hbo : n.kind ≠ kindBoolean := fun h => hb (by simp [Descriptor.isBasicKind, h])
  rw [if_neg hu, if_neg hbo] at hr
  split at hr
  · -- ByteVector
    rename_i hk
    cases hr
    rw [if_neg hu, if_neg hbo, if_pos hk] at hd
    cases hd
    obtain ⟨hsz, _, _⟩ := node_byteVector (hN i (node_lt hn)) hn hk
    exact ⟨rfl, _, enc_byteVector _ _ (bytesAt_size _ _ _), by rw [bytesAt_size, hrec, hsz],
      hleaf _ (by rw [hsz]) (by rw [hk]; decide) (by rw [hk]; decide)⟩
  split at hr
  · -- BitVector
    rename_i hbv hk
    split at hr
    · rename_i hpad
      cases hr
      have hbl : n.kind ≠ kindByteList := by rw [hk]; decide
      rw [if_neg hu, if_neg hbo, if_neg hbv, if_neg hbl, if_pos hk] at hd
      cases hd
      obtain ⟨hsz, _⟩ := node_bitVector (hN i (node_lt hn)) hn hk
      have hbytes : Enc (.bitVector n.length)
          (.bits (bitsOf (bytesAt m p ((n.length + 7) / 8)) n.length)) true
          (bytesAt m p ((n.length + 7) / 8)) := by
        have := enc_bitVector n.length (bitsOf (bytesAt m p ((n.length + 7) / 8)) n.length)
          (by rw [bitsOf, unpack_size])
        rw [bitsOf, packBits_unpack _ _ (bytesAt_size _ _ _) hpad] at this
        exact this
      exact ⟨rfl, _, hbytes, by rw [bytesAt_size, hrec, hsz],
        hleaf _ (by rw [hsz]) (by rw [hk]; decide) (by rw [hk]; decide)⟩
    · cases hr
  split at hr
  · -- Vector in place
    rename_i hbv hbt hk
    obtain ⟨en, hen, _, hvsz⟩ := vector_facts D hN i n hn hk
    have hes : en.sszSize ≠ 0 := by intro h0; rw [if_neg (by simpa using h0)] at hvsz; exact hs hvsz
    rw [if_pos hes] at hvsz
    have hN0 : n.length ≠ 0 := hne i (node_lt hn) n hn hk
    rw [hen, Option.bind_some, Option.map_eq_some_iff] at hr
    obtain ⟨vs, hvs, rfl⟩ := hr
    have h4 : n.kind ≠ kindByteList := by rw [hk]; decide
    have h6 : n.kind ≠ kindBitList := by rw [hk]; decide
    rw [if_neg hu, if_neg hbo, if_neg hbv, if_neg h4, if_neg hbt, if_neg h6, if_pos hk,
      Option.map_eq_some_iff] at hd
    obtain ⟨ed, hed, rfl⟩ := hd
    obtain ⟨hvl, hvget⟩ := option_mapM_spec _ _ vs hvs
    simp only [List.length_range] at hvl
    have hread : ∀ k (h : k < vs.length), readFixed D m r n.element (p + k * en.memSize) = some vs[k] := by
      intro k h
      have := hvget k (by simp; omega) h
      simp only [List.getElem_range] at this
      exact this
    have hre : nodeRec D n.element = en := nodeRec_of hen
    have hie := fun k (h : k < vs.length) => ih n.element _ vs[k] g ed (hread k h) hed
    have hfix : ed.isFixed = true := (hie 0 (by omega)).1
    obtain ⟨parts, hpl, hpk⟩ := exists_list (fun k (b : ByteArray) => ∀ h : k < vs.length,
        Enc ed vs[k] true b ∧ b.size = en.sszSize ∧
          ∀ f, r ≤ f → ∀ q out, encWalk D m f n.element ⟨p + k * en.memSize, q, formPlace⟩ out = out ++ b ∧
            encWalkC D m f n.element ⟨p + k * en.memSize, q, formPlace⟩ out = .ok (out ++ b)) vs.length
      (fun k hk' => by
        obtain ⟨_, b, h1, h2, h3⟩ := hie k hk'
        exact ⟨b, fun _ => ⟨h1, by rw [h2, hre], h3⟩⟩)
    have hsizes : ∀ x ∈ parts, x.size = en.sszSize := by
      intro x hx
      obtain ⟨k, hk1, rfl⟩ := List.mem_iff_getElem.mp hx
      exact (hpk k hk1 (by omega)).2.1
    have hser : Enc (.vector ed n.length) (.seq vs) true (seqLayout true parts) := by
      have := enc_vector ed n.length vs parts (List.replicate vs.length true) (by omega) hpl (by simp)
        (fun k h₁ h₂ h₃ => by
          rw [List.getElem_replicate]; exact (hpk k h₂ h₁).1)
      rw [hfix, all_replicate_true, Bool.and_true, offsetsOk_inline _ _ (by
        intro x hx; simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl)] at this
      exact this
    refine ⟨by rw [isFixed_vector]; exact hfix, seqLayout true parts, hser, ?_, ?_⟩
    · rw [seqLayout_true, foldl_concat_size en.sszSize parts _ hsizes, hrec, hvsz, hpl, hvl]
      simp
    · intro f hf q out
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [walk_vector D m f i p q out (by rw [hrec]; exact hs) (by rw [hrec]; exact hk),
        walkC_vector D m f i p q out (by rw [hrec]; exact hs) (by rw [hrec]; exact hk), hrec]
      by_cases hbk : en.kind ≤ kindBoolean
      · have hb2 := basic_of_le D hN _ en hen hbk
        have hparts : parts = (List.range n.length).map fun k => bytesAt m (p + k * en.sszSize) en.sszSize := by
          apply List.ext_getElem
          · simp [hpl, hvl]
          · intro k h₁ h₂
            obtain ⟨hser', hms, _, hbas, _⟩ := basic_read D m hN r g n.element (p + k * en.memSize) en vs[k] ed hen
              hb2 (hread k (by omega)) hed
            have h1 := (hpk k h₁ (by omega)).1.1
            rw [vser_basic ed _ _ hbas hser', verdict_true] at h1
            injection h1 with h'
            rw [← h', hms]; simp
        rw [elems_basic D m _ _ _ _ _ (by rw [hre]; exact hes) (by rw [hre]; exact hbk),
          elemsC_basic D m _ _ _ _ _ (by rw [hre]; exact hes) (by rw [hre]; exact hbk), hre,
          hparts, seqLayout_true, concat_parts, empty_append]
        exact ⟨rfl, rfl⟩
      · have hch : ∀ k, k < n.length → ∀ o,
            encWalkC D m f n.element ⟨p + k * (nodeRec D n.element).memSize,
              p + k * (nodeRec D n.element).memSize, formPlace⟩ o =
            .ok (encWalk D m f n.element ⟨p + k * (nodeRec D n.element).memSize,
              p + k * (nodeRec D n.element).memSize, formPlace⟩ o) := by
          intro k hk1 o
          rw [hre]
          obtain ⟨h1, h2⟩ := (hpk k (by omega) (by omega)).2.2 f (by omega) (p + k * en.memSize) o
          rw [h1, h2]
        rw [elemsC_composite D m (encWalk D m f) _ _ _ _ _ (by rw [hre]; exact hes) (by rw [hre]; exact hbk) hch,
          elems_composite D m _ _ _ _ _ parts (by rw [hpl, hvl]) (by rw [hre]; exact hes) (by rw [hre]; exact hbk)]
        · exact ⟨rfl, rfl⟩
        · intro k hk1 o
          rw [hre]
          exact ((hpk k (by omega) (by omega)).2.2 f (by omega) _ o).1
  split at hr
  · -- Container in place
    rename_i hbv hbt hvec hk
    obtain ⟨fs, hfs, _, hrecs, hsum, _⟩ := container_facts D hN i n hn hk
    rw [hfs, Option.bind_some, Option.map_eq_some_iff] at hr
    obtain ⟨vs, hvs, rfl⟩ := hr
    have h4 : n.kind ≠ kindByteList := by rw [hk]; decide
    have h6 : n.kind ≠ kindBitList := by rw [hk]; decide
    have h8 : n.kind ≠ kindList := by rw [hk]; decide
    rw [if_neg hu, if_neg hbo, if_neg hbv, if_neg h4, if_neg hbt, if_neg h6, if_neg hvec, if_neg h8, if_pos hk,
      hfs, Option.bind_some, Option.map_eq_some_iff] at hd
    obtain ⟨ds, hds, rfl⟩ := hd
    obtain ⟨hvl, hvget⟩ := option_mapM_spec _ _ vs hvs
    obtain ⟨hdl, hdget⟩ := option_mapM_spec _ _ ds hds
    have hie : ∀ k (h₁ : k < fs.length) (h₂ : k < vs.length) (h₃ : k < ds.length),
        ds[k].isFixed = true ∧ ∃ bytes, Enc ds[k] vs[k] true bytes ∧
          bytes.size = (nodeRec D fs[k].node).sszSize ∧
            ∀ f, r ≤ f → ∀ q out, encWalk D m f fs[k].node ⟨p + fs[k].memOffset, q, formPlace⟩ out = out ++ bytes ∧
              encWalkC D m f fs[k].node ⟨p + fs[k].memOffset, q, formPlace⟩ out = .ok (out ++ bytes) :=
      fun k h₁ h₂ h₃ => ih _ _ _ g _ (hvget k h₁ h₂) (hdget k h₁ h₃)
    have hcs : ∀ k (h₁ : k < fs.length), (nodeRec D fs[k].node).sszSize ≠ 0 := by
      intro k h₁
      obtain ⟨c, hc, hcs⟩ := readFixed_node D m r _ _ _ (hvget k h₁ (by omega))
      rw [nodeRec_of hc]; exact hcs
    obtain ⟨parts, hpl, hpk⟩ := exists_list (fun k (b : ByteArray) => ∀ (h₁ : k < fs.length) (h₂ : k < vs.length)
        (h₃ : k < ds.length), Enc ds[k] vs[k] true b ∧
          b.size = (nodeRec D fs[k].node).sszSize ∧
          ∀ f, r ≤ f → ∀ q out, encWalk D m f fs[k].node ⟨p + fs[k].memOffset, q, formPlace⟩ out = out ++ b ∧
            encWalkC D m f fs[k].node ⟨p + fs[k].memOffset, q, formPlace⟩ out = .ok (out ++ b)) fs.length
      (fun k hk' => by
        obtain ⟨_, b, h⟩ := hie k hk' (by omega) (by omega)
        exact ⟨b, fun _ _ _ => h⟩)
    generalize hsl : List.zipWith Prod.mk (ds.map Desc.isFixed) parts = sl
    have hsll : sl.length = fs.length := by rw [← hsl]; simp; omega
    have hslk : ∀ k (h₁ : k < sl.length), sl[k] = (true, parts[k]'(by rw [← hsl] at h₁; simp at h₁; omega)) := by
      intro k h₁
      subst hsl
      simp only [List.getElem_zipWith, List.getElem_map]
      rw [(hie k (by simp at h₁; omega) (by simp at h₁; omega) (by simp at h₁; omega)).1]
    have hinl : ∀ x ∈ sl, x.1 = true := by
      intro x hx
      obtain ⟨k, hk1, rfl⟩ := List.mem_iff_getElem.mp hx; rw [hslk k hk1]
    have hpsz : ∀ k (h₁ : k < fs.length) (h₂ : k < parts.length), parts[k].size = (nodeRec D fs[k].node).sszSize :=
      fun k h₁ h₂ => (hpk k h₂ h₁ (by omega) (by omega)).2.1
    have hhw : ∀ k, k ≤ fs.length → headWidth (sl.take k) = ((fs.take k).map (fw D)).sum := by
      intro k hk1
      apply hw_sum
      · simp; omega
      · intro j h₁ h₂
        simp only [List.length_take] at h₁
        simp only [List.getElem_take, List.getElem_map]
        rw [hslk j (by omega)]
        simp only [if_true, fw, headOf]
        rw [if_neg (hcs j (by omega)), hpsz j (by omega) (by omega)]
    have hser : Enc (.container (fieldNames n.length) ds) (.seq vs) true
        (headZ sl.length (headWidth sl) sl ++ bodiesOfFrom sl .empty) := by
      have := enc_container (fieldNames n.length) ds vs parts (List.replicate vs.length true)
        (by omega) (by omega) (by simp) (fun k h₀ h₁ h₂ h₃ => by
          rw [List.getElem_replicate]; exact (hpk k h₂ (by omega) h₁ h₀).1)
      rw [hsl, all_replicate_true, Bool.and_true, offsetsOk_inline _ _ hinl] at this
      exact this
    refine ⟨(isFixed_cIte _ _ _ _).trans (isFixed_container_true _ _ (fun x hx => ?_)), _, enc_cIte _ _ _ _ _ _ _ hser, ?_, ?_⟩
    · obtain ⟨k, hk1, rfl⟩ := List.mem_iff_getElem.mp hx
      exact (hie k (by omega) (by omega) hk1).1
    · rw [ByteArray.size_append, headZ_size, bodies_size, bw_inline sl hinl, hrec,
        hsum (fun k h => hcs k h), ← List.take_length (l := fs), ← hhw _ (Nat.le_refl _), ← hsll,
        List.take_length]
      simp
    · intro f hf q out
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hfr := fieldRecs_eq D n fs hfs
      have htot : encFields D (encWalk D m f) n p out =
          out ++ (headZ sl.length (headWidth sl) sl ++ bodiesOfFrom sl .empty) := by
        rw [fields_eq D _ n p out fs hfr sl hsll]
        intro k h₁ h₂
        obtain ⟨c, hc, _, hvar, hoff⟩ := hrecs k h₁
        have hc0 : c.sszSize ≠ 0 := by have := hcs k h₁; rwa [nodeRec_of hc] at this
        refine ⟨by rw [hvar, hslk k h₂]; simp [hc0], fun o => ?_, by rw [hoff, hhw k (by omega)]⟩
        rw [hslk k h₂]
        exact ((hpk k (by omega) h₁ (by omega) (by omega)).2.2 f (by omega) _ o).1
      rw [walk_container D m f i p q out (by rw [hrec]; exact hs) (by rw [hrec]; exact hk),
        walkC_container D m f i p q out (by rw [hrec]; exact hs) (by rw [hrec]; exact hk), hrec,
        fieldsC_fixed D (encWalk D m f) _ n p out (by
          intro x hx
          rw [hfr] at hx
          obtain ⟨k, hk1, rfl⟩ := List.mem_iff_getElem.mp hx
          obtain ⟨c, hc, _, hvar, _⟩ := hrecs k hk1
          have hc0 : c.sszSize ≠ 0 := by have := hcs k hk1; rwa [nodeRec_of hc] at this
          rw [hvar]; simp [hc0]) (by
          intro x hx o
          rw [hfr] at hx
          obtain ⟨k, hk1, rfl⟩ := List.mem_iff_getElem.mp hx
          obtain ⟨h1, h2⟩ := (hpk k (by omega) hk1 (by omega) (by omega)).2.2 f (by omega) p o
          rw [h1, h2]), htot]
      exact ⟨rfl, rfl⟩
  · cases hr

end Ssz.Proofs.Reference.EncodeComposes
