import SszProofs.Reference.DecodeComposesDefs

/-!
`DecodeComposes`, label 10: a uint, boolean, byte vector or bit vector in place. The
walk's `decLeaf` checks SCOPE, TRUNCATED, NOT_A_BIT and PADDING_BITS in the order of
v0.1.0 `deserialize` of each type.
-/
namespace Ssz.Proofs.Reference.DecodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes

variable {D : Descriptor} {m : Memory} {e pos0 i : Nat} {n : TypeNode}

theorem node_bitVector_mem (hv : D.NodeValid i) (hn : D.node? i = some n) (hk : n.kind = kindBitVector) :
    n.memSize = (n.length + 7) / 8 := by
  obtain ⟨info, hi, _, hm, _, _⟩ := valid_info hv hn
  rw [info_succ D _ i n hn, if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide),
    if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk] at hi
  cases hi
  rw [hm]; rfl

/-- After a leaf in place: `next` kept, the image of the value. -/
theorem after_leaf (s : SlotRef) (hs : s.form = formPlace) (hsz : (nodeRec D i).sszSize ≠ 0) (nx : Nat)
    (v : Value) (img : Image) (himg : ImgF D i v img) (hsize : img.size = (nodeRec D i).memSize) :
    After D i s nx v nx := by
  unfold After
  rw [if_pos hs, if_pos hsz]
  exact ⟨rfl, img, himg, hsize⟩

theorem imgF_uint (hn : D.node? i = some n) (hk : n.kind = kindUint) (hs : n.sszSize ≠ 0) (x : Nat) :
    ImgF D i (.uint x) (.data (uintBytes n.length x)) := by
  intro G hG
  obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
  simp [fixedImage, hn, hs, hk]

theorem imgF_bool (hn : D.node? i = some n) (hk : n.kind = kindBoolean) (hs : n.sszSize ≠ 0) (b : Bool) :
    ImgF D i (.bool b) (.data ⟨#[if b then 1 else 0]⟩) := by
  intro G hG
  obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
  simp [fixedImage, hn, hs, hk]

theorem imgF_byteVector (hn : D.node? i = some n) (hk : n.kind = kindByteVector) (hs : n.sszSize ≠ 0)
    (b : ByteArray) : ImgF D i (.bytes b) (.data b) := by
  intro G hG
  obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
  simp [fixedImage, hn, hs, hk]

theorem imgF_bitVector (hn : D.node? i = some n) (hk : n.kind = kindBitVector) (hs : n.sszSize ≠ 0)
    (bs : Array Bool) : ImgF D i (.bits bs) (.data (packBits bs ((n.length + 7) / 8))) := by
  intro G hG
  obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
  simp [fixedImage, hn, hs, hk]

theorem uintBytes_size' (w v : Nat) : (uintBytes w v).size = w := by
  simp [uintBytes, ← ByteArray.size_data]

theorem data_size (b : ByteArray) : (Image.data b).size = b.size := rfl

theorem leaf_uint (hp : pos0 ≤ e) (hn : D.node? i = some n) (hk : n.kind = kindUint)
    (hsz : n.sszSize = n.length) (hmem : n.memSize = n.length) (hl : 1 ≤ n.length)
    (s : SlotRef) (hs : s.form = formPlace) (scope rel : Nat) (st : DState) (hpos : st.pos = pos0 + rel)
    (hrel : rel ≤ e - pos0) :
    Res D e pos0 i s st (V010.deser (.uint n.length) (dat m pos0 e) rel scope) (decLeaf m n s.p scope e st) := by
  have hr := EncodeComposes.nodeRec_of hn
  rw [V010.deser]
  unfold decLeaf
  by_cases h1 : scope = n.length
  · rw [if_neg (by simpa using h1), if_neg (show ¬scope ≠ n.sszSize by omega), read_eq]
    by_cases h2 : rel + n.length ≤ e - pos0
    · rw [if_pos h2, if_neg (by omega), if_neg (by intro h; rw [hk] at h; exact absurd h.1 (by decide)),
        if_neg (by intro h; rw [hk] at h; exact absurd h.1 (by decide))]
      refine ⟨_, rfl, by simp only [DState.store]; omega, h2, ?_⟩
      exact after_leaf s hs (by rw [hr]; omega) _ _ _ (imgF_uint hn hk (by omega) _)
        (by rw [hr, data_size, uintBytes_size', hmem])
    · rw [if_neg h2, if_pos (by omega)]; rfl
  · rw [if_pos (by simpa using h1), if_pos (show scope ≠ n.sszSize by omega)]; rfl

theorem leaf_byteVector (hp : pos0 ≤ e) (hn : D.node? i = some n) (hk : n.kind = kindByteVector)
    (hsz : n.sszSize = n.length) (hmem : n.memSize = n.length) (hl : n.length ≠ 0)
    (s : SlotRef) (hs : s.form = formPlace) (scope rel : Nat) (st : DState) (hpos : st.pos = pos0 + rel)
    (hrel : rel ≤ e - pos0) :
    Res D e pos0 i s st (V010.deser (.byteVector n.length) (dat m pos0 e) rel scope)
      (decLeaf m n s.p scope e st) := by
  have hr := EncodeComposes.nodeRec_of hn
  rw [V010.deser]
  unfold decLeaf
  by_cases h1 : scope = n.length
  · rw [if_neg (by simpa using h1), if_neg (show ¬scope ≠ n.sszSize by omega), read_eq]
    by_cases h2 : rel + scope ≤ e - pos0
    · rw [if_pos h2, if_neg (by omega), if_neg (by intro h; rw [hk] at h; exact absurd h.1 (by decide)),
        if_neg (by intro h; rw [hk] at h; exact absurd h.1 (by decide))]
      refine ⟨_, rfl, by simp only [DState.store]; omega, h2, ?_⟩
      exact after_leaf s hs (by rw [hr]; omega) _ _ _ (imgF_byteVector hn hk (by omega) _)
        (by rw [hr, data_size, bytesAt_size, hmem, h1])
    · rw [if_neg h2, if_pos (by omega)]; rfl
  · rw [if_pos (by simpa using h1), if_pos (show scope ≠ n.sszSize by omega)]; rfl

theorem shift_ne_zero (x : UInt8) (k : Nat) (hk : k < 8) :
    (x >>> UInt8.ofNat k ≠ 0) ↔ (x.toNat >>> k ≠ 0) := by
  have h : (x >>> UInt8.ofNat k).toNat = x.toNat >>> k := by
    rw [UInt8.toNat_shiftRight]
    congr 1
    simp [UInt8.toNat_ofNat]
    omega
  constructor
  · intro h1 h2; apply h1; apply UInt8.toNat_inj.mp; rw [h, h2]; rfl
  · intro h1 h2; apply h1; rw [← h, h2]; rfl

theorem packBits_size (bs : Array Bool) (w : Nat) : (packBits bs w).size = w := by
  simp [packBits, ← ByteArray.size_data]

theorem leaf_bitVector (hp : pos0 ≤ e) (hn : D.node? i = some n) (hk : n.kind = kindBitVector)
    (hsz : n.sszSize = (n.length + 7) / 8) (hmem : n.memSize = (n.length + 7) / 8) (hl : n.length ≠ 0)
    (s : SlotRef) (hs : s.form = formPlace) (scope rel : Nat) (st : DState) (hpos : st.pos = pos0 + rel)
    (hrel : rel ≤ e - pos0) :
    Res D e pos0 i s st (V010.deser (.bitVector n.length) (dat m pos0 e) rel scope)
      (decLeaf m n s.p scope e st) := by
  have hr := EncodeComposes.nodeRec_of hn
  rw [V010.deser]
  unfold decLeaf
  by_cases h1 : scope = (n.length + 7) / 8
  · rw [if_neg (by simpa using h1), if_neg (show ¬scope ≠ n.sszSize by omega), read_eq]
    by_cases h2 : rel + scope ≤ e - pos0
    · rw [if_pos h2, if_neg (by omega), if_neg (by intro h; rw [hk] at h; exact absurd h.1 (by decide))]
      dsimp only
      unfold V010.bitVectorBytes
      have hw : 1 ≤ scope := by omega
      have hb : (bytesAt m (pos0 + rel) scope)[(bytesAt m (pos0 + rel) scope).size - 1]! =
          byteAt m (st.pos + n.sszSize - 1) := by
        rw [bytesAt_size]
        rw [getElem!_pos (bytesAt m (pos0 + rel) scope) (scope - 1) (by rw [bytesAt_size]; omega),
          bytesAt_getElem]
        congr 1; omega
      rw [hb]
      by_cases h3 : n.length % 8 ≠ 0 ∧ byteAt m (st.pos + n.sszSize - 1) >>> UInt8.ofNat (n.length % 8) ≠ 0
      · rw [if_pos h3, if_pos ⟨hk, h3.1, (shift_ne_zero _ _ (by omega)).mp h3.2⟩]; rfl
      · rw [if_neg h3, if_neg (by
          intro h; apply h3; exact ⟨h.2.1, (shift_ne_zero _ _ (by omega)).mpr h.2.2⟩)]
        refine ⟨_, rfl, by simp only [DState.store]; omega, h2, ?_⟩
        exact after_leaf s hs (by rw [hr]; omega) _ _ _ (imgF_bitVector hn hk (by omega) _)
          (by rw [hr, data_size, packBits_size, hmem])
    · rw [if_neg h2, if_pos (by omega)]; rfl
  · rw [if_pos (by simpa using h1), if_pos (show scope ≠ n.sszSize by omega)]; rfl

theorem leaf_bool (hp : pos0 ≤ e) (hn : D.node? i = some n) (hk : n.kind = kindBoolean)
    (hsz : n.sszSize = 1) (hmem : n.memSize = 1)
    (s : SlotRef) (hs : s.form = formPlace) (scope rel : Nat) (st : DState) (hpos : st.pos = pos0 + rel)
    (hrel : rel ≤ e - pos0) :
    Res D e pos0 i s st (V010.deser .bool (dat m pos0 e) rel scope) (decLeaf m n s.p scope e st) := by
  have hr := EncodeComposes.nodeRec_of hn
  rw [V010.deser]
  unfold decLeaf
  by_cases h1 : scope = 1
  · rw [if_neg (by simpa using h1), if_neg (show ¬scope ≠ n.sszSize by omega)]
    by_cases h2 : rel + 1 ≤ e - pos0
    · have hg : (dat m pos0 e).extract rel (min (rel + 1) (dat m pos0 e).size) = bytesAt m (pos0 + rel) 1 := by
        rw [bytesAt_size, Nat.min_eq_left h2, bytesAt_extract]; congr 1; omega
      rw [hg, if_neg (by omega)]
      dsimp only
      unfold V010.boolBytes
      rw [bytesAt_size, if_neg (show ¬(1 : Nat) ≠ 1 by decide)]
      have h0 : (bytesAt m (pos0 + rel) 1)[0]! = byteAt m st.pos := by
        rw [getElem!_pos (bytesAt m (pos0 + rel) 1) 0 (by rw [bytesAt_size]; omega), bytesAt_getElem, hpos, Nat.add_zero]
      rw [h0]
      by_cases h3 : byteAt m st.pos = 0
      · rw [if_pos h3, if_neg (by intro h; rw [h3] at h; exact absurd h.2 (by decide)),
          if_neg (by intro h; rw [hk] at h; exact absurd h.1 (by decide))]
        refine ⟨_, rfl, by simp only [DState.store]; omega, h2, ?_⟩
        exact after_leaf s hs (by rw [hr]; omega) _ _ _ (imgF_bool hn hk (by omega) _) (by rw [hr, hmem]; rfl)
      by_cases h4 : byteAt m st.pos = 1
      · rw [if_neg h3, if_pos h4, if_neg (by intro h; rw [h4] at h; exact absurd h.2 (by decide)),
          if_neg (by intro h; rw [hk] at h; exact absurd h.1 (by decide))]
        refine ⟨_, rfl, by simp only [DState.store]; omega, h2, ?_⟩
        exact after_leaf s hs (by rw [hr]; omega) _ _ _ (imgF_bool hn hk (by omega) _) (by rw [hr, hmem]; rfl)
      · have h3' : (byteAt m st.pos).toNat ≠ 0 := fun h => h3 (UInt8.toNat_inj.mp h)
        have h4' : (byteAt m st.pos).toNat ≠ 1 := fun h => h4 (UInt8.toNat_inj.mp h)
        rw [if_neg h3, if_neg h4, if_pos (show n.kind = kindBoolean ∧ 1 < (byteAt m st.pos).toNat from
          ⟨hk, by omega⟩)]
        rfl
    · have hg : ((dat m pos0 e).extract rel (min (rel + 1) (dat m pos0 e).size)).size = 0 := by
        simp only [ByteArray.size_extract, bytesAt_size]; omega
      rw [if_pos (by omega)]
      dsimp only
      unfold V010.boolBytes
      rw [if_pos (by rw [hg]; decide)]; rfl
  · rw [if_pos (by simpa using h1), if_pos (show scope ≠ n.sszSize by omega)]; rfl

end Ssz.Proofs.Reference.DecodeComposes
