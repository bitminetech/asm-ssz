import SszProofs.Reference.Composition

/-!
Generic facts for `MerkleComposes`: EthLib's `hashTreeRootAt` as an equation in
`Except`, the leaves of a nested layout, the tree of a `Level` against EthLib's
bounded tree, and `mapM` read element by element.
-/
namespace Ssz.Proofs.Reference.MerkleBase

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

/-! ## `mapM`, element by element -/

theorem option_mapM_spec {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r →
      r.length = l.length ∧ ∀ k (h₁ : k < l.length) (h₂ : k < r.length), f l[k] = some r[k]
  | [], r, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; simp
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp only [ha, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq, bind, pure] at h
        subst h
        obtain ⟨hlen, hk⟩ := option_mapM_spec f l bs hl
        refine ⟨by simp [hlen], ?_⟩
        intro k h₁ h₂
        cases k with
        | zero => simpa using ha
        | succ k => simpa using hk k (by simpa using h₁) (by simpa using h₂)

theorem except_mapM_ok {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (r : List β), r.length = l.length →
      (∀ k (h₁ : k < l.length) (h₂ : k < r.length), f l[k] = .ok r[k]) → l.mapM f = .ok r
  | [], r, hlen, _ => by
    cases r with
    | nil => rfl
    | cons _ _ => simp at hlen
  | a :: l, r, hlen, hk => by
    cases r with
    | nil => simp at hlen
    | cons b bs =>
      rw [List.mapM_cons]
      have ha : f a = .ok b := by simpa using hk 0 (by simp) (by simp)
      have hl : l.mapM f = .ok bs :=
        except_mapM_ok f l bs (by simpa using hlen) (fun k h₁ h₂ => by
          simpa using hk (k + 1) (by simpa using h₁) (by simpa using h₂))
      simp only [ha, hl, bind, Except.bind, pure, Except.pure]

/-! ## EthLib's root as an equation -/

/-- The bounded tree of a layout, with its word mixed in. -/
def boundedRoot (chunks : Array ByteArray) (capacity : Nat) (mixin : Option ByteArray) : ByteArray :=
  match mixin with
  | none => subtreeAt chunks (depthFor capacity) 0
  | some w => mixIn (subtreeAt chunks (depthFor capacity) 0) w

theorem hashTreeRootAt_succ (b : Nat) (d : Desc) (v : Value) (leaves : Leaves) (capacity : Nat)
    (mixin : Option ByteArray) (chunks : Array ByteArray)
    (hl : merkleLayout d v = .ok ⟨leaves, some capacity, mixin⟩)
    (hc : layoutChunksAt b ⟨leaves, some capacity, mixin⟩ = .ok chunks)
    (room : chunks.size ≤ capacity) :
    hashTreeRootAt (b + 1) d v = .ok (boundedRoot chunks capacity mixin) := by
  have hc' : layoutChunksWithM (hashTreeRootAtM sha256Hasher b) ⟨leaves, some capacity, mixin⟩ 0 none =
      (Except.ok chunks : Except Err (Array ByteArray)) := hc
  unfold hashTreeRootAt hashTreeRootAtM
  simp only [hl, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.mk,
    ExceptT.run, bind]
  simp only [pure, ExceptT.bindCont, ExceptT.pure, ExceptT.mk]
  rw [hc']
  simp only [merkleizeBoundedUncheckedM, Nat.not_lt.mpr room, if_false, ExceptT.lift, ExceptT.bind,
    ExceptT.mk, bind, ExceptT.bindCont, pure, ExceptT.pure]
  cases mixin with
  | none => rfl
  | some w => rfl

/-- The leaves of a packed layout are its chunks. -/
theorem layoutChunksAt_packed (b : Nat) (chunks : Array ByteArray) (limit : Option Nat)
    (mixin : Option ByteArray) :
    layoutChunksAt b ⟨.packed chunks, limit, mixin⟩ = .ok chunks := by
  show (pure (chunks.extract 0 chunks.size) : ExceptT Err Id (Array ByteArray)).run = _
  rw [Array.extract_size]
  rfl

/-- The leaves of a nested layout whose positions all hold values are their roots. -/
theorem layoutChunksAt_nested (b : Nat) (values : List (Desc × Value)) (limit : Option Nat)
    (mixin : Option ByteArray) (roots : List ByteArray) (hlen : roots.length = values.length)
    (hroot : ∀ k (h₁ : k < values.length) (h₂ : k < roots.length),
      hashTreeRootAt b values[k].1 values[k].2 = .ok roots[k]) :
    layoutChunksAt b ⟨.nested (values.map some), limit, mixin⟩ = .ok roots.toArray := by
  have hm : ∀ (vs : List (Desc × Value)) (rs : List ByteArray), rs.length = vs.length →
      (∀ k (h₁ : k < vs.length) (h₂ : k < rs.length), hashTreeRootAt b vs[k].1 vs[k].2 = .ok rs[k]) →
      ((vs.map some).mapM (fun slot => match slot with
        | none => (pure zeroChunk : ExceptT Err Id ByteArray)
        | some (shape, value) => hashTreeRootAtM sha256Hasher b shape value)).run = .ok rs := by
    intro vs
    induction vs with
    | nil => intro rs h _; cases rs <;> simp_all <;> rfl
    | cons x vs ih =>
      intro rs h hk
      cases rs with
      | nil => simp at h
      | cons r rs =>
        have hx : (hashTreeRootAtM sha256Hasher b x.1 x.2).run = .ok r := by simpa using hk 0 (by simp) (by simp)
        have hrest := ih rs (by simpa using h) (fun k h₁ h₂ => by simpa using hk (k + 1) (by simpa using h₁) (by simpa using h₂))
        simp only [List.map_cons, List.mapM_cons, ExceptT.run_bind, hx, hrest]
        rfl
  unfold layoutChunksAt layoutChunksAtM layoutChunksWithM
  have ht : List.take values.length (List.map some values) = List.map some values := by
    rw [List.take_of_length_le (by simp)]
  simp only [Leaves.count, List.length_map, Option.getD_none, Nat.sub_zero, List.drop_zero,
    ExceptT.run_bind, ht]
  erw [hm values roots hlen hroot]
  rfl

/-! ## Byte arrays -/

theorem ba_ext (a b : ByteArray) (hs : a.size = b.size)
    (h : ∀ i (h₁ : i < a.size) (h₂ : i < b.size), a[i] = b[i]) : a = b := by
  ext1
  apply Array.ext
  · simpa [← ByteArray.size_data] using hs
  · intro i h₁ h₂
    have := h i (by simpa [← ByteArray.size_data] using h₁) (by simpa [← ByteArray.size_data] using h₂)
    simpa [ByteArray.getElem_eq_getElem_data] using this

theorem bytesAt_getElem (m : Memory) (a n i : Nat) (h : i < (bytesAt m a n).size) :
    (bytesAt m a n)[i] = byteAt m (a + i) := by
  simp [bytesAt, ByteArray.getElem_eq_getElem_data]

theorem bytesAt_extract (m : Memory) (a n s w : Nat) :
    (bytesAt m a n).extract s (s + w) = bytesAt m (a + s) (min w (n - s)) := by
  apply ba_ext
  · simp only [ByteArray.size_extract, bytesAt_size]; omega
  · intro i h₁ h₂
    rw [ByteArray.getElem_extract, bytesAt_getElem, bytesAt_getElem, Nat.add_assoc]

theorem bytesAt_append (m : Memory) (a n k : Nat) :
    bytesAt m a n ++ bytesAt m (a + n) k = bytesAt m a (n + k) := by
  apply ba_ext
  · simp [bytesAt_size]
  · intro i h₁ h₂
    rw [bytesAt_getElem]
    by_cases hi : i < n
    · rw [ByteArray.getElem_append_left (by rw [bytesAt_size]; exact hi), bytesAt_getElem]
    · rw [ByteArray.getElem_append_right (by rw [bytesAt_size]; omega), bytesAt_getElem]
      simp only [bytesAt_size]
      congr 1
      omega

/-! ## The tree of a `Level` -/

/-- The word a level mixes in, as EthLib's layout states it. -/
def MixOk (L : Level) : Option ByteArray → Prop
  | none => L.mixin ≠ 1
  | some w => L.mixin = 1 ∧ w = lengthWord L.length

theorem levelRoot_bounded (D : Descriptor) (m : Memory) (f : Nat) (L : Level)
    (chunks : Array ByteArray) (cap : Nat) (mix : Option ByteArray)
    (hcount : L.count = chunks.size) (hdepth : L.depth = depthFor cap)
    (hleaf : ∀ k (h : k < chunks.size), leafRoot D m f L k = chunks[k]) (hmix : MixOk L mix) :
    levelRoot D m (f + 1) L = boundedRoot chunks cap mix := by
  have hsub := subtreeRoot_eq_subtreeAt D m f L chunks hcount
    (fun k hk => by rw [hleaf k hk]; simp [padded, hk]) L.depth 0
  cases mix with
  | none =>
    rw [levelRoot_plain D m f L hmix, hsub, hdepth]; rfl
  | some w =>
    obtain ⟨h1, rfl⟩ := hmix
    rw [levelRoot_mixin D m f L h1, hsub, hdepth]; rfl

/-- Leaf `k` of packed data is chunk `k` of EthLib's packing of the data. -/
theorem packedChunk_eq (m : Memory) (L : Level) (k : Nat)
    (hk : k < (packBytes (bytesAt m L.a L.b)).size) :
    packedChunk m L k = (packBytes (bytesAt m L.a L.b))[k] := by
  unfold packBytes
  rw [Array.getElem_ofFn]
  unfold packedChunk
  simp only
  have hx : (bytesAt m L.a L.b).extract (k * bytesPerChunk) (k * bytesPerChunk + bytesPerChunk) =
      bytesAt m (L.a + 32 * k) (min 32 (L.b - 32 * k)) := by
    rw [bytesAt_extract, Nat.mul_comm k bytesPerChunk]
  rw [hx, bytesAt_size]

/-- The size of EthLib's packing. -/
theorem packBytes_size (data : ByteArray) : (packBytes data).size = (data.size + 31) / 32 := by
  simp [packBytes]

/-- A packed level of the data at `a` is the bounded tree of its packing. -/
theorem levelRoot_packed (D : Descriptor) (m : Memory) (f depth a len mixin length cap : Nat)
    (mix : Option ByteArray) (hdepth : depth = depthFor cap)
    (hmix : MixOk (packedLevel depth a len mixin length) mix) :
    levelRoot D m (f + 1) (packedLevel depth a len mixin length) =
      boundedRoot (packBytes (bytesAt m a len)) cap mix := by
  apply levelRoot_bounded D m f _ _ cap mix _ hdepth _ hmix
  · simp [packedLevel, packBytes_size, bytesAt_size]
  · intro k hk
    rw [leafRoot_eq, if_pos (show (packedLevel depth a len mixin length).mode = modePacked from rfl)]
    exact packedChunk_eq m (packedLevel depth a len mixin length) k hk

/-! ## The correspondence of a level and an EthLib value -/

/-- Level `L` describes EthLib value `v` of type `d`: EthLib's layout of `v` has the
leaves, capacity and word of `L`, and each nested value corresponds to its child level. -/
inductive Corr (D : Descriptor) (m : Memory) : Level → Desc → Value → Prop
  | packed (d : Desc) (v : Value) (depth a len mixin length cap : Nat) (mix : Option ByteArray)
      (hl : merkleLayout d v = .ok ⟨.packed (packBytes (bytesAt m a len)), some cap, mix⟩)
      (room : (packBytes (bytesAt m a len)).size ≤ cap) (hdepth : depth = depthFor cap)
      (hmix : MixOk (packedLevel depth a len mixin length) mix) :
      Corr D m (packedLevel depth a len mixin length) d v
  | nested (L : Level) (d : Desc) (v : Value) (pairs : List (Desc × Value)) (cap : Nat)
      (mix : Option ByteArray)
      (hl : merkleLayout d v = .ok ⟨.nested (pairs.map some), some cap, mix⟩)
      (hmode : L.mode ≠ modePacked) (hcount : L.count = pairs.length) (hdepth : L.depth = depthFor cap)
      (room : pairs.length ≤ cap) (hmix : MixOk L mix)
      (hnest : ∀ k (h : k < pairs.length), pairs[k].1.nesting + 1 ≤ d.nesting)
      (hchild : ∀ k (h : k < pairs.length), Corr D m (childLevel D m L k).1 pairs[k].1 pairs[k].2) :
      Corr D m L d v

end Ssz.Proofs.Reference.MerkleBase
