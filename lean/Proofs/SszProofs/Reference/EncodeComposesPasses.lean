import SszProofs.Reference.EncodeComposesBytes

/-!
The element loop (`encElems`) and the container loop (`encFields`) of the encode
walk, given recursive calls that append their encodings, give EthLib's layout of
the parts; and EthLib's element and field encodings taken apart.
-/
namespace Ssz.Proofs.Reference.EncodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

/-! ## EthLib's parts -/

theorem serializeEachFrom_inv (e : Desc) : ∀ (vs : List Value) (done res : List ByteArray),
    serializeEachFrom e vs done = .ok res →
      ∃ parts, res = done.reverse ++ parts ∧ parts.length = vs.length ∧
        ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length), EthLib.Serialization.Ssz.serialize e vs[k] = .ok parts[k]
  | [], done, res, h => by
    simp only [serializeEachFrom, Except.ok.injEq] at h
    exact ⟨[], by simp [h], rfl, fun k h₁ => absurd h₁ (by simp)⟩
  | v :: vs, done, res, h => by
    rw [serializeEachFrom] at h
    cases hv : EthLib.Serialization.Ssz.serialize e v with
    | error _ => rw [hv] at h; simp [bind, Except.bind] at h
    | ok p =>
      rw [hv] at h
      simp only [bind, Except.bind] at h
      obtain ⟨ps, hr, hl, hk⟩ := serializeEachFrom_inv e vs (p :: done) res h
      refine ⟨p :: ps, by simp [hr], by simp [hl], ?_⟩
      intro k h₁ h₂
      cases k with
      | zero => simpa using hv
      | succ k => simpa using hk k (by simpa using h₁) (by simpa using h₂)

theorem serializeEach_inv (e : Desc) (vs : List Value) (parts : List ByteArray)
    (h : serializeEach e vs = .ok parts) :
    parts.length = vs.length ∧
      ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length), EthLib.Serialization.Ssz.serialize e vs[k] = .ok parts[k] := by
  cases vs with
  | nil =>
    simp only [serializeEach, Except.ok.injEq] at h
    subst h; exact ⟨rfl, fun k h₁ => absurd h₁ (by simp)⟩
  | cons v vs =>
    rw [serializeEach] at h
    cases hv : EthLib.Serialization.Ssz.serialize e v with
    | error _ => rw [hv] at h; simp [bind, Except.bind] at h
    | ok p =>
      rw [hv] at h
      simp only [bind, Except.bind] at h
      obtain ⟨ps, hr, hl, hk⟩ := serializeEachFrom_inv e vs [p] parts h
      subst hr
      refine ⟨by simp [hl], ?_⟩
      intro k h₁ h₂
      cases k with
      | zero => simpa using hv
      | succ k => simpa using hk k (by simpa using h₁) (by simpa using h₂)

theorem serializeFieldsFrom_inv : ∀ (ds : List Desc) (vs : List Value) (done res : List ByteArray),
    serializeFieldsFrom ds vs done = .ok res →
      ∃ parts, res = done.reverse ++ parts ∧ parts.length = vs.length ∧ ds.length = vs.length ∧
        ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length) (h₃ : k < ds.length),
          EthLib.Serialization.Ssz.serialize ds[k] vs[k] = .ok parts[k]
  | [], [], done, res, h => by
    simp only [serializeFieldsFrom, Except.ok.injEq] at h
    exact ⟨[], by simp [h], rfl, rfl, fun k h₁ => absurd h₁ (by simp)⟩
  | [], _ :: _, _, _, h => by simp [serializeFieldsFrom] at h
  | _ :: _, [], _, _, h => by simp [serializeFieldsFrom] at h
  | d :: ds, v :: vs, done, res, h => by
    rw [serializeFieldsFrom] at h
    cases hv : EthLib.Serialization.Ssz.serialize d v with
    | error _ => rw [hv] at h; simp [bind, Except.bind] at h
    | ok p =>
      rw [hv] at h
      simp only [bind, Except.bind] at h
      obtain ⟨ps, hr, hl, hdl, hk⟩ := serializeFieldsFrom_inv ds vs (p :: done) res h
      refine ⟨p :: ps, by simp [hr], by simp [hl], by simp [hdl], ?_⟩
      intro k h₁ h₂ h₃
      cases k with
      | zero => simpa using hv
      | succ k => simpa using hk k (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)

theorem serializeFields_inv (ds : List Desc) (vs : List Value) (parts : List ByteArray)
    (h : serializeFields ds vs = .ok parts) :
    parts.length = vs.length ∧ ds.length = vs.length ∧
      ∀ k (h₁ : k < vs.length) (h₂ : k < parts.length) (h₃ : k < ds.length),
        EthLib.Serialization.Ssz.serialize ds[k] vs[k] = .ok parts[k] := by
  match ds, vs, h with
  | [], [], h =>
    simp only [serializeFields, Except.ok.injEq] at h
    subst h; exact ⟨rfl, rfl, fun k h₁ => absurd h₁ (by simp)⟩
  | [], _ :: _, h => simp [serializeFields] at h
  | _ :: _, [], h => simp [serializeFields] at h
  | d :: ds, v :: vs, h =>
    rw [serializeFields] at h
    cases hv : EthLib.Serialization.Ssz.serialize d v with
    | error _ => rw [hv] at h; simp [bind, Except.bind] at h
    | ok p =>
      rw [hv] at h
      simp only [bind, Except.bind] at h
      obtain ⟨ps, hr, hl, hdl, hk⟩ := serializeFieldsFrom_inv ds vs [p] parts h
      subst hr
      refine ⟨by simp [hl], by simp [hdl], ?_⟩
      intro k h₁ h₂ h₃
      cases k with
      | zero => simpa using hv
      | succ k => simpa using hk k (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)

theorem zip_const (b : Bool) (parts : List ByteArray) :
    List.zipWith Prod.mk (parts.map fun _ => b) parts = parts.map fun p => (b, p) := by
  induction parts with
  | nil => rfl
  | cons p ps ih => simp [ih]

/-- The layout of a sequence: the parts with the element type's fixedness. -/
def seqLayout (b : Bool) (parts : List ByteArray) : ByteArray :=
  let sl := parts.map fun p => (b, p)
  headZ sl.length (headWidth sl) sl ++ bodiesOfFrom sl .empty

theorem assembleSequence_eq (ed : Desc) (parts : List ByteArray) (bytes : ByteArray)
    (h : assembleSequence ed parts = .ok bytes) : bytes = seqLayout ed.isFixed parts := by
  unfold assembleSequence at h
  have := assemble_eq _ _ _ h
  rw [zip_const] at this
  exact this

/-! ## Slot lists of one kind -/

theorem headZ_true : ∀ (parts : List ByteArray) (acc : ByteArray) (j s : Nat),
    acc ++ headZ j s (parts.map fun p => (true, p)) = parts.foldl (fun t p => t ++ p) acc
  | [], acc, _, _ => by simp [headZ, append_empty]
  | p :: ps, acc, j, s => by
    simp only [List.map_cons, headZ, List.foldl_cons]
    rw [← headZ_true ps (acc ++ p) (j - 1) s, ByteArray.append_assoc]

theorem bodies_true : ∀ (parts : List ByteArray) (out : ByteArray),
    bodiesOfFrom (parts.map fun p => (true, p)) out = out
  | [], _ => rfl
  | p :: ps, out => by simp only [List.map_cons, bodiesOfFrom]; exact bodies_true ps out

theorem headZ_false0 : ∀ (parts : List ByteArray) (s : Nat),
    headZ 0 s (parts.map fun p => (false, p)) = holeBytes (4 * parts.length)
  | [], _ => by
    apply ba_eq; simp [headZ, holeBytes, ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
  | p :: ps, s => by
    simp only [List.map_cons, headZ, List.length_cons]
    rw [headZ_false0 ps, show 4 * (ps.length + 1) = 4 + 4 * ps.length by omega, holeBytes_add]

theorem hw_false : ∀ (parts : List ByteArray), headWidth (parts.map fun p => (false, p)) = 4 * parts.length
  | [] => rfl
  | p :: ps => by simp only [List.map_cons, hw_cons, hw_false ps, List.length_cons]; simp; omega

theorem seqLayout_true (parts : List ByteArray) :
    seqLayout true parts = parts.foldl (fun t p => t ++ p) .empty := by
  unfold seqLayout
  simp only
  rw [bodies_true, append_empty, ← headZ_true parts .empty, empty_append]

/-! ## The element loop -/

theorem elems_basic (D : Descriptor) (m : Memory) (child : EncChild) (e count a : Nat) (out : ByteArray)
    (hs : (nodeRec D e).sszSize ≠ 0) (hk : (nodeRec D e).kind ≤ kindBoolean) :
    encElems D m child e count a out = out ++ bytesAt m a (count * (nodeRec D e).sszSize) := by
  simp [encElems, hs, hk]

theorem elems_composite (D : Descriptor) (m : Memory) (child : EncChild) (e count a : Nat) (out : ByteArray)
    (parts : List ByteArray) (hl : parts.length = count)
    (hs : (nodeRec D e).sszSize ≠ 0) (hk : ¬(nodeRec D e).kind ≤ kindBoolean)
    (hc : ∀ k (h : k < count), ∀ o, child e ⟨a + k * (nodeRec D e).memSize, a + k * (nodeRec D e).memSize, formPlace⟩ o =
      o ++ parts[k]'(by omega)) :
    encElems D m child e count a out = out ++ seqLayout true parts := by
  simp only [encElems, hs, hk, ne_eq, not_false_eq_true, if_true, if_false]
  have hf : (fun o k => child e ⟨a + k * (nodeRec D e).memSize, a + k * (nodeRec D e).memSize, formPlace⟩ o) =
      (fun o x => if (fun _ => false) x then o ++ holeBytes 4 else
        (fun k o => child e ⟨a + k * (nodeRec D e).memSize, a + k * (nodeRec D e).memSize, formPlace⟩ o) x o) := by
    funext o x; simp
  rw [hf, fixedPass (fun (_ : Nat) => false) _ (List.range count) (parts.map fun p => (true, p)) out 0
    (by simp [hl])]
  · rw [seqLayout_true, ← headZ_true parts .empty 0 0, empty_append]
  · intro k h₁ h₂
    simp only [List.getElem_map, List.getElem_range, Bool.not_true]
    exact ⟨trivial, fun _ o => hc k (by simpa using h₁) o⟩

theorem elems_var (D : Descriptor) (m : Memory) (child : EncChild) (e count a : Nat) (out : ByteArray)
    (parts : List ByteArray) (hl : parts.length = count) (hs : (nodeRec D e).sszSize = 0)
    (hc : ∀ k (h : k < count), ∀ o, child e ⟨walkFrom m k a, walkFrom m k a, formNested⟩ o = o ++ parts[k]'(by omega)) :
    encElems D m child e count a out = out ++ seqLayout false parts := by
  simp only [encElems, hs, ne_eq, not_true_eq_false, if_false]
  have hf : (fun o k => child e ⟨walkFrom m k a, walkFrom m k a, formNested⟩
        (patchOffset o (out.size + 4 * k) (o.size - out.size))) =
      (fun o x => if (fun _ => true) x then
        (fun k o => child e ⟨walkFrom m k a, walkFrom m k a, formNested⟩ o) x
          (patchOffset o (out.size + (fun k => 4 * k) x) (o.size - out.size)) else o) := by
    funext o x; simp
  rw [hf]
  have hv := varPass (fun (_ : Nat) => true) (fun k => 4 * k)
    (fun k o => child e ⟨walkFrom m k a, walkFrom m k a, formNested⟩ o) out (parts.map fun p => (false, p))
    (List.range count) [] (parts.map fun p => (false, p)) (out ++ holeBytes (4 * count)) (by simp) (by simp [hl])
  rw [hv, ByteArray.append_assoc]
  · rfl
  · intro k h₁ h₂
    simp only [List.getElem_map, List.getElem_range, Bool.not_false, List.nil_append]
    refine ⟨trivial, fun _ o => hc k (by simpa using h₁) o, ?_⟩
    rw [← List.map_take, hw_false]
    simp only [List.length_range, List.length_map] at h₁ h₂
    simp; omega
  · rw [List.length_nil, headZ_false0, hl]
    simp [bodiesOfFrom, append_empty]

/-! ## The container loop -/

theorem fields_eq (D : Descriptor) (child : EncChild) (n : TypeNode) (v : Nat) (out : ByteArray)
    (fs : List TypeField) (hfs : fieldRecs D n = fs) (sl : Slots) (hl : sl.length = fs.length)
    (h : ∀ k (h₁ : k < fs.length) (h₂ : k < sl.length), fieldVariable fs[k] = !sl[k].1 ∧
      (∀ o, child fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ o = o ++ sl[k].2) ∧
      fs[k].sszOffset = headWidth (sl.take k)) :
    encFields D child n v out = out ++ (headZ sl.length (headWidth sl) sl ++ bodiesOfFrom sl .empty) := by
  show encVarPass child v out.size (fieldRecs D n) (encFixedPass child v (fieldRecs D n) out) = _
  rw [hfs]
  unfold encFixedPass encVarPass
  rw [fixedPass fieldVariable (fun f o => child f.node ⟨v + f.memOffset, v, formPlace⟩ o) fs sl out
    (headWidth sl) hl (fun k h₁ h₂ => ⟨(h k h₁ h₂).1, fun _ => (h k h₁ h₂).2.1⟩)]
  rw [varPass fieldVariable TypeField.sszOffset (fun f o => child f.node ⟨v + f.memOffset, v, formPlace⟩ o)
    out sl fs [] sl _ (by simp) hl (fun k h₁ h₂ => ⟨(h k h₁ h₂).1, fun _ => (h k h₁ h₂).2.1,
      by simpa using (h k h₁ h₂).2.2⟩) (by simp [bodiesOfFrom, append_empty]), ByteArray.append_assoc]

end Ssz.Proofs.Reference.EncodeComposes
