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

/-! ## The v0.1.0 parts -/

theorem verdict_ok_inj {ok : Bool} {b c : ByteArray} (h : verdict ok b = .ok c) : ok = true ∧ b = c := by
  cases ok
  · cases h
  · simp only [verdict, if_true, Except.ok.injEq] at h; exact ⟨rfl, h⟩

/-- Each element's verdict gives the verdict of the parts. -/
theorem serializeEach_verdict (e : Desc) : ∀ (vs : List Value) (parts : List ByteArray) (oks : List Bool),
    parts.length = vs.length → oks.length = vs.length →
    (∀ k (h₁ : k < vs.length) (h₂ : k < parts.length) (h₃ : k < oks.length),
      V010Encode.serialize e vs[k] = verdict oks[k] parts[k]) →
    V010Encode.serializeEach e vs = if oks.all id then .ok parts else .error Status.RANGE
  | [], [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _, _ => by simp at h
  | [], [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ => by simp at h
  | v :: vs, p :: parts, ok :: oks, hl, hol, hk => by
    have h0 := hk 0 (by simp) (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have hrec := serializeEach_verdict e vs parts oks (by simpa using hl) (by simpa using hol)
      (fun k h₁ h₂ h₃ => by simpa using hk (k + 1) (by simp; omega) (by simp; omega) (by simp; omega))
    rw [V010Encode.serializeEach, h0, hrec]
    cases ok
    · simp [verdict]
    · cases hall : oks.all id <;> simp [verdict, hall]

/-- Each field's verdict gives the verdict of the parts. -/
theorem serializeFields_verdict : ∀ (ds : List Desc) (vs : List Value) (parts : List ByteArray) (oks : List Bool),
    ds.length = vs.length → parts.length = vs.length → oks.length = vs.length →
    (∀ k (h₀ : k < ds.length) (h₁ : k < vs.length) (h₂ : k < parts.length) (h₃ : k < oks.length),
      V010Encode.serialize ds[k] vs[k] = verdict oks[k] parts[k]) →
    V010Encode.serializeFields ds vs = if oks.all id then .ok parts else .error Status.RANGE
  | [], [], [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | [], [], _ :: _, _, _, h, _, _ => by simp at h
  | [], [], [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, h, _ => by simp at h
  | d :: ds, v :: vs, p :: parts, ok :: oks, hdl, hl, hol, hk => by
    have h0 := hk 0 (by simp) (by simp) (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have hrec := serializeFields_verdict ds vs parts oks (by simpa using hdl) (by simpa using hl)
      (by simpa using hol) (fun k h₀ h₁ h₂ h₃ => by
        simpa using hk (k + 1) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega))
    rw [V010Encode.serializeFields, h0, hrec]
    cases ok
    · simp [verdict]
    · cases hall : oks.all id <;> simp [verdict, hall]

/-- The verdict of a sequence whose elements have the verdicts `oks` and the bytes `parts`. -/
theorem seq_verdict (ed : Desc) (parts : List ByteArray) (oks : List Bool) :
    (match (if oks.all id then Except.ok parts else Except.error Status.RANGE : Except Nat (List ByteArray)) with
      | .ok ps => V010Encode.layout (ps.map fun _ => ed.isFixed) ps
      | .error c => .error c) =
      verdict (offsetsOk (headWidth (parts.map fun p => (ed.isFixed, p))) (parts.map fun p => (ed.isFixed, p)) &&
        oks.all id) (seqLayout ed.isFixed parts) := by
  cases h : oks.all id
  · simp [verdict]
  · simp only [if_true, Bool.and_true]
    rw [layout_eq, zip_const]
    rfl

/-! ## The element loop with refusals -/

theorem elemsC_basic (D : Descriptor) (m : Memory) (child : EncChildC) (e count a : Nat) (out : ByteArray)
    (hs : (nodeRec D e).sszSize ≠ 0) (hk : (nodeRec D e).kind ≤ kindBoolean) :
    encElemsC D m child e count a out = .ok (out ++ bytesAt m a (count * (nodeRec D e).sszSize)) := by
  simp [encElemsC, hs, hk]

theorem elemsC_composite (D : Descriptor) (m : Memory) (child : EncChild) (childC : EncChildC)
    (e count a : Nat) (out : ByteArray)
    (hs : (nodeRec D e).sszSize ≠ 0) (hk : ¬(nodeRec D e).kind ≤ kindBoolean)
    (hc : ∀ k, k < count → ∀ o,
      childC e ⟨a + k * (nodeRec D e).memSize, a + k * (nodeRec D e).memSize, formPlace⟩ o =
        .ok (child e ⟨a + k * (nodeRec D e).memSize, a + k * (nodeRec D e).memSize, formPlace⟩ o)) :
    encElemsC D m childC e count a out = .ok (encElems D m child e count a out) := by
  simp only [encElemsC, encElems, hs, hk, ne_eq, not_false_eq_true, if_true, if_false]
  apply foldlM_ok
  intro k hk' o
  exact hc k (by simpa using hk') o

theorem elemsC_var (D : Descriptor) (m : Memory) (childC : EncChildC) (e count a : Nat) (out : ByteArray)
    (parts : List ByteArray) (oks : List Bool) (hl : parts.length = count) (hol : oks.length = count)
    (hs : (nodeRec D e).sszSize = 0)
    (hc : ∀ k (h : k < count), ∀ o, childC e ⟨walkFrom m k a, walkFrom m k a, formNested⟩ o =
      verdict (oks[k]'(by omega)) (o ++ parts[k]'(by omega))) :
    encElemsC D m childC e count a out =
      verdict (offsetsOk (4 * count) (parts.map fun p => (false, p)) && oks.all id)
        (out ++ seqLayout false parts) := by
  simp only [encElemsC, hs, ne_eq, not_true_eq_false, if_false]
  have hf : (fun o k => if o.size - out.size < 2 ^ 32 then
        childC e ⟨walkFrom m k a, walkFrom m k a, formNested⟩ (patchOffset o (out.size + 4 * k) (o.size - out.size))
      else Except.error Status.RANGE) =
      (fun o x => if (fun _ => true) x then
        (if o.size - out.size < 2 ^ 32 then
          (fun k o => childC e ⟨walkFrom m k a, walkFrom m k a, formNested⟩ o) x
            (patchOffset o (out.size + (fun k => 4 * k) x) (o.size - out.size))
        else Except.error Status.RANGE) else Except.ok o) := by
    funext o x; simp
  rw [hf]
  have hv := varPassC (fun (_ : Nat) => true) (fun k => 4 * k)
    (fun k o => childC e ⟨walkFrom m k a, walkFrom m k a, formNested⟩ o) out (parts.map fun p => (false, p))
    (List.range count) oks [] (parts.map fun p => (false, p)) (out ++ holeBytes (4 * count)) (by simp)
    (by simp [hl]) (by simp [hol])
  rw [hv, ByteArray.append_assoc]
  · unfold seqLayout
    simp only [bodyWidth, bodyWidthFrom, Nat.add_zero, hw_false, hl]
  · intro k h₁ h₂ h₃
    simp only [List.getElem_map, List.getElem_range, Bool.not_false, List.nil_append]
    refine ⟨trivial, fun _ o => hc k (by simpa using h₁) o, fun h => absurd h (by decide), ?_⟩
    rw [← List.map_take, hw_false]
    simp only [List.length_range, List.length_map] at h₁ h₂
    simp; omega
  · rw [List.length_nil, headZ_false0, hl]
    simp [bodiesOfFrom]

/-! ## The container loop with refusals -/

theorem fieldsC_eq (D : Descriptor) (child : EncChild) (childC : EncChildC) (n : TypeNode) (v : Nat)
    (out : ByteArray) (fs : List TypeField) (hfs : fieldRecs D n = fs) (sl : Slots) (oks : List Bool)
    (hl : sl.length = fs.length) (hol : oks.length = fs.length)
    (h : ∀ k (h₁ : k < fs.length) (h₂ : k < sl.length) (h₃ : k < oks.length), fieldVariable fs[k] = !sl[k].1 ∧
      (∀ o, child fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ o = o ++ sl[k].2) ∧
      (∀ o, childC fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ o = verdict oks[k] (o ++ sl[k].2)) ∧
      (sl[k].1 = true → oks[k] = true) ∧
      fs[k].sszOffset = headWidth (sl.take k)) :
    encFieldsC D childC n v out =
      verdict (offsetsOk (headWidth sl) sl && oks.all id)
        (out ++ (headZ sl.length (headWidth sl) sl ++ bodiesOfFrom sl .empty)) := by
  unfold encFieldsC
  dsimp only
  rw [hfs]
  unfold encFixedPassC encVarPassC
  rw [fixedPassC fieldVariable (fun f o => child f.node ⟨v + f.memOffset, v, formPlace⟩ o)
    (fun f o => childC f.node ⟨v + f.memOffset, v, formPlace⟩ o) fs out (by
      intro x hx hv o'
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨h1, h2, h3, h4, _⟩ := h k hk (by omega) (by omega)
      have hin : sl[k].1 = true := by rw [hv] at h1; simpa using h1.symm
      show childC fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ o' =
        .ok (child fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ o')
      rw [h3 o', h4 hin, h2 o']; rfl)]
  dsimp only
  rw [fixedPass fieldVariable (fun f o => child f.node ⟨v + f.memOffset, v, formPlace⟩ o) fs sl out
    (headWidth sl) hl (fun k h₁ h₂ => ⟨(h k h₁ h₂ (by omega)).1, fun _ => (h k h₁ h₂ (by omega)).2.1⟩)]
  have hv := varPassC fieldVariable TypeField.sszOffset
    (fun f o => childC f.node ⟨v + f.memOffset, v, formPlace⟩ o) out sl fs oks [] sl
    (out ++ headZ 0 (headWidth sl) sl) (by simp) hl hol
    (fun k h₁ h₂ h₃ => ⟨(h k h₁ h₂ h₃).1, fun _ => (h k h₁ h₂ h₃).2.2.1, (h k h₁ h₂ h₃).2.2.2.1,
      by simpa using (h k h₁ h₂ h₃).2.2.2.2⟩) (by simp [bodiesOfFrom])
  rw [hv, ByteArray.append_assoc]
  simp only [bodyWidth, bodyWidthFrom, Nat.add_zero]

/-- A container whose fields are all of fixed-size types refuses nothing. -/
theorem fieldsC_fixed (D : Descriptor) (child : EncChild) (childC : EncChildC) (n : TypeNode) (v : Nat)
    (out : ByteArray) (hv : ∀ f ∈ fieldRecs D n, fieldVariable f = false)
    (hc : ∀ f ∈ fieldRecs D n, ∀ o, childC f.node ⟨v + f.memOffset, v, formPlace⟩ o =
      .ok (child f.node ⟨v + f.memOffset, v, formPlace⟩ o)) :
    encFieldsC D childC n v out = .ok (encFields D child n v out) := by
  unfold encFieldsC encFields encFixedPassC encVarPassC encFixedPass encVarPass
  dsimp only
  rw [foldlM_ok (fun o f => if fieldVariable f then o ++ holeBytes 4
    else child f.node ⟨v + f.memOffset, v, formPlace⟩ o) _ _ _ (by
      intro x hx o'
      simp only [hv x hx, Bool.false_eq_true, if_false]
      exact hc x hx o')]
  dsimp only
  apply foldlM_ok
  intro x hx o'
  simp [hv x hx]

/-- A list picked entry by entry. -/
theorem exists_list {β : Type} (P : Nat → β → Prop) : ∀ (n : Nat), (∀ k, k < n → ∃ b, P k b) →
    ∃ l : List β, l.length = n ∧ ∀ k (h : k < l.length), P k l[k]
  | 0, _ => ⟨[], rfl, fun k h => absurd h (by simp)⟩
  | n + 1, h => by
    obtain ⟨l, hl, hk⟩ := exists_list P n (fun k hk => h k (by omega))
    obtain ⟨b, hb⟩ := h n (by omega)
    refine ⟨l ++ [b], by simp [hl], ?_⟩
    intro k hk'
    by_cases hkn : k < l.length
    · rw [List.getElem_append_left hkn]; exact hk k hkn
    · have : k = n := by simp [hl] at hk'; omega
      subst this
      rw [List.getElem_append_right (by omega)]
      simpa [hl] using hb

theorem all_replicate_true (n : Nat) : (List.replicate n true).all id = true := by
  simp

end Ssz.Proofs.Reference.EncodeComposes
