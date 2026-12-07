import SszProofs.ARM64.ssz_encode_value.Cont1

/-! Reference acceptance of the encoder's leaf and fixed-size branches and of
the completed offset loops. Each checked pass follows the unchecked walk up to
its first error. These facts connect the native refusal branches to the pinned
reference result. -/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.Layout Ssz.Reference Ssz.Contract.EncodeValue
open Ssz.Proofs.Reference.CallSite.EncodeChild
open Ssz.Proofs.Reference.EncodeComposes (verdict verdict_ok_inj)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

abbrev Accepted (m : Bytes) (a : Args) :=
  ∃ bytes, encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .ok bytes

abbrev CheckedWalk (m : Bytes) (a : Args) :=
  encWalkC (D m a) m (fuelC (D m a))

theorem accepted_of_step {m : Bytes} {a : Args} (he : entry m a) {bytes : ByteArray}
    (h : encStepC (D m a) m (CheckedWalk m a) (nodeIndex m a) (slotRef m a) .empty = .ok bytes) :
    Accepted m a := by
  obtain ⟨⟨valid, _⟩, _, _, _, slot, _⟩ := he
  have eq := (Ssz.Proofs.Reference.EncodeComposes.encodeComposes m a.desc _ _ valid slot.1 slot.2.1).1.symm
  change encodeValue (D m a) m (nodeIndex m a) (slotRef m a) =
    encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a) at eq
  unfold encodeWalkC at eq
  rw [valueFuel_eq] at eq
  exact ⟨bytes, eq.trans h⟩

theorem foldlM_ok_of_steps {α β : Type} (one : β → α → β) (checked : β → α → Except Nat β) :
    ∀ (xs : List α) (init : β),
      (∀ k (hk : k < xs.length), let o := (xs.take k).foldl one init
        checked o xs[k] = .ok (one o xs[k])) →
      xs.foldlM checked init = .ok (xs.foldl one init)
  | [], init, _ => by simp [pure, Except.pure]
  | x :: xs, init, steps => by
    have first : checked init x = .ok (one init x) := steps 0 (by simp)
    rw [List.foldlM_cons, first, List.foldl_cons]
    change xs.foldlM checked (one init x) = .ok (xs.foldl one (one init x))
    apply foldlM_ok_of_steps one checked
    intro k hk
    exact steps (k + 1) (by simpa using hk)

theorem accepted_leaf {m : Bytes} {a : Args} (he : entry m a)
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .leaf) : Accepted m a := by
  have part {n : TypeNode} {r b : Nat} (h : partBody m n r b = .leaf) :
      ∃ bytes, encPartC (D m a) m (CheckedWalk m a) n r b .empty = .ok bytes := by
    unfold partBody at h
    by_cases hc : n.kind = kindContainer
    · rw [if_pos hc] at h; cases h
    rw [if_neg hc] at h
    by_cases hByte : n.kind = kindByteList
    · exact ⟨_, by unfold encPartC; dsimp only; rw [if_neg hc, if_pos hByte]⟩
    rw [if_neg hByte] at h
    by_cases hBit : n.kind = kindBitList
    · exact ⟨_, by unfold encPartC; dsimp only; rw [if_neg hc, if_neg hByte, if_pos hBit]⟩
    rw [if_neg hBit] at h
    cases h
  suffices ∃ bytes, encStepC (D m a) m (CheckedWalk m a) (nodeIndex m a) (slotRef m a) .empty = .ok bytes by
    obtain ⟨b, h⟩ := this
    exact accepted_of_step he h
  unfold encBody at hb
  unfold encStepC
  dsimp only
  by_cases hf : (slotRef m a).form ≠ formPlace
  · rw [if_pos hf] at hb ⊢
    by_cases hc : (nd m a).kind = kindContainer
    · rw [if_pos hc] at hb; cases hb
    · rw [if_neg hc] at hb ⊢; exact part hb
  rw [if_neg hf] at hb ⊢
  by_cases hs : (nd m a).sszSize = 0
  · rw [if_pos hs] at hb ⊢; exact part hb
  rw [if_neg hs] at hb ⊢
  by_cases hc : (nd m a).kind = kindContainer
  · rw [if_pos hc] at hb; cases hb
  rw [if_neg hc] at hb ⊢
  by_cases hh : (nd m a).kind = kindVector
  · rw [if_pos hh] at hb; cases hb
  exact ⟨_, by rw [if_neg hh]⟩

theorem accepted_fixed_elems {m : Bytes} {a : Args} (he : entry m a) {E c v : Nat}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize ≠ 0) : Accepted m a := by
  suffices ∃ bytes, encStepC (D m a) m (CheckedWalk m a) (nodeIndex m a) (slotRef m a) .empty = .ok bytes by
    obtain ⟨b, h⟩ := this
    exact accepted_of_step he h
  rw [stepC_elems hb]
  unfold encElemsC
  dsimp only
  rw [if_pos hs]
  split
  · exact ⟨_, rfl⟩
  · rename_i hKind
    let step := fun o k => cw m a E (elemSlot (D m a) E v k) o
    let checked := fun o k => CheckedWalk m a E (elemSlot (D m a) E v k) o
    refine ⟨_, foldlM_ok_of_steps step checked (List.range c) .empty ?_⟩
    intro k hk o
    have kc : k < c := by simpa using hk
    obtain ⟨cb, ok, hok, _, _, _, hfixed, _⟩ := child_walk he
      (EncCall.elemFixed (child := cw m a) (out := ByteArray.empty) hb hs hKind kc)
    have q := hfixed hs
    subst ok
    simp only [List.getElem_range, checked, step]
    have eq₁ : CheckedWalk m a E (elemSlot (D m a) E v k) o = verdict true (o ++ cb) := hok.2.2.1 o
    have eq₂ : cw m a E (elemSlot (D m a) E v k) o = o ++ cb := hok.2.1 o
    rw [eq₁, eq₂]
    rfl

theorem accepted_fields {m : Bytes} {a : Args} (he : entry m a) {v : Nat}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (steps : ∀ k (hk : k < (fsl m a).length), FieldAccepted m a v k hk) : Accepted m a := by
  suffices ∃ bytes, encStepC (D m a) m (CheckedWalk m a) (nodeIndex m a) (slotRef m a) .empty = .ok bytes by
    obtain ⟨b, h⟩ := this
    exact accepted_of_step he h
  rw [stepC_fields hb]
  let fs := fsl m a
  let first := fun o f => fixedStep (cw m a) v o f
  let firstC := fun o (f : TypeField) => if fieldVariable f then .ok (o ++ holeBytes 4)
    else CheckedWalk m a f.node (fieldSlot v f) o
  have p1 : encFixedPassC (CheckedWalk m a) v fs .empty = .ok (fs.foldl first .empty) := by
    apply foldlM_ok_of_steps first firstC
    intro k hk o
    by_cases hv : fieldVariable fs[k] = true
    · simp [first, firstC, fixedStep, hv]
    · have hf : fieldVariable fs[k] = false := by simpa using hv
      obtain ⟨cb, ok, hok, _, _, _, hfixed, _⟩ := child_walk he
        (EncCall.fieldFixed (child := cw m a) (out := ByteArray.empty) hb hk hf)
      obtain ⟨n, hn, hnv⟩ := field_node (allValid he) (slotValid he).1 hb hk
      have hssz : (nodeRec (D m a) fs[k].node).sszSize ≠ 0 := by
        rw [Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hn]
        intro hz
        rw [hf, hz] at hnv
        simp at hnv
      have q := hfixed hssz
      subst ok
      simp only [first, firstC, fixedStep, if_neg hv]
      have eq₁ : CheckedWalk m a fs[k].node (fieldSlot v fs[k]) o = verdict true (o ++ cb) := hok.2.2.1 o
      have eq₂ : cw m a fs[k].node (fieldSlot v fs[k]) o = o ++ cb := hok.2.1 o
      rw [eq₁, eq₂]
      rfl
  unfold encFieldsC
  change ∃ bytes, (match encFixedPassC (CheckedWalk m a) v fs .empty with
    | Except.error c => Except.error c
    | Except.ok o => encVarPassC (CheckedWalk m a) v ByteArray.empty.size fs o) = Except.ok bytes
  rw [p1]
  let second := fun o f => varStep (cw m a) v ByteArray.empty.size o f
  let secondC : ByteArray → TypeField → Except Nat ByteArray := fun o f => if fieldVariable f then
    if o.size - ByteArray.empty.size < 2 ^ 32 then
      CheckedWalk m a f.node (fieldSlot v f) (patchOffset o (ByteArray.empty.size + f.sszOffset)
        (o.size - ByteArray.empty.size))
    else .error Ssz.Status.RANGE
    else .ok o
  refine ⟨_, foldlM_ok_of_steps second secondC fs (fs.foldl first .empty) ?_⟩
  intro k hk o
  by_cases hv : fieldVariable fs[k] = true
  · obtain ⟨h32, bytes, hbytes⟩ := steps k hk hv
    obtain ⟨cb, ok, hok, _, _, _, _, _⟩ := child_walk he
      (EncCall.fieldVar (child := cw m a) (out := ByteArray.empty) hb hk hv)
    have q : ok = true := (verdict_ok_inj (hok.1.symm.trans hbytes)).1
    subst ok
    have oe : o = vB m a v k := rfl
    have hs : o.size - ByteArray.empty.size < 2 ^ 32 := by rw [oe]; simpa using h32
    simp only [second, secondC, varStep, if_pos hv, if_pos hs]
    let pt := patchOffset o (ByteArray.empty.size + fs[k].sszOffset) (o.size - ByteArray.empty.size)
    have eq₁ : CheckedWalk m a fs[k].node (fieldSlot v fs[k]) pt = verdict true (pt ++ cb) := hok.2.2.1 pt
    have eq₂ : cw m a fs[k].node (fieldSlot v fs[k]) pt = pt ++ cb := hok.2.1 pt
    change CheckedWalk m a fs[k].node (fieldSlot v fs[k]) pt = .ok (cw m a fs[k].node (fieldSlot v fs[k]) pt)
    rw [eq₁, eq₂]
    rfl
  · simp [second, secondC, varStep, hv]

theorem accepted_var_elems {m : Bytes} {a : Args} (he : entry m a) {E c v : Nat}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0)
    (steps : ∀ k, k < c → ElemAccepted m a E c v k) : Accepted m a := by
  suffices ∃ bytes, encStepC (D m a) m (CheckedWalk m a) (nodeIndex m a) (slotRef m a) .empty = .ok bytes by
    obtain ⟨b, h⟩ := this
    exact accepted_of_step he h
  rw [stepC_elems hb]
  unfold encElemsC
  dsimp only
  rw [if_neg (by simp [hs])]
  let step := nestStep m (cw m a) E v ByteArray.empty.size
  let checked : ByteArray → Nat → Except Nat ByteArray := fun o k =>
    if o.size - ByteArray.empty.size < 2 ^ 32 then
      CheckedWalk m a E (nestSlot m v k)
        (patchOffset o (ByteArray.empty.size + 4 * k) (o.size - ByteArray.empty.size))
    else .error Ssz.Status.RANGE
  refine ⟨_, foldlM_ok_of_steps step checked (List.range c) (ByteArray.empty ++ holeBytes (4 * c)) ?_⟩
  intro k hk o
  have kc : k < c := by simpa using hk
  obtain ⟨h32, bytes, hbytes⟩ := steps k kc
  obtain ⟨cb, ok, hok, _, _, _, _, _⟩ := child_walk he
    (EncCall.elemVar (child := cw m a) (out := ByteArray.empty) hb hs kc)
  have q : ok = true := (verdict_ok_inj (hok.1.symm.trans hbytes)).1
  subst ok
  have o_eq : o = nB m a E c v k := by
    unfold o nB nestBefore step
    rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt kc)]
  have fit : o.size - ByteArray.empty.size < 2 ^ 32 := by
    rw [o_eq]
    simpa using h32
  simp only [List.getElem_range, step, checked, nestStep, if_pos fit]
  let pt := patchOffset o (ByteArray.empty.size + 4 * k) (o.size - ByteArray.empty.size)
  have eq₁ : CheckedWalk m a E (nestSlot m v k) pt = verdict true (pt ++ cb) := hok.2.2.1 pt
  have eq₂ : cw m a E (nestSlot m v k) pt = pt ++ cb := hok.2.1 pt
  change CheckedWalk m a E (nestSlot m v k) pt = .ok (cw m a E (nestSlot m v k) pt)
  rw [eq₁, eq₂]
  rfl

end Ssz.ARM64.ssz_encode_value
