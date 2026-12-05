import SszProofs.Reference.TopComposesBytes

/-!
`TopComposes`, verdict and size: `DE_TOP` (`deTopWalk`) refuses exactly when the
`ssz_deserialize` reference `Reference.decode` refuses, with the same code (TRUNCATED or
COUNT for a fixed-size top value of the wrong length, TRAILING_BYTES, and every code of
the walk below), and on acceptance gives the size `topImageSize` states.

The bytes of the top image are not part of this statement.
-/
namespace Ssz.Proofs.Reference.TopComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz
  Ssz.Proofs.Reference.MerkleBase Ssz.Proofs.Reference.MerkleNodes Ssz.Proofs.Reference.DecodeComposes

/-- The reference after `decode_bytes`. -/
def refTail (D : Descriptor) (r : Except Nat Value) : Except Nat (Value × Nat) :=
  match r with
  | .error c => .error c
  | .ok v => match topImageSize D D.root v with
    | some size => .ok (v, size)
    | none => .error noCode

/-- The verdict and size agree. -/
def Agree (a : Except Nat (Value × Nat)) (b : Except Nat (DState × Nat)) : Prop :=
  (∀ c, a = .error c ↔ b = .error c) ∧ (∀ val size, a = .ok (val, size) → ∃ st, b = .ok (st, size))

theorem agree_error (c : Nat) : Agree (.error c) (.error c) :=
  ⟨fun _ => ⟨fun h => by injection h with h; rw [h], fun h => by injection h with h; rw [h]⟩,
    fun _ _ h => by cases h⟩

theorem agree_ok (val : Value) (size : Nat) (st : DState) : Agree (.ok (val, size)) (.ok (st, size)) :=
  ⟨fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩,
    fun val' size' h => by injection h with h; injection h with _ h; rw [← h]; exact ⟨st, rfl⟩⟩

/-- `decode_bytes` after the stream decode: TRAILING_BYTES. -/
def dbTail (count : Nat) (R : Except Nat (Value × Nat)) : Except Nat Value :=
  match R with
  | .error c => .error c
  | .ok (val, p) => if p ≠ count then .error Status.TRAILING_BYTES else .ok val

/-- `DE_TOP` after the call, fixed-size root. -/
def fixTail (e ms : Nat) (w : Except Nat DState) : Except Nat (DState × Nat) :=
  match w with
  | .error c => .error c
  | .ok st => if st.pos ≠ e then .error Status.TRAILING_BYTES else .ok (st, ms)

/-- `DE_TOP` after the call, variable-size root. -/
def varTail (e v : Nat) (skip : Bool) (w : Except Nat DState) : Except Nat (DState × Nat) :=
  match w with
  | .error c => .error c
  | .ok st => if skip then .ok (st, st.next - v)
    else if st.pos ≠ e then .error Status.TRAILING_BYTES else .ok (st, st.next - v)

/-- A fixed-size top value: the walk's TRAILING_BYTES check and size `mem_size`. -/
theorem fixed_tail (D : Descriptor) (hn : D.node? D.root = some (nodeRec D D.root)) (e start count v : Nat)
    (s : SlotRef) (hsp : s.form = formPlace)
    (hs : (nodeRec D D.root).sszSize ≠ 0) (he : e = start + count) (st0 : DState) (R : Except Nat (Value × Nat))
    (w : Except Nat DState) (hres : Res D e start D.root s st0 R w) :
    Agree (refTail D (dbTail count R)) (fixTail e (nodeRec D D.root).memSize w) := by
  unfold dbTail fixTail
  cases R with
  | error c => simp only [Res] at hres; rw [hres]; exact agree_error c
  | ok vp =>
    obtain ⟨val, p⟩ := vp
    obtain ⟨st, hw, hp, _, haft⟩ := hres
    rw [hw]
    dsimp only
    by_cases hpc : p ≠ count
    · rw [if_pos hpc, if_pos (by omega)]; exact agree_error _
    · rw [if_neg hpc, if_neg (by omega)]
      unfold After at haft
      rw [if_pos hsp, if_pos hs] at haft
      obtain ⟨_, img, himg, hsize⟩ := haft
      unfold refTail; dsimp only
      rw [topImageSize_fixed D D.root _ hn hs val img (himg _ (valueFuel_ge D D.root 2 (by omega))), hsize]
      exact agree_ok val _ st

/-- A variable-size top value: size `cursor.next − v`; the walk checks TRAILING_BYTES
unless `skip`, where the read always ends at the end. -/
theorem var_tail (D : Descriptor) (hn : D.node? D.root = some (nodeRec D D.root)) (e start count v : Nat)
    (s : SlotRef) (hsp : s.form = formTop) (hsv : s.p = v)
    (hs : (nodeRec D D.root).sszSize = 0) (he : e = start + count) (st0 : DState) (R : Except Nat (Value × Nat))
    (w : Except Nat DState) (hres : Res D e start D.root s st0 R w)
    (skip : Bool) (hskip : skip = true → ∀ val p, R = .ok (val, p) → p = count) :
    Agree (refTail D (dbTail count R)) (varTail e v skip w) := by
  unfold dbTail varTail
  cases R with
  | error c => simp only [Res] at hres; rw [hres]; exact agree_error c
  | ok vp =>
    obtain ⟨val, p⟩ := vp
    obtain ⟨st, hw, hp, _, haft⟩ := hres
    rw [hw]
    dsimp only
    unfold After at haft
    rw [if_neg (by rw [hsp]; decide)] at haft
    obtain ⟨img, himg, hnx, _⟩ := haft
    have hts : topImageSize D D.root val = some img.size :=
      topImageSize_var D D.root _ hn hs val img (himg _ (by split <;> exact valueFuel_ge D D.root _ (by omega)))
    by_cases hk : skip = true
    · have := hskip hk val p rfl
      rw [if_pos hk, if_neg (by omega)]
      unfold refTail; dsimp only; rw [hts, hnx, hsv, Nat.add_sub_cancel_left]
      exact agree_ok val _ st
    · rw [if_neg hk]
      by_cases hpc : p ≠ count
      · rw [if_pos hpc, if_pos (by omega)]; exact agree_error _
      · rw [if_neg hpc, if_neg (by omega)]
        unfold refTail; dsimp only; rw [hts, hnx, hsv, Nat.add_sub_cancel_left]
        exact agree_ok val _ st

end Ssz.Proofs.Reference.TopComposes
