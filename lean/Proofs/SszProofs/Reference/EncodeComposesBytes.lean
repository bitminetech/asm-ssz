import SszProofs.Reference.MerkleBits
import SszReference.Reference.EncodeWalk

/-!
Byte lemmas of `EncodeComposes`: the two passes of the encode walk (holes, then
offsets written in place and bodies appended) give EthLib's `assemble`.

`headZ j s slots` is the fixed part of `slots` whose first `j` slots are done: a
variable slot among them holds its offset, every later variable slot holds a hole
of 4 zero bytes. `s` is the offset of the first body.
-/
namespace Ssz.Proofs.Reference.EncodeComposes

open Crypto.Baseline Ssz.Layout Ssz.Reference EthLib.Serialization.Ssz

/-! ## Bytes as lists -/

/-- `u` written over the 4 bytes at `p` of `h`. -/
def patchAt (h : ByteArray) (p : Nat) (u : ByteArray) : ByteArray :=
  h.extract 0 p ++ u ++ h.extract (p + 4) h.size

theorem ba_eq {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (Array.ext' h)

theorem mk_size (l : List UInt8) : (ByteArray.mk l.toArray).size = l.length := by
  simp [ByteArray.size]

theorem empty_append (a : ByteArray) : ByteArray.empty ++ a = a := by
  rcases a with ⟨⟨al⟩⟩
  apply ba_eq
  simp [ByteArray.data_append, ByteArray.empty, ByteArray.emptyWithCapacity]
  rfl

theorem append_empty (a : ByteArray) : a ++ ByteArray.empty = a := by
  rcases a with ⟨⟨al⟩⟩
  apply ba_eq
  simp [ByteArray.data_append, ByteArray.empty, ByteArray.emptyWithCapacity]
  rfl

theorem patchAt_left (x y u : ByteArray) (p : Nat) :
    patchAt (x ++ y) (x.size + p) u = x ++ patchAt y p u := by
  rcases x with ⟨⟨xl⟩⟩; rcases y with ⟨⟨yl⟩⟩; rcases u with ⟨⟨ul⟩⟩
  apply ba_eq
  simp only [patchAt, ByteArray.data_append, ByteArray.data_extract, Array.toList_append,
    Array.toList_extract, ByteArray.size_append, mk_size]
  simp [List.extract, List.take_append, List.drop_append]
  rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
    show xl.length + p + 4 - xl.length = p + 4 by omega,
    show xl.length + yl.length - (xl.length + p + 4) - (xl.length - (xl.length + p + 4)) = yl.length - (p + 4) by omega]
  simp

theorem patchAt_right (y z u : ByteArray) (p : Nat) (hp : p + 4 ≤ y.size) :
    patchAt (y ++ z) p u = patchAt y p u ++ z := by
  rcases z with ⟨⟨zl⟩⟩; rcases y with ⟨⟨yl⟩⟩; rcases u with ⟨⟨ul⟩⟩
  rw [mk_size] at hp
  apply ba_eq
  simp only [patchAt, ByteArray.data_append, ByteArray.data_extract, Array.toList_append,
    Array.toList_extract, ByteArray.size_append, mk_size]
  simp [List.extract, List.take_append, List.drop_append]
  rw [show p - yl.length = 0 by omega, show p + 4 - yl.length = 0 by omega,
    show yl.length + zl.length - (p + 4) - (yl.length - (p + 4)) = zl.length by omega,
    List.take_of_length_le (l := List.drop (p + 4) yl) (by simp; omega),
    List.take_of_length_le (l := List.drop (p + 4) yl) (by simp)]
  simp

theorem holeBytes_size (n : Nat) : (holeBytes n).size = n := by
  simp [holeBytes, ByteArray.size]

theorem patchAt_front (z u : ByteArray) (hu : u.size = 4) : patchAt (holeBytes 4 ++ z) 0 u = u ++ z := by
  rcases z with ⟨⟨zl⟩⟩; rcases u with ⟨⟨ul⟩⟩
  rw [mk_size] at hu
  apply ba_eq
  simp [patchAt, ByteArray.data_append, ByteArray.data_extract, Array.toList_extract, holeBytes,
    List.extract, ByteArray.size_append, ByteArray.size]

theorem holeBytes_add (a b : Nat) : holeBytes (a + b) = holeBytes a ++ holeBytes b := by
  apply ba_eq
  simp [holeBytes, ByteArray.data_append, ← List.replicate_append_replicate]

theorem uintBytes_size (w v : Nat) : (uintBytes w v).size = w := by
  simp [uintBytes, ByteArray.size]

theorem u32Bytes_eq (v : Nat) : u32Bytes v = uintBytes 4 v := by
  apply ba_eq
  simp [u32Bytes, uintBytes, EthLib.Base.ByteOrder.toLE, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem patchOffset_eq (o : ByteArray) (at_ v : Nat) :
    patchOffset o at_ v = patchAt o at_ (uintBytes 4 v) := by
  rw [← u32Bytes_eq]; rfl

/-! ## Widths -/

abbrev Slots := List (Bool × ByteArray)

theorem hwf_add (l : Slots) : ∀ w, headWidthFrom l w = w + headWidthFrom l 0 := by
  induction l with
  | nil => intro w; rfl
  | cons x rest ih =>
    intro w; obtain ⟨b, p⟩ := x
    simp only [headWidthFrom]
    rw [ih, ih (0 + _)]; omega

theorem hw_nil : headWidth ([] : Slots) = 0 := rfl

theorem hw_cons (b : Bool) (p : ByteArray) (rest : Slots) :
    headWidth ((b, p) :: rest) = (if b then p.size else 4) + headWidth rest := by
  unfold headWidth
  simp only [headWidthFrom]
  rw [hwf_add rest]; simp

theorem hw_append (l1 l2 : Slots) : headWidth (l1 ++ l2) = headWidth l1 + headWidth l2 := by
  induction l1 with
  | nil => simp [hw_nil]
  | cons x rest ih => obtain ⟨b, p⟩ := x; simp only [List.cons_append, hw_cons, ih]; omega

theorem bwf_add (l : Slots) : ∀ w, bodyWidthFrom l w = w + bodyWidthFrom l 0 := by
  induction l with
  | nil => intro w; rfl
  | cons x rest ih =>
    intro w; obtain ⟨b, p⟩ := x
    cases b
    · simp only [bodyWidthFrom]; rw [ih, ih (0 + _)]; omega
    · simp only [bodyWidthFrom]; rw [ih]

theorem bw_cons (b : Bool) (p : ByteArray) (rest : Slots) :
    bodyWidth ((b, p) :: rest) = (if b then 0 else p.size) + bodyWidth rest := by
  unfold bodyWidth
  cases b
  · simp only [bodyWidthFrom]; rw [bwf_add rest]; simp
  · simp [bodyWidthFrom]

theorem bodies_out (l : Slots) : ∀ out, bodiesOfFrom l out = out ++ bodiesOfFrom l .empty := by
  induction l with
  | nil => intro out; simp [bodiesOfFrom, append_empty]
  | cons x rest ih =>
    intro out; obtain ⟨b, p⟩ := x
    cases b
    · simp only [bodiesOfFrom]; rw [ih, ih (ByteArray.empty ++ p), empty_append, ByteArray.append_assoc]
    · simp only [bodiesOfFrom]; rw [ih]

theorem bodies_append (l1 l2 : Slots) (out : ByteArray) :
    bodiesOfFrom (l1 ++ l2) out = bodiesOfFrom l2 (bodiesOfFrom l1 out) := by
  induction l1 generalizing out with
  | nil => rfl
  | cons x rest ih => obtain ⟨b, p⟩ := x; cases b <;> simp only [List.cons_append, bodiesOfFrom, ih]

theorem bodies_size (l : Slots) : (bodiesOfFrom l .empty).size = bodyWidth l := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨b, p⟩ := x
    cases b
    · simp only [bodiesOfFrom]; rw [bodies_out, ByteArray.size_append, ih, empty_append, bw_cons]; simp
    · simp only [bodiesOfFrom]; rw [ih, bw_cons]; simp

/-! ## The fixed part with holes -/

def headZ : Nat → Nat → Slots → ByteArray
  | _, _, [] => ByteArray.empty
  | j, s, (true, p) :: rest => p ++ headZ (j - 1) s rest
  | 0, s, (false, p) :: rest => holeBytes 4 ++ headZ 0 (s + p.size) rest
  | j + 1, s, (false, p) :: rest => uintBytes 4 s ++ headZ j (s + p.size) rest

theorem headZ_size (l : Slots) : ∀ j s, (headZ j s l).size = headWidth l := by
  induction l with
  | nil => intro j s; rfl
  | cons x rest ih =>
    intro j s; obtain ⟨b, p⟩ := x
    cases b
    · cases j
      · simp only [headZ, ByteArray.size_append, ih, holeBytes_size, hw_cons]; simp
      · simp only [headZ, ByteArray.size_append, ih, uintBytes_size, hw_cons]; simp
    · simp only [headZ, ByteArray.size_append, ih, hw_cons]; simp

theorem headZ_zero (l : Slots) : ∀ s s', headZ 0 s l = headZ 0 s' l := by
  induction l with
  | nil => intro s s'; rfl
  | cons x rest ih =>
    intro s s'; obtain ⟨b, p⟩ := x
    cases b
    · simp only [headZ]; rw [ih]
    · simp only [headZ]; rw [ih]

theorem headOfFrom_eq (l : Slots) : ∀ s out, headOfFrom s l out = out ++ headZ l.length s l := by
  induction l with
  | nil => intro s out; simp [headOfFrom, headZ, append_empty]
  | cons x rest ih =>
    intro s out; obtain ⟨b, p⟩ := x
    cases b
    · simp only [headOfFrom, headZ, List.length_cons]; rw [ih, ByteArray.append_assoc]
    · simp only [headOfFrom, headZ, List.length_cons, Nat.add_sub_cancel]; rw [ih, ByteArray.append_assoc]

theorem headZ_fixed (pre : Slots) : ∀ s p rest,
    headZ pre.length s (pre ++ (true, p) :: rest) = headZ (pre.length + 1) s (pre ++ (true, p) :: rest) := by
  induction pre with
  | nil => intro s p rest; simp [headZ]
  | cons x pre ih =>
    intro s p rest; obtain ⟨b, q⟩ := x
    cases b
    · simp only [List.cons_append, List.length_cons, headZ]; rw [ih]
    · simp only [List.cons_append, List.length_cons, headZ, Nat.add_sub_cancel]; rw [ih]

theorem headZ_patch (pre : Slots) : ∀ s p rest,
    patchAt (headZ pre.length s (pre ++ (false, p) :: rest)) (headWidth pre) (uintBytes 4 (s + bodyWidth pre)) =
      headZ (pre.length + 1) s (pre ++ (false, p) :: rest) := by
  induction pre with
  | nil =>
    intro s p rest
    simp only [List.nil_append, List.length_nil, headZ, hw_nil]
    rw [patchAt_front _ _ (uintBytes_size 4 _)]
    rfl
  | cons x pre ih =>
    intro s p rest; obtain ⟨b, q⟩ := x
    cases b
    · simp only [List.cons_append, List.length_cons, headZ, hw_cons, bw_cons]
      simp only [Bool.false_eq_true, if_false]
      rw [show 4 + headWidth pre = (uintBytes 4 s).size + headWidth pre by rw [uintBytes_size],
        patchAt_left, show s + (q.size + bodyWidth pre) = (s + q.size) + bodyWidth pre by omega, ih]
    · simp only [List.cons_append, List.length_cons, headZ, hw_cons, bw_cons, if_true, Nat.add_sub_cancel]
      rw [patchAt_left, show s + (0 + bodyWidth pre) = s + bodyWidth pre by omega, ih]

/-! ## The passes -/

/-- Pass 1: variable slots leave holes, fixed slots append their bytes. -/
theorem fixedPass {α : Type} (var : α → Bool) (g : α → ByteArray → ByteArray) :
    ∀ (xs : List α) (sl : Slots) (o : ByteArray) (s : Nat), sl.length = xs.length →
      (∀ k (h₁ : k < xs.length) (h₂ : k < sl.length), var xs[k] = !sl[k].1 ∧
        (sl[k].1 = true → ∀ o', g xs[k] o' = o' ++ sl[k].2)) →
      xs.foldl (fun o x => if var x then o ++ holeBytes 4 else g x o) o = o ++ headZ 0 s sl
  | [], [], o, s, _, _ => by simp [headZ, append_empty]
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | x :: xs, (b, p) :: sl, o, s, hl, hk => by
    obtain ⟨hv, hg⟩ := hk 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at hv hg
    have hk' : ∀ k (h₁ : k < xs.length) (h₂ : k < sl.length), var xs[k] = !sl[k].1 ∧
        (sl[k].1 = true → ∀ o', g xs[k] o' = o' ++ sl[k].2) := fun k h₁ h₂ => by
      exact hk (k + 1) (by simp; omega) (by simp; omega)
    have hl' : sl.length = xs.length := by simpa using hl
    rw [List.foldl_cons]
    cases b
    · simp only [hv, Bool.not_false, if_true, headZ]
      rw [fixedPass var g xs sl _ (s + p.size) hl' hk', ByteArray.append_assoc]
    · simp only [hv, Bool.not_true, Bool.false_eq_true, if_false, headZ, Nat.zero_sub]
      rw [hg rfl, fixedPass var g xs sl _ s hl' hk', ByteArray.append_assoc]

/-- Pass 2: each variable slot writes its offset into its hole, then appends its body. -/
theorem varPass {α : Type} (var : α → Bool) (pos : α → Nat) (g : α → ByteArray → ByteArray)
    (A : ByteArray) (all : Slots) :
    ∀ (xs : List α) (pre sl : Slots) (o : ByteArray), all = pre ++ sl → sl.length = xs.length →
      (∀ k (h₁ : k < xs.length) (h₂ : k < sl.length), var xs[k] = !sl[k].1 ∧
        (sl[k].1 = false → ∀ o', g xs[k] o' = o' ++ sl[k].2) ∧ pos xs[k] = headWidth (pre ++ sl.take k)) →
      o = A ++ headZ pre.length (headWidth all) all ++ bodiesOfFrom pre .empty →
      xs.foldl (fun o x => if var x then g x (patchOffset o (A.size + pos x) (o.size - A.size)) else o) o =
        A ++ headZ all.length (headWidth all) all ++ bodiesOfFrom all .empty
  | [], pre, [], o, ha, _, _, ho => by subst ha; simpa using ho
  | [], _, _ :: _, _, _, h, _, _ => by simp at h
  | _ :: _, _, [], _, _, h, _, _ => by simp at h
  | x :: xs, pre, (b, p) :: sl, o, ha, hl, hk, ho => by
    obtain ⟨hv, hg, hp⟩ := hk 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.append_nil] at hv hg hp
    have hl' : sl.length = xs.length := by simpa using hl
    have ha' : all = (pre ++ [(b, p)]) ++ sl := by simp [ha]
    have hk' : ∀ k (h₁ : k < xs.length) (h₂ : k < sl.length), var xs[k] = !sl[k].1 ∧
        (sl[k].1 = false → ∀ o', g xs[k] o' = o' ++ sl[k].2) ∧
          pos xs[k] = headWidth ((pre ++ [(b, p)]) ++ sl.take k) := fun k h₁ h₂ => by
      have := hk (k + 1) (by simp; omega) (by simp; omega)
      simpa using this
    rw [List.foldl_cons]
    cases b
    · simp only [hv, Bool.not_false, if_true]
      have hsize : o.size - A.size = headWidth all + bodyWidth pre := by
        rw [ho, ByteArray.size_append, ByteArray.size_append, headZ_size, bodies_size]; omega
      have hroom : headWidth pre + 4 ≤ (headZ pre.length (headWidth all) all).size := by
        rw [headZ_size, ha, hw_append, hw_cons]; simp
      have hstep : g x (patchOffset o (A.size + pos x) (o.size - A.size)) =
          A ++ headZ (pre ++ [(false, p)]).length (headWidth all) all ++
            bodiesOfFrom (pre ++ [(false, p)]) .empty := by
        rw [hg rfl, patchOffset_eq, hsize, hp, ho, ByteArray.append_assoc, patchAt_left,
          patchAt_right _ _ _ _ hroom]
        conv => lhs; rw [ha]
        rw [headZ_patch, ← ha, bodies_append]
        simp only [bodiesOfFrom, List.length_append, List.length_cons, List.length_nil]
        simp only [Nat.zero_add, ByteArray.append_assoc]
      rw [hstep]
      exact varPass var pos g A all xs _ sl _ ha' hl' hk' rfl
    · simp only [hv, Bool.not_true, Bool.false_eq_true, if_false]
      apply varPass var pos g A all xs _ sl _ ha' hl' hk'
      rw [ho, bodies_append]
      simp only [bodiesOfFrom, List.length_append, List.length_cons, List.length_nil]
      congr 2
      rw [ha]; exact headZ_fixed pre _ p sl

/-! ## The offset checks -/

/-- The verdict of a call: its bytes, or `RANGE`. -/
def verdict (ok : Bool) (b : ByteArray) : Except Nat ByteArray := if ok then .ok b else .error Status.RANGE

theorem verdict_true (b : ByteArray) : verdict true b = .ok b := rfl

theorem verdict_false (b : ByteArray) : verdict false b = .error Status.RANGE := rfl

/-- Every offset of the fixed part of `slots`, whose first body begins at `s`, is below 2^32. -/
def offsetsOk : Nat → Slots → Bool
  | _, [] => true
  | s, (true, _) :: rest => offsetsOk s rest
  | s, (false, p) :: rest => decide (s < 2 ^ 32) && offsetsOk (s + p.size) rest

theorem headFrom_eq (l : Slots) : ∀ s out,
    V010Encode.headFrom s l out = verdict (offsetsOk s l) (headOfFrom s l out) := by
  induction l with
  | nil => intro s out; rfl
  | cons x rest ih =>
    intro s out; obtain ⟨b, p⟩ := x
    cases b
    · simp only [V010Encode.headFrom, offsetsOk, headOfFrom]
      by_cases h : s < 2 ^ 32
      · have h' : s < 4294967296 := by omega
        rw [if_pos h, ih]; simp [h']
      · have h' : ¬ s < 4294967296 := by omega
        rw [if_neg h]; simp [h', verdict]
    · simp only [V010Encode.headFrom, offsetsOk, headOfFrom]; exact ih _ _

/-- The v0.1.0 layout: the bytes of EthLib's layout, or `RANGE`. -/
theorem layout_eq (inline : List Bool) (parts : List ByteArray) :
    V010Encode.layout inline parts =
      verdict (offsetsOk (headWidth (List.zipWith Prod.mk inline parts)) (List.zipWith Prod.mk inline parts))
        (headZ (List.zipWith Prod.mk inline parts).length (headWidth (List.zipWith Prod.mk inline parts))
          (List.zipWith Prod.mk inline parts) ++ bodiesOfFrom (List.zipWith Prod.mk inline parts) .empty) := by
  unfold V010Encode.layout
  dsimp only
  rw [headFrom_eq]
  cases offsetsOk (headWidth (List.zipWith Prod.mk inline parts)) (List.zipWith Prod.mk inline parts)
  · rfl
  · simp only [verdict, if_true]
    rw [bodies_out, headOfFrom_eq, empty_append]

theorem offsetsOk_inline : ∀ (l : Slots) (s : Nat), (∀ x ∈ l, x.1 = true) → offsetsOk s l = true
  | [], _, _ => rfl
  | (b, p) :: l, s, h => by
    have hb : b = true := h (b, p) (by simp)
    subst hb
    simp only [offsetsOk]
    exact offsetsOk_inline l s (fun x hx => h x (by simp [hx]))

/-! ## The passes with refusals -/

theorem foldlM_ok {α β : Type} (f : β → α → β) (fC : β → α → Except Nat β) :
    ∀ (xs : List α) (o : β), (∀ x ∈ xs, ∀ o', fC o' x = .ok (f o' x)) → xs.foldlM fC o = .ok (xs.foldl f o)
  | [], _, _ => rfl
  | x :: xs, o, h => by
    rw [List.foldlM_cons, h x (by simp)]
    exact foldlM_ok f fC xs _ (fun y hy => h y (by simp [hy]))

/-- Pass 1 with refusals: no fixed slot refuses. -/
theorem fixedPassC {α : Type} (var : α → Bool) (g : α → ByteArray → ByteArray)
    (gC : α → ByteArray → Except Nat ByteArray) (xs : List α) (o : ByteArray)
    (h : ∀ x ∈ xs, var x = false → ∀ o', gC x o' = .ok (g x o')) :
    xs.foldlM (fun o x => if var x then .ok (o ++ holeBytes 4) else gC x o) o =
      .ok (xs.foldl (fun o x => if var x then o ++ holeBytes 4 else g x o) o) := by
  apply foldlM_ok
  intro x hx o'
  by_cases hv : var x = true
  · simp [hv]
  · have hv' : var x = false := by simpa using hv
    simp only [hv', Bool.false_eq_true, if_false]
    exact h x hx hv' o'

/-- Pass 2 with refusals: each variable slot checks its offset, writes it into its hole,
then its child appends its body or refuses. -/
theorem varPassC {α : Type} (var : α → Bool) (pos : α → Nat) (gC : α → ByteArray → Except Nat ByteArray)
    (A : ByteArray) (all : Slots) :
    ∀ (xs : List α) (oks : List Bool) (pre sl : Slots) (o : ByteArray), all = pre ++ sl →
      sl.length = xs.length → oks.length = xs.length →
      (∀ k (h₁ : k < xs.length) (h₂ : k < sl.length) (h₃ : k < oks.length), var xs[k] = !sl[k].1 ∧
        (sl[k].1 = false → ∀ o', gC xs[k] o' = verdict oks[k] (o' ++ sl[k].2)) ∧
        (sl[k].1 = true → oks[k] = true) ∧ pos xs[k] = headWidth (pre ++ sl.take k)) →
      o = A ++ headZ pre.length (headWidth all) all ++ bodiesOfFrom pre .empty →
      xs.foldlM (fun o x =>
          if var x then
            if o.size - A.size < 2 ^ 32 then gC x (patchOffset o (A.size + pos x) (o.size - A.size))
            else .error Status.RANGE
          else .ok o) o =
        verdict (offsetsOk (headWidth all + bodyWidth pre) sl && oks.all id)
          (A ++ headZ all.length (headWidth all) all ++ bodiesOfFrom all .empty)
  | [], [], pre, [], o, ha, _, _, _, ho => by
    subst ha
    rw [List.foldlM_nil]
    simp only [offsetsOk, List.all_nil, Bool.and_self, verdict, if_true, List.append_nil] at ho ⊢
    rw [ho]; rfl
  | [], _ :: _, _, _, _, _, _, h, _, _ => by simp at h
  | [], [], _, _ :: _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, _, [], _, _, h, _, _, _ => by simp at h
  | x :: xs, ok :: oks, pre, (b, p) :: sl, o, ha, hl, hol, hk, ho => by
    obtain ⟨hv, hg, hfix, hp⟩ := hk 0 (by simp) (by simp) (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.append_nil] at hv hg hfix hp
    have hl' : sl.length = xs.length := by simpa using hl
    have hol' : oks.length = xs.length := by simpa using hol
    have ha' : all = (pre ++ [(b, p)]) ++ sl := by simp [ha]
    have hk' : ∀ k (h₁ : k < xs.length) (h₂ : k < sl.length) (h₃ : k < oks.length), var xs[k] = !sl[k].1 ∧
        (sl[k].1 = false → ∀ o', gC xs[k] o' = verdict oks[k] (o' ++ sl[k].2)) ∧
        (sl[k].1 = true → oks[k] = true) ∧
          pos xs[k] = headWidth ((pre ++ [(b, p)]) ++ sl.take k) := fun k h₁ h₂ h₃ => by
      have := hk (k + 1) (by simp; omega) (by simp; omega) (by simp; omega)
      simpa using this
    rw [List.foldlM_cons]
    cases b
    · simp only [hv, Bool.not_false, if_true]
      have hsize : o.size - A.size = headWidth all + bodyWidth pre := by
        rw [ho, ByteArray.size_append, ByteArray.size_append, headZ_size, bodies_size]; omega
      have hroom : headWidth pre + 4 ≤ (headZ pre.length (headWidth all) all).size := by
        rw [headZ_size, ha, hw_append, hw_cons]; simp
      rw [hsize]
      by_cases hfit : headWidth all + bodyWidth pre < 2 ^ 32
      · rw [if_pos hfit, hg rfl]
        cases ok
        · simp [verdict, offsetsOk, bind, Except.bind]
        · have hstep : patchOffset o (A.size + pos x) (headWidth all + bodyWidth pre) ++ p =
              A ++ headZ (pre ++ [(false, p)]).length (headWidth all) all ++
                bodiesOfFrom (pre ++ [(false, p)]) .empty := by
            rw [patchOffset_eq, hp, ho, ByteArray.append_assoc, patchAt_left,
              patchAt_right _ _ _ _ hroom]
            conv => lhs; rw [ha]
            rw [headZ_patch, ← ha, bodies_append]
            simp only [bodiesOfFrom, List.length_append, List.length_cons, List.length_nil]
            simp only [Nat.zero_add, ByteArray.append_assoc]
          rw [verdict_true, hstep]
          have hrec := varPassC var pos gC A all xs oks _ sl _ ha' hl' hol' hk' rfl
          simp only [bind, Except.bind]
          rw [hrec]
          have hbw : bodyWidth (pre ++ [(false, p)]) = bodyWidth pre + p.size := by
            unfold bodyWidth
            have : ∀ (l : Slots) w, bodyWidthFrom (l ++ [(false, p)]) w = bodyWidthFrom l w + p.size := by
              intro l
              induction l with
              | nil => intro w; rfl
              | cons y l ih => intro w; obtain ⟨c, q⟩ := y; cases c <;> simp only [List.cons_append, bodyWidthFrom] <;> exact ih _
            exact this pre 0
          simp only [offsetsOk, hfit, decide_true, Bool.true_and, List.all_cons, id]
          rw [hbw, Nat.add_assoc]
      · have hfit' : ¬ headWidth all + bodyWidth pre < 4294967296 := by omega
        rw [if_neg hfit]
        simp [verdict, offsetsOk, hfit', bind, Except.bind]
    · simp only [hv, Bool.not_true, Bool.false_eq_true, if_false]
      have hok : ok = true := hfix rfl
      subst hok
      have hrec := varPassC var pos gC A all xs oks (pre ++ [(true, p)]) sl o ha' hl' hol' hk' (by
        rw [ho, bodies_append]
        simp only [bodiesOfFrom, List.length_append, List.length_cons, List.length_nil]
        congr 2
        rw [ha]; exact headZ_fixed pre _ p sl)
      simp only [bind, Except.bind]
      rw [hrec]
      have hbw : bodyWidth (pre ++ [(true, p)]) = bodyWidth pre := by
        unfold bodyWidth
        have : ∀ (l : Slots) w, bodyWidthFrom (l ++ [(true, p)]) w = bodyWidthFrom l w := by
          intro l
          induction l with
          | nil => intro w; rfl
          | cons y l ih => intro w; obtain ⟨c, q⟩ := y; cases c <;> simp only [List.cons_append, bodyWidthFrom] <;> exact ih _
        exact this pre 0
      simp only [offsetsOk, List.all_cons, id, Bool.true_and]
      rw [hbw]

/-! ## EthLib's layout -/

theorem assemble_eq (inline : List Bool) (parts : List ByteArray) (bytes : ByteArray)
    (h : assemble inline parts = .ok bytes) :
    bytes = headZ (List.zipWith Prod.mk inline parts).length (headWidth (List.zipWith Prod.mk inline parts))
        (List.zipWith Prod.mk inline parts) ++ bodiesOfFrom (List.zipWith Prod.mk inline parts) .empty := by
  unfold assemble at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    rw [← h, bodies_out, headOfFrom_eq]
    congr 1

end Ssz.Proofs.Reference.EncodeComposes
