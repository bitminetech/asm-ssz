import SszProofs.Reference.DecodeEntry3

/-!
Call-site lemmas, decode part 1: the child calls of one step of the decode walk.

`DecCall D m e F i s scope st j t sc st'` says: the step of the walk for node `i`, slot `s`,
scope `scope` from state `st` (`decStep D m (decWalk D m e F) e i s scope st`, the walk at
fuel `F + 1`) calls the child `(j, t, sc)` from state `st'`. One constructor for each
`DE_CHILD` of `ssz_decode_value` (asm/core/arm64/ssz.s):

| constructor | label | child |
|---|---|---|
| `vec` | 20 | entry `k` of a fixed-size vector in place |
| `contPart` | 30 | a variable-size container in place, again as a nested value |
| `fixedField` | 41 | fixed field `k` of a container, in place |
| `varField` | 49 | the body of variable field `k` |
| `elemFixed` | 52 | fixed-size entry `k` of a vector or list part |
| `elemNested` | 67 | variable-size entry `k` of a vector or list part |

Each constructor names the loop index `k` and the state `st'` the earlier calls of the loop
leave (`hpre`, the loop over the first `k` items accepted), so an ISA loop invariant at
iteration `k` names the call.

`extract`: a property `P` of calls such that the step depends only on the child function's
answers to the calls meeting `P` (a congruence: `step_congr`, `mstep`, `acc_step`) holds of
every `DecCall` child. Proof: an oracle `hit` answers the one call with `.error x` and every
other call as the walk; the step then refuses with `x` (`step_hit`), for every `x`, so the
call is not outside `P`. `call_ok`, `call_mok`, `call_acc` apply it to `CallOk`, `MOk` and
`AccOk`.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.DecodeRel

open Crypto.Baseline Ssz.Layout Ssz.Reference
  Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes Ssz.Proofs.Reference.DecodeEntry
  Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.DecodeBounds2

variable {D : Descriptor} {m : Memory} {e F i : Nat} {s : SlotRef} {scope : Nat} {st : DState}

/-! ## Where the step goes -/

/-- Label 40 is reached with the container at `v` and state `st0`. -/
def FieldsAt (D : Descriptor) (i : Nat) (s : SlotRef) (st : DState) (v : Nat) (st0 : DState) : Prop :=
  (nodeRec D i).kind = kindContainer ∧ v = s.p ∧
    ((s.form ≠ formPlace ∧ st0 = { st with next := s.p + (nodeRec D i).valueFixed }) ∨
      (s.form = formPlace ∧ (nodeRec D i).sszSize ≠ 0 ∧ st0 = st))

/-- Label 30 is reached with the `PartRef` at `r`, offsets from `b`, and state `st0`. -/
def PartAt (D : Descriptor) (i : Nat) (s : SlotRef) (st : DState) (r b : Nat) (st0 : DState) : Prop :=
  (s.form ≠ formPlace ∧ (nodeRec D i).kind ≠ kindContainer ∧ r = s.p + 8 ∧ b = s.p ∧
      st0 = { st with next := s.p + (nodeRec D i).valueFixed }) ∨
    (s.form = formPlace ∧ (nodeRec D i).sszSize = 0 ∧ r = s.p ∧ b = s.b ∧ st0 = st)

/-- Labels 60 to 64: the entry count of a variable-size vector or list part. -/
def varTable (m : Memory) (n : TypeNode) (scope e t : Nat) : Except Nat Nat :=
  if n.kind = kindVector then
    if scope < 4 * n.length then .error Status.SCOPE_TOO_SMALL
    else if e < t + 4 * n.length then .error Status.TRUNCATED
    else if u32At m t ≠ 4 * n.length then .error Status.FIRST_OFFSET
    else .ok n.length
  else if scope < 4 then .error Status.SCOPE_TOO_SMALL
  else if e < t + 4 then .error Status.TRUNCATED
  else
    let o := u32At m t
    if o < 4 then .error Status.OFFSET_BELOW_TABLE
    else if o % 4 ≠ 0 then .error Status.OFFSET_UNALIGNED
    else if scope < o then .error Status.OFFSET_PAST_SCOPE
    else if n.length < o / 4 then .error Status.LIMIT
    else if e < t + o then .error Status.TRUNCATED
    else .ok (o / 4)

/-- Label 67: where entry `k` of `count` ends (the next offset, or the scope). -/
def nestedStop (m : Memory) (t scope count k : Nat) : Nat :=
  if k + 1 < count then u32At m (t + 4 * (k + 1)) else scope

/-- Label 67: the loop body. -/
def nestedStep (m : Memory) (c : DecChild) (en t scope count : Nat) (st : DState) (k : Nat) : Except Nat DState :=
  c en ⟨st.next, st.next, formNested⟩ (nestedStop m t scope count k - u32At m (t + 4 * k)) st

/-- Label 50: the state before the first fixed-size entry of a part (`PartRef` stored,
`cursor.next` past the entries). -/
def elemStart (D : Descriptor) (i r b scope : Nat) (st0 : DState) : DState :=
  { st0.store (partRefWrite r st0.next b (scope / (nodeRec D (nodeRec D i).element).sszSize)) with
    next := st0.next + roundUp8 ((nodeRec D (nodeRec D i).element).memSize *
      (scope / (nodeRec D (nodeRec D i).element).sszSize)) }

/-- Label 65: the state before the first nested entry (`cursor.pos` past the table, the
`PartRef` stored). -/
def nestedStart (r b : Nat) (st0 : DState) (count : Nat) : DState :=
  { st0 with pos := st0.pos + 4 * count }.store (partRefWrite r st0.next b count)

/-- The child calls of one step: see the table in the module docs. -/
inductive DecCall (D : Descriptor) (m : Memory) (e F i : Nat) (s : SlotRef) (scope : Nat) (st : DState) :
    Nat → SlotRef → Nat → DState → Prop
  | vec (hpl : s.form = formPlace) (hs : (nodeRec D i).sszSize ≠ 0) (hk : (nodeRec D i).kind ≠ kindContainer)
      (hv : (nodeRec D i).kind = kindVector) (hsc : scope = (nodeRec D i).sszSize) (k : Nat)
      (hkl : k < (nodeRec D i).length) (st' : DState)
      (hpre : decFixedEntries (decWalk D m e F) (nodeRec D i).element k s.p
        (nodeRec D (nodeRec D i).element).memSize s.b (nodeRec D (nodeRec D i).element).sszSize st = .ok st') :
      DecCall D m e F i s scope st (nodeRec D i).element
        ⟨s.p + k * (nodeRec D (nodeRec D i).element).memSize, s.b, formPlace⟩
        (nodeRec D (nodeRec D i).element).sszSize st'
  | contPart (hpl : s.form = formPlace) (hs : (nodeRec D i).sszSize = 0) (hk : (nodeRec D i).kind = kindContainer) :
      DecCall D m e F i s scope st i ⟨st.next, st.next, formNested⟩ scope st
  | fixedField (v : Nat) (st0 : DState) (hF : FieldsAt D i s st v st0) (k : Nat)
      (hkl : k < (fieldRecs D (nodeRec D i)).length) (hfv : fieldVariable (fieldRecs D (nodeRec D i))[k] = false)
      (st' : DState)
      (hpre : decFixedPass D (decWalk D m e F) v e ((fieldRecs D (nodeRec D i)).take k) st0 = .ok st') :
      DecCall D m e F i s scope st (fieldRecs D (nodeRec D i))[k].node
        ⟨v + (fieldRecs D (nodeRec D i))[k].memOffset, v, formPlace⟩
        (nodeRec D (fieldRecs D (nodeRec D i))[k].node).sszSize st'
  | varField (v : Nat) (st0 st1 : DState) (hF : FieldsAt D i s st v st0)
      (hpass : decFixedPass D (decWalk D m e F) v e (fieldRecs D (nodeRec D i)) st0 = .ok st1)
      (f0 : TypeField) (rest : List TypeField) (hfl : (fieldRecs D (nodeRec D i)).filter fieldVariable = f0 :: rest)
      (hfirst : u32At m (st0.pos + f0.sszOffset) = st1.pos - st0.pos)
      (hchk : checkSpans (varSpans m st0.pos scope (f0 :: rest)) = .ok ())
      (k : Nat) (hkl : k < (varSpans m st0.pos scope (f0 :: rest)).length) (st' : DState)
      (hpre : decBodies (decWalk D m e F) v ((varSpans m st0.pos scope (f0 :: rest)).take k) st1 = .ok st') :
      DecCall D m e F i s scope st (varSpans m st0.pos scope (f0 :: rest))[k].1.node
        ⟨v + (varSpans m st0.pos scope (f0 :: rest))[k].1.memOffset, v, formPlace⟩
        ((varSpans m st0.pos scope (f0 :: rest))[k].2.2 - (varSpans m st0.pos scope (f0 :: rest))[k].2.1) st'
  | elemFixed (r b : Nat) (st0 : DState) (hP : PartAt D i s st r b st0) (hk1 : (nodeRec D i).kind ≠ kindContainer)
      (hk2 : (nodeRec D i).kind ≠ kindByteList) (hk3 : (nodeRec D i).kind ≠ kindBitList)
      (hes : (nodeRec D (nodeRec D i).element).sszSize ≠ 0) (hsc0 : scope ≠ 0)
      (hdiv : scope % (nodeRec D (nodeRec D i).element).sszSize = 0)
      (hlen : scope / (nodeRec D (nodeRec D i).element).sszSize ≤ (nodeRec D i).length)
      (k : Nat) (hkl : k < scope / (nodeRec D (nodeRec D i).element).sszSize) (st' : DState)
      (hpre : decFixedEntries (decWalk D m e F) (nodeRec D i).element k st0.next
        (nodeRec D (nodeRec D i).element).memSize b (nodeRec D (nodeRec D i).element).sszSize
        (elemStart D i r b scope st0) = .ok st') :
      DecCall D m e F i s scope st (nodeRec D i).element
        ⟨st0.next + k * (nodeRec D (nodeRec D i).element).memSize, b, formPlace⟩
        (nodeRec D (nodeRec D i).element).sszSize st'
  | elemNested (r b : Nat) (st0 : DState) (hP : PartAt D i s st r b st0) (hk1 : (nodeRec D i).kind ≠ kindContainer)
      (hk2 : (nodeRec D i).kind ≠ kindByteList) (hk3 : (nodeRec D i).kind ≠ kindBitList)
      (hes : (nodeRec D (nodeRec D i).element).sszSize = 0) (hne : ¬((nodeRec D i).kind ≠ kindVector ∧ scope = 0))
      (count : Nat) (htab : varTable m (nodeRec D i) scope e st0.pos = .ok count)
      (hchk : checkOffsets m st0.pos scope count = .ok ()) (k : Nat) (hkl : k < count) (st' : DState)
      (hpre : (List.range k).foldlM (nestedStep m (decWalk D m e F) (nodeRec D i).element st0.pos scope count)
        (nestedStart r b st0 count) = .ok st') :
      DecCall D m e F i s scope st (nodeRec D i).element ⟨st'.next, st'.next, formNested⟩
        (nestedStop m st0.pos scope count k - u32At m (st0.pos + 4 * k)) st'

/-! ## Unfolding the step -/

theorem step_fields {v : Nat} {st0 : DState} (h : FieldsAt D i s st v st0) (c : DecChild) :
    decStep D m c e i s scope st = decFinish s (decFields D m c (nodeRec D i) v scope e st0) := by
  obtain ⟨hk, rfl, h⟩ := h
  unfold decStep; dsimp only
  rcases h with ⟨hpl, rfl⟩ | ⟨hpl, hs, rfl⟩
  · rw [if_pos hpl, if_pos hk]
  · rw [if_neg (fun h => h hpl), if_neg hs, if_pos hk]

theorem step_part {r b : Nat} {st0 : DState} (h : PartAt D i s st r b st0) (c : DecChild) :
    decStep D m c e i s scope st = decFinish s (decPart D m c i (nodeRec D i) r b scope e st0) := by
  unfold decStep; dsimp only
  rcases h with ⟨hpl, hk, rfl, rfl, rfl⟩ | ⟨hpl, hs, rfl, rfl, rfl⟩
  · rw [if_pos hpl, if_neg hk]
  · rw [if_neg (fun h => h hpl), if_pos hs]

theorem part_elems {n : TypeNode} {r b : Nat} {st0 : DState} (c : DecChild) (hk1 : n.kind ≠ kindContainer)
    (hk2 : n.kind ≠ kindByteList) (hk3 : n.kind ≠ kindBitList) :
    decPart D m c i n r b scope e st0 = decElems D m c n r b scope e st0 := by
  unfold decPart; rw [if_neg hk1, if_neg hk2, if_neg hk3]

theorem varEntries_eq (c : DecChild) (n : TypeNode) (r b : Nat) (st0 : DState) :
    decVarEntries m c n r b scope e st0 =
      match varTable m n scope e st0.pos with
      | .error c => .error c
      | .ok count =>
        match checkOffsets m st0.pos scope count with
        | .error c => .error c
        | .ok () => (List.range count).foldlM (nestedStep m c n.element st0.pos scope count)
            (nestedStart r b st0 count) := rfl

/-! ## The oracle that refuses one call -/

/-- The walk at fuel `F`, except that the call `(j, t, sc, st')` refuses with `x`. -/
noncomputable def hit (D : Descriptor) (m : Memory) (e F j : Nat) (t : SlotRef) (sc : Nat) (st' : DState)
    (x : Nat) : DecChild :=
  open Classical in
  fun j' t' sc' st'' => if (j', t', sc', st'') = (j, t, sc, st') then .error x else decWalk D m e F j' t' sc' st''

theorem hit_self {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (x : Nat) :
    hit D m e F j t sc st' x j t sc st' = .error x := by
  unfold hit; rw [if_pos rfl]

theorem hit_or {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (x j' : Nat) (t' : SlotRef) (sc' : Nat)
    (st'' : DState) :
    hit D m e F j t sc st' x j' t' sc' st'' = decWalk D m e F j' t' sc' st'' ∨
      hit D m e F j t sc st' x j' t' sc' st'' = .error x := by
  unfold hit
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem fold_or {α : Type} (f g : DState → α → Except Nat DState) (x : Nat)
    (hfg : ∀ s a, f s a = g s a ∨ f s a = .error x) :
    ∀ (l : List α) (st st' : DState), l.foldlM g st = .ok st' →
      l.foldlM f st = .ok st' ∨ l.foldlM f st = .error x
  | [], st, st', h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h ⊢; exact Or.inl h
  | a :: l, st, st', h => by
    simp only [List.foldlM_cons] at h ⊢
    cases hg : g st a with
    | error c => rw [hg] at h; cases h
    | ok s1 =>
      rw [hg] at h
      rcases hfg st a with hf | hf
      · rw [hf, hg]; exact fold_or f g x hfg l s1 st' h
      · rw [hf]; exact Or.inr rfl

theorem fold_hit {α : Type} (f g : DState → α → Except Nat DState) (x : Nat)
    (hfg : ∀ s a, f s a = g s a ∨ f s a = .error x) (l : List α) (st st' : DState)
    (hpre : l.foldlM g st = .ok st') (a : α) (ha : f st' a = .error x) (rest : List α) :
    (l ++ a :: rest).foldlM f st = .error x := by
  rw [List.foldlM_append]
  rcases fold_or f g x hfg l st st' hpre with h | h
  · rw [h]; simp only [bind, Except.bind, List.foldlM_cons, ha]
  · rw [h]; rfl

theorem range_split (k n : Nat) (h : k < n) : ∃ rest, List.range n = List.range k ++ k :: rest := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - k - 1, by omega⟩
  induction d with
  | zero => exact ⟨[], by rw [Nat.add_zero, List.range_succ]⟩
  | succ d ih =>
    obtain ⟨rest, hr⟩ := ih (by omega)
    refine ⟨rest ++ [k + 1 + d], ?_⟩
    rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega, List.range_succ, hr]
    simp

theorem list_split {α : Type} (l : List α) (k : Nat) (h : k < l.length) : l = l.take k ++ l[k] :: l.drop (k + 1) := by
  conv => lhs; rw [← List.take_append_drop k l]
  rw [List.drop_eq_getElem_cons h]

/-! ## The step refuses with `x` -/

/-- A child function that answers each call as the walk or with `.error x`. -/
def OrWalk (D : Descriptor) (m : Memory) (e F x : Nat) (c : DecChild) : Prop :=
  ∀ j t sc st, c j t sc st = decWalk D m e F j t sc st ∨ c j t sc st = .error x

theorem hit_orWalk {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (x : Nat) :
    OrWalk D m e F x (hit D m e F j t sc st' x) := fun j' t' sc' st'' => hit_or x j' t' sc' st''

variable {c : DecChild} {x : Nat}

theorem fixedEntries_hit (hc : OrWalk D m e F x c) (en count k a stride b esz : Nat) (hk : k < count)
    (st0 st' : DState) (hpre : decFixedEntries (decWalk D m e F) en k a stride b esz st0 = .ok st')
    (hx : c en ⟨a + k * stride, b, formPlace⟩ esz st' = .error x) :
    decFixedEntries c en count a stride b esz st0 = .error x := by
  unfold decFixedEntries at hpre ⊢
  obtain ⟨rest, hr⟩ := range_split k count hk
  rw [hr]
  exact fold_hit _ _ x (fun _ _ => hc _ _ _ _) _ st0 st' hpre k hx rest

theorem pass_or (hc : OrWalk D m e F x c) (v : Nat) (fs : List TypeField) (st0 st1 : DState)
    (h : decFixedPass D (decWalk D m e F) v e fs st0 = .ok st1) :
    decFixedPass D c v e fs st0 = .ok st1 ∨ decFixedPass D c v e fs st0 = .error x := by
  unfold decFixedPass at h ⊢
  refine fold_or _ _ x (fun s f => ?_) fs st0 st1 h
  dsimp only
  split
  · exact Or.inl rfl
  · exact hc _ _ _ _

theorem pass_hit (hc : OrWalk D m e F x c) (v : Nat) (fs : List TypeField) (k : Nat) (hk : k < fs.length)
    (hfv : fieldVariable fs[k] = false) (st0 st' : DState)
    (hpre : decFixedPass D (decWalk D m e F) v e (fs.take k) st0 = .ok st')
    (hx : c fs[k].node ⟨v + fs[k].memOffset, v, formPlace⟩ (nodeRec D fs[k].node).sszSize st' = .error x) :
    decFixedPass D c v e fs st0 = .error x := by
  unfold decFixedPass at hpre ⊢
  rw [list_split fs k hk]
  refine fold_hit _ _ x (fun s f => ?_) _ st0 st' hpre _ ?_ _
  · dsimp only
    split
    · exact Or.inl rfl
    · exact hc _ _ _ _
  · dsimp only
    rw [if_neg (by rw [hfv]; decide)]
    exact hx

theorem bodies_hit (hc : OrWalk D m e F x c) (v : Nat) (sp : List (TypeField × Nat × Nat)) (k : Nat)
    (hk : k < sp.length) (st1 st' : DState) (hpre : decBodies (decWalk D m e F) v (sp.take k) st1 = .ok st')
    (hx : c sp[k].1.node ⟨v + sp[k].1.memOffset, v, formPlace⟩ (sp[k].2.2 - sp[k].2.1) st' = .error x) :
    decBodies c v sp st1 = .error x := by
  unfold decBodies at hpre ⊢
  rw [list_split sp k hk]
  refine fold_hit _ _ x (fun s q => ?_) _ st1 st' hpre _ ?_ _
  · obtain ⟨f, a, b⟩ := q
    exact hc _ _ _ _
  · revert hx
    generalize sp[k] = q
    obtain ⟨f, a, b⟩ := q
    exact id

theorem fields_eq (c : DecChild) (n : TypeNode) (v : Nat) (st0 : DState) :
    decFields D m c n v scope e st0 =
      match decFixedPass D c v e (fieldRecs D n) st0 with
      | .error c => .error c
      | .ok st1 =>
        match (fieldRecs D n).filter fieldVariable with
        | [] => if scope ≠ st1.pos - st0.pos then .error Status.SCOPE else .ok st1
        | f0 :: rest =>
          if u32At m (st0.pos + f0.sszOffset) ≠ st1.pos - st0.pos then .error Status.FIRST_OFFSET
          else
            match checkSpans (varSpans m st0.pos scope (f0 :: rest)) with
            | .error c => .error c
            | .ok () => decBodies c v (varSpans m st0.pos scope (f0 :: rest)) st1 := rfl

theorem fields_bodies (c : DecChild) (n : TypeNode) (v : Nat) (st0 st1 : DState)
    (h : decFixedPass D c v e (fieldRecs D n) st0 = .ok st1) (f0 : TypeField) (rest : List TypeField)
    (hfl : (fieldRecs D n).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (st0.pos + f0.sszOffset) = st1.pos - st0.pos)
    (hchk : checkSpans (varSpans m st0.pos scope (f0 :: rest)) = .ok ()) :
    decFields D m c n v scope e st0 = decBodies c v (varSpans m st0.pos scope (f0 :: rest)) st1 := by
  rw [fields_eq, h]
  dsimp only
  rw [hfl]
  dsimp only
  rw [if_neg (fun h => h hfirst), hchk]

theorem fields_err (c : DecChild) (n : TypeNode) (v : Nat) (st0 : DState) (y : Nat)
    (h : decFixedPass D c v e (fieldRecs D n) st0 = .error y) :
    decFields D m c n v scope e st0 = .error y := by
  rw [fields_eq, h]

theorem hit_vec {st' : DState} (hc : OrWalk D m e F x c)
    (hpl : s.form = formPlace) (hs : (nodeRec D i).sszSize ≠ 0) (hk : (nodeRec D i).kind ≠ kindContainer)
    (hv : (nodeRec D i).kind = kindVector) (hsc : scope = (nodeRec D i).sszSize) (k : Nat)
    (hkl : k < (nodeRec D i).length)
    (hpre : decFixedEntries (decWalk D m e F) (nodeRec D i).element k s.p
      (nodeRec D (nodeRec D i).element).memSize s.b (nodeRec D (nodeRec D i).element).sszSize st = .ok st')
    (hx : c (nodeRec D i).element ⟨s.p + k * (nodeRec D (nodeRec D i).element).memSize, s.b, formPlace⟩
      (nodeRec D (nodeRec D i).element).sszSize st' = .error x) :
    decStep D m c e i s scope st = .error x := by
  unfold decStep; dsimp only
  rw [if_neg (fun h => h hpl), if_neg hs, if_neg hk, if_pos hv, if_neg (fun h => h hsc),
    fixedEntries_hit hc _ _ k _ _ _ _ hkl st st' hpre hx]
  rfl

theorem hit_contPart (hpl : s.form = formPlace) (hs : (nodeRec D i).sszSize = 0)
    (hk : (nodeRec D i).kind = kindContainer) (hx : c i ⟨st.next, st.next, formNested⟩ scope st = .error x) :
    decStep D m c e i s scope st = .error x := by
  rw [step_part (Or.inr ⟨hpl, hs, rfl, rfl, rfl⟩)]
  unfold decPart; rw [if_pos hk]; dsimp only
  rw [hx]; rfl

theorem hit_fixedField (hc : OrWalk D m e F x c) (v : Nat) (st0 : DState) (hF : FieldsAt D i s st v st0) (k : Nat)
    (hkl : k < (fieldRecs D (nodeRec D i)).length) (hfv : fieldVariable (fieldRecs D (nodeRec D i))[k] = false)
    (st' : DState) (hpre : decFixedPass D (decWalk D m e F) v e ((fieldRecs D (nodeRec D i)).take k) st0 = .ok st')
    (hx : c (fieldRecs D (nodeRec D i))[k].node ⟨v + (fieldRecs D (nodeRec D i))[k].memOffset, v, formPlace⟩
      (nodeRec D (fieldRecs D (nodeRec D i))[k].node).sszSize st' = .error x) :
    decStep D m c e i s scope st = .error x := by
  rw [step_fields hF, fields_err c _ v st0 x (pass_hit hc v _ k hkl hfv st0 st' hpre hx)]
  rfl

theorem hit_varField (hc : OrWalk D m e F x c) (v : Nat) (st0 st1 : DState) (hF : FieldsAt D i s st v st0)
    (hpass : decFixedPass D (decWalk D m e F) v e (fieldRecs D (nodeRec D i)) st0 = .ok st1)
    (f0 : TypeField) (rest : List TypeField) (hfl : (fieldRecs D (nodeRec D i)).filter fieldVariable = f0 :: rest)
    (hfirst : u32At m (st0.pos + f0.sszOffset) = st1.pos - st0.pos)
    (hchk : checkSpans (varSpans m st0.pos scope (f0 :: rest)) = .ok ())
    (k : Nat) (hkl : k < (varSpans m st0.pos scope (f0 :: rest)).length) (st' : DState)
    (hpre : decBodies (decWalk D m e F) v ((varSpans m st0.pos scope (f0 :: rest)).take k) st1 = .ok st')
    (hx : c (varSpans m st0.pos scope (f0 :: rest))[k].1.node
      ⟨v + (varSpans m st0.pos scope (f0 :: rest))[k].1.memOffset, v, formPlace⟩
      ((varSpans m st0.pos scope (f0 :: rest))[k].2.2 - (varSpans m st0.pos scope (f0 :: rest))[k].2.1) st' =
      .error x) :
    decStep D m c e i s scope st = .error x := by
  rw [step_fields hF]
  rcases pass_or hc v _ st0 st1 hpass with hp | hp
  · rw [fields_bodies c _ v st0 st1 hp f0 rest hfl hfirst hchk, bodies_hit hc v _ k hkl st1 st' hpre hx]
    rfl
  · rw [fields_err c _ v st0 x hp]; rfl

theorem hit_elemFixed (hc : OrWalk D m e F x c) (r b : Nat) (st0 : DState) (hP : PartAt D i s st r b st0)
    (hk1 : (nodeRec D i).kind ≠ kindContainer)
    (hk2 : (nodeRec D i).kind ≠ kindByteList) (hk3 : (nodeRec D i).kind ≠ kindBitList)
    (hes : (nodeRec D (nodeRec D i).element).sszSize ≠ 0) (hsc0 : scope ≠ 0)
    (hdiv : scope % (nodeRec D (nodeRec D i).element).sszSize = 0)
    (hlen : scope / (nodeRec D (nodeRec D i).element).sszSize ≤ (nodeRec D i).length)
    (k : Nat) (hkl : k < scope / (nodeRec D (nodeRec D i).element).sszSize) (st' : DState)
    (hpre : decFixedEntries (decWalk D m e F) (nodeRec D i).element k st0.next
      (nodeRec D (nodeRec D i).element).memSize b (nodeRec D (nodeRec D i).element).sszSize
      (elemStart D i r b scope st0) = .ok st')
    (hx : c (nodeRec D i).element ⟨st0.next + k * (nodeRec D (nodeRec D i).element).memSize, b, formPlace⟩
      (nodeRec D (nodeRec D i).element).sszSize st' = .error x) :
    decStep D m c e i s scope st = .error x := by
  rw [step_part hP, part_elems _ hk1 hk2 hk3]
  unfold decElems; dsimp only
  rw [if_pos hes, if_neg hsc0, if_neg (fun h => h hdiv), if_neg (Nat.not_lt.mpr hlen)]
  exact congrArg (decFinish s) (fixedEntries_hit hc _ _ k _ _ _ _ hkl _ st' hpre hx)

theorem hit_elemNested (hc : OrWalk D m e F x c) (r b : Nat) (st0 : DState) (hP : PartAt D i s st r b st0)
    (hk1 : (nodeRec D i).kind ≠ kindContainer)
    (hk2 : (nodeRec D i).kind ≠ kindByteList) (hk3 : (nodeRec D i).kind ≠ kindBitList)
    (hes : (nodeRec D (nodeRec D i).element).sszSize = 0) (hne : ¬((nodeRec D i).kind ≠ kindVector ∧ scope = 0))
    (count : Nat) (htab : varTable m (nodeRec D i) scope e st0.pos = .ok count)
    (hchk : checkOffsets m st0.pos scope count = .ok ()) (k : Nat) (hkl : k < count) (st' : DState)
    (hpre : (List.range k).foldlM (nestedStep m (decWalk D m e F) (nodeRec D i).element st0.pos scope count)
      (nestedStart r b st0 count) = .ok st')
    (hx : c (nodeRec D i).element ⟨st'.next, st'.next, formNested⟩
      (nestedStop m st0.pos scope count k - u32At m (st0.pos + 4 * k)) st' = .error x) :
    decStep D m c e i s scope st = .error x := by
  rw [step_part hP, part_elems _ hk1 hk2 hk3]
  unfold decElems; dsimp only
  rw [if_neg (fun h => h hes), if_neg hne, varEntries_eq, htab]; dsimp only
  rw [hchk]; dsimp only
  obtain ⟨rest, hr⟩ := range_split k count hkl
  rw [hr, fold_hit (nestedStep m c (nodeRec D i).element st0.pos scope count)
    (nestedStep m (decWalk D m e F) (nodeRec D i).element st0.pos scope count) x (fun _ _ => hc _ _ _ _) _ _ st'
    hpre k hx rest]
  rfl

theorem step_hit {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (h : DecCall D m e F i s scope st j t sc st')
    (x : Nat) : decStep D m (hit D m e F j t sc st' x) e i s scope st = .error x := by
  cases h with
  | vec hpl hs hk hv hsc k hkl _ hpre => exact hit_vec (hit_orWalk x) hpl hs hk hv hsc k hkl hpre (hit_self x)
  | contPart hpl hs hk => exact hit_contPart hpl hs hk (hit_self x)
  | fixedField v st0 hF k hkl hfv _ hpre => exact hit_fixedField (hit_orWalk x) v st0 hF k hkl hfv _ hpre (hit_self x)
  | varField v st0 st1 hF hpass f0 rest hfl hfirst hchk k hkl _ hpre =>
    exact hit_varField (hit_orWalk x) v st0 st1 hF hpass f0 rest hfl hfirst hchk k hkl _ hpre (hit_self x)
  | elemFixed r b st0 hP hk1 hk2 hk3 hes hsc0 hdiv hlen k hkl _ hpre =>
    exact hit_elemFixed (hit_orWalk x) r b st0 hP hk1 hk2 hk3 hes hsc0 hdiv hlen k hkl _ hpre (hit_self x)
  | elemNested r b st0 hP hk1 hk2 hk3 hes hne count htab hchk k hkl _ hpre =>
    exact hit_elemNested (hit_orWalk x) r b st0 hP hk1 hk2 hk3 hes hne count htab hchk k hkl _ hpre (hit_self x)

/-! ## Extraction -/

/-- A property `P` that the step's child function need meet only on its calls in `P` holds
of every child call. -/
theorem extract {P : Nat → SlotRef → Nat → DState → Prop}
    (hcong : ∀ c : DecChild, (∀ j t sc st', P j t sc st' → c j t sc st' = decWalk D m e F j t sc st') →
      decStep D m c e i s scope st = decStep D m (decWalk D m e F) e i s scope st)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (h : DecCall D m e F i s scope st j t sc st') :
    P j t sc st' := by
  apply Classical.byContradiction
  intro hP
  have hag : ∀ x, ∀ j' t' sc' st'', P j' t' sc' st'' →
      hit D m e F j t sc st' x j' t' sc' st'' = decWalk D m e F j' t' sc' st'' := by
    intro x j' t' sc' st'' hp
    unfold hit
    rw [if_neg]
    intro heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    exact hP hp
  have h1 := hcong _ (hag 0)
  have h2 := hcong _ (hag 1)
  rw [step_hit h 0] at h1
  rw [step_hit h 1, ← h1] at h2
  cases h2

/-- Every child call meets `CallOk` at fuel `F` when the caller meets it at `F + 1`. -/
theorem call_ok {pos0 : Nat} (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector)
    (hp : CallOk D e pos0 (F + 1) i s scope st) {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (h : DecCall D m e F i s scope st j t sc st') : CallOk D e pos0 F j t sc st' :=
  extract (P := CallOk D e pos0 F) (fun c hc => step_congr hN hE F i s scope st hp c hc) h

/-- Measure mode: every child call meets `MOk` at fuel `F`. -/
theorem call_mok {pos0 : Nat} (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector) (hV : DecodeEntry2.VfB D)
    (hp : DecodeEntry2.MOk D e pos0 (F + 1) i s scope st) {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (h : DecCall D m e F i s scope st j t sc st') : DecodeEntry2.MOk D e pos0 F j t sc st' :=
  extract (P := DecodeEntry2.MOk D e pos0 F) (fun c hc => DecodeEntry2.mstep hN hE hV F i s scope st hp c hc) h

/-- Write mode: when the step with `aChild` (calls outside `AccOk` sent to any oracle) is the
step (`write_inside`, or `aWalk_eq` one level up), every child call meets `AccOk`. -/
theorem call_acc {pos0 v N : Nat} (hN : MerkleSeq.AllValid D) (hE : D.NoEmptyVector)
    (hstep : ∀ o, decStep D m (DecodeEntry2.aChild D m e pos0 v N F o) e i s scope st =
      decStep D m (decWalk D m e F) e i s scope st)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (h : DecCall D m e F i s scope st j t sc st') :
    DecodeEntry2.AccOk D m e pos0 v N F j t sc st' := by
  refine extract (P := DecodeEntry2.AccOk D m e pos0 v N F) (fun c hc => ?_) h
  have hce : DecodeEntry2.aChild D m e pos0 v N F c = c := by
    funext j' t' sc' st''
    unfold DecodeEntry2.aChild
    split
    · rename_i hacc
      rw [DecodeEntry2.aWalk_eq hN hE c F j' t' sc' st'' hacc, hc j' t' sc' st'' hacc]
    · rfl
  rw [← hce]; exact hstep c

end Ssz.Proofs.Reference.CallSite.DecodeRel
