import SszProofs.Reference.GindexWalk

/-! The loop turn as the x86-64 code computes it, and its agreement with the
reference walk `Ssz.Reference.gindexWalk`.

The x86-64 code shifts the index by the tree depth with `shl %cl, %r8`, and the
processor takes the count modulo 64. `Reference.gindexStep` shifts by the depth
itself. The two differ only at depth 64 (a type with more than 2^63 chunks):
there the code keeps `index ||| leaf` and the reference keeps `leaf`. In that
case both set the overflow flag (the index is not 0 there unless the flag was
already set), so the walks end with the same result. The step `SSZ_STEP_ACTIVE_FIELDS` and the
spine placement (`spineTurn`) are as in the reference. `asmStep` is the turn of the code;
`asmWalk_eq` is the agreement. -/
namespace Ssz.X86_64.ssz_get_generalized_index

open Ssz.Layout Ssz.Reference

/-- One loop turn of the x86-64 code: `gindexStep` with the shift count taken
modulo 64. -/
def asmStep (D : Descriptor) (st : GState) (step : Nat) (last : Bool) : GOut :=
  if st.packed then .fail Status.NO_PARTS
  else
    let n := nodeRec D st.node
    if n.kind ≤ kindBoolean then .fail Status.NO_PARTS
    else if step = stepLength then
      if isListKind n.kind then
        if !last then .fail Status.NO_PARTS_MIXIN
        else .stop { st with index := st.index * 2 % 2 ^ 64 + 1, over := st.over || decide (2 ^ 63 ≤ st.index) }
      else .fail Status.NO_MIXIN
    else if step = stepActiveFields then
      if n.kind = kindContainer ∧ n.chunks = chunksSpine then
        if !last then .fail Status.NO_PARTS_MIXIN
        else .stop { st with index := st.index * 2 % 2 ^ 64 + 1, over := st.over || decide (2 ^ 63 ≤ st.index) }
      else .fail Status.NO_MIXIN
    else
      match gindexLeaf D st n step with
      | .error c => .fail c
      | .ok (leaf, next, packed) =>
        if n.chunks = chunksSpine then .next (spineTurn st leaf next packed) else
        let depth := treeDepth n.chunks
        let (i1, o1) :=
          if isListKind n.kind then (st.index * 2 % 2 ^ 64, st.over || decide (2 ^ 63 ≤ st.index))
          else (st.index, st.over)
        let (i2, o2) :=
          if depth = 0 then (i1, o1)
          else ((i1 <<< (depth % 64)) % 2 ^ 64 ||| leaf, o1 || decide (i1 >>> (64 - depth) ≠ 0))
        .next ⟨next, i2, packed, o2⟩

def asmRun (D : Descriptor) : GState → List Nat → Except Nat GState
  | st, [] => .ok st
  | st, step :: rest =>
    match asmStep D st step rest.isEmpty with
    | .fail c => .error c
    | .stop st' => .ok st'
    | .next st' => asmRun D st' rest

def asmWalk (D : Descriptor) (steps : List Nat) : Except Nat Nat :=
  match asmRun D ⟨D.root, 1, false, false⟩ steps with
  | .error c => .error c
  | .ok st => if st.over then .error Status.GINDEX_TOO_LARGE else .ok st.index

/-- Two walk states that agree except in the index of a state that overflowed. -/
def Sim (a r : GState) : Prop :=
  a.node = r.node ∧ a.packed = r.packed ∧ a.over = r.over ∧ (a.over = false → a.index = r.index)

def OutSim : GOut → GOut → Prop
  | .fail c, .fail c' => c = c'
  | .stop a, .stop r => Sim a r
  | .next a, .next r => Sim a r
  | _, _ => False

theorem treeDepth_le (c : Nat) (hc : c < 2 ^ 64) : treeDepth c ≤ 64 := by
  unfold treeDepth
  split
  · omega
  · have := (Nat.log2_lt (n := c - 1) (by omega) (k := 64)).mpr (by omega)
    omega

theorem leaf_congr (D : Descriptor) (a r : GState) (h : a.node = r.node) :
    gindexLeaf D a = gindexLeaf D r := by
  funext n s
  simp [gindexLeaf, h]

/-- The index part of a turn: the two sides agree up to `Sim`. -/
theorem num_sim (ia ir : Nat) (o : Bool) (h : o = false → ia = ir) (b : Bool) (depth leaf : Nat)
    (hd : depth ≤ 64) :
    let p1a := if b then (ia * 2 % 2 ^ 64, o || decide (2 ^ 63 ≤ ia)) else (ia, o)
    let p1r := if b then (ir * 2 % 2 ^ 64, o || decide (2 ^ 63 ≤ ir)) else (ir, o)
    let p2a := if depth = 0 then p1a
      else ((p1a.1 <<< (depth % 64)) % 2 ^ 64 ||| leaf, p1a.2 || decide (p1a.1 >>> (64 - depth) ≠ 0))
    let p2r := if depth = 0 then p1r
      else ((p1r.1 <<< depth) % 2 ^ 64 ||| leaf, p1r.2 || decide (p1r.1 >>> (64 - depth) ≠ 0))
    p2a.2 = p2r.2 ∧ (p2a.2 = false → p2a.1 = p2r.1) := by
  intro p1a p1r p2a p2r
  have h1 : p1a.2 = p1r.2 ∧ (p1a.2 = false → p1a.1 = p1r.1) := by
    cases b <;> cases o <;> simp_all [p1a, p1r]
  obtain ⟨e2, e1⟩ := h1
  by_cases hd0 : depth = 0
  · simp only [p2a, p2r, hd0, if_true]
    exact ⟨e2, e1⟩
  · simp only [p2a, p2r, hd0, if_false]
    cases ho : p1a.2
    · have ei := e1 ho
      have ho' : p1r.2 = false := by rw [← e2]; exact ho
      rw [ei, ho']
      refine ⟨rfl, ?_⟩
      intro hz
      simp only [Bool.false_or, decide_eq_false_iff_not, Decidable.not_not] at hz
      by_cases h64 : depth = 64
      · subst h64
        simp only [Nat.sub_self, Nat.shiftRight_zero] at hz
        rw [hz]; simp
      · rw [Nat.mod_eq_of_lt (by omega : depth < 64)]
    · have ho' : p1r.2 = true := by rw [← e2]; exact ho
      rw [ho']
      simp

theorem spine_sim (a r : GState) (h : Sim a r) (leaf next : Nat) (pk : Bool) :
    Sim (spineTurn a leaf next pk) (spineTurn r leaf next pk) := by
  obtain ⟨hn, hp, ho, hi⟩ := h
  by_cases hr : r.over = true
  · have ha : a.over = true := ho.trans hr
    unfold spineTurn
    rw [if_pos ha, if_pos hr]
    exact ⟨rfl, rfl, rfl, fun h => by cases h⟩
  · have hr' : r.over = false := by simpa using hr
    have ha : a.over = false := ho.trans hr'
    have hix := hi ha
    unfold spineTurn
    have c1 : ¬ a.over = true := by simp [ha]
    rw [if_neg c1, if_neg hr, hix]
    exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem step_sim (D : Descriptor) (hc : ∀ i, (nodeRec D i).chunks < 2 ^ 64) (a r : GState) (h : Sim a r)
    (s : Nat) (l : Bool) : OutSim (asmStep D a s l) (gindexStep D r s l) := by
  obtain ⟨hn, hp, ho, hi⟩ := h
  have hcn := hc r.node
  unfold asmStep gindexStep
  rw [hn, hp, leaf_congr D a r hn]
  generalize nodeRec D r.node = n at hcn ⊢
  cases hpk : r.packed
  · simp only [Bool.false_eq_true, if_false]
    by_cases hk : n.kind ≤ kindBoolean
    · simp only [hk, if_true, OutSim]
    simp only [hk, if_false]
    by_cases hs : s = stepLength
    · simp only [hs, if_true]
      by_cases hl : isListKind n.kind = true
      · simp only [hl, if_true]
        cases l
        · simp only [Bool.not_false, if_true, OutSim]
        · simp only [Bool.not_true, Bool.false_eq_true, if_false, OutSim, Sim]
          cases hr : r.over <;> simp_all
      · simp only [hl, Bool.false_eq_true, if_false, OutSim]
    simp only [hs, if_false]
    by_cases ha : s = stepActiveFields
    · simp only [ha, if_true]
      by_cases hcs : n.kind = kindContainer ∧ n.chunks = chunksSpine
      · simp only [if_pos hcs]
        cases l
        · simp only [Bool.not_false, if_true, OutSim]
        · simp only [Bool.not_true, Bool.false_eq_true, if_false, OutSim, Sim]
          cases hr : r.over <;> simp_all
      · simp only [if_neg hcs, OutSim]
    simp only [ha, if_false]
    generalize gindexLeaf D r n s = L
    cases L with
    | error c => simp only [OutSim]
    | ok v =>
      obtain ⟨leaf, next, packed⟩ := v
      by_cases hsp : n.chunks = chunksSpine
      · simp only [hsp, if_true, OutSim]
        exact spine_sim a r ⟨hn, hp, ho, hi⟩ leaf next packed
      simp only [hsp, if_false]
      have ns := num_sim a.index r.index r.over (fun h => hi (by rw [ho]; exact h))
        (isListKind n.kind) (treeDepth n.chunks) leaf (treeDepth_le _ hcn)
      rw [ho]
      generalize isListKind n.kind = b at ns ⊢
      generalize treeDepth n.chunks = d at ns ⊢
      simp only [OutSim, Sim, true_and]
      revert ns
      cases b <;> by_cases hd : d = 0 <;> simp [hd]
  · simp only [if_true, OutSim]

/-! ## The splice of the non-progressive turn, and what the walk keeps -/

/-- The index and overflow flag after the list shift of a turn. -/
def splice1 (b : Bool) (idx : Nat) (o : Bool) : Nat × Bool :=
  if b then (idx * 2 % 2 ^ 64, o || decide (2 ^ 63 ≤ idx)) else (idx, o)

/-- The index and overflow flag after the list shift and the depth splice, as `asmStep` computes them. -/
def splice (b : Bool) (depth leaf idx : Nat) (o : Bool) : Nat × Bool :=
  if depth = 0 then splice1 b idx o
  else (((splice1 b idx o).1 <<< (depth % 64)) % 2 ^ 64 ||| leaf,
    (splice1 b idx o).2 || decide ((splice1 b idx o).1 >>> (64 - depth) ≠ 0))

theorem splice1_lt (b : Bool) (idx : Nat) (o : Bool) (hi : idx < 2 ^ 64) : (splice1 b idx o).1 < 2 ^ 64 := by
  cases b <;> simp only [splice1, if_true, Bool.false_eq_true, if_false] <;> omega

theorem splice_lt (b : Bool) (depth leaf idx : Nat) (o : Bool) (hi : idx < 2 ^ 64) (hl : leaf < 2 ^ 64) :
    (splice b depth leaf idx o).1 < 2 ^ 64 := by
  have h1 := splice1_lt b idx o hi
  unfold splice
  split
  · exact h1
  · exact Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) hl

theorem splice1_pos (b : Bool) (idx : Nat) (o : Bool) (hi : idx < 2 ^ 64) (hpos : o = false → 1 ≤ idx) :
    (splice1 b idx o).2 = false → 1 ≤ (splice1 b idx o).1 := by
  cases b
  · simpa [splice1] using hpos
  · intro h2
    simp only [splice1, if_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h2
    have := hpos h2.1
    simp only [splice1, if_true]
    omega

theorem splice_pos (b : Bool) (depth leaf idx : Nat) (o : Bool) (hi : idx < 2 ^ 64) (hd : depth ≤ 64)
    (hpos : o = false → 1 ≤ idx) :
    (splice b depth leaf idx o).2 = false → 1 ≤ (splice b depth leaf idx o).1 := by
  have h1 := splice1_pos b idx o hi hpos
  have h1lt := splice1_lt b idx o hi
  unfold splice
  generalize splice1 b idx o = q at h1 h1lt ⊢
  by_cases hz : depth = 0
  · rw [if_pos hz]; exact h1
  · rw [if_neg hz]
    intro h
    change (q.2 || decide (q.1 >>> (64 - depth) ≠ 0)) = false at h
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Decidable.not_not] at h
    obtain ⟨h2, h3⟩ := h
    have hq := h1 h2
    change 1 ≤ ((q.1 <<< (depth % 64)) % 2 ^ 64 ||| leaf)
    have hlt : q.1 < 2 ^ (64 - depth) := by
      by_contra hc
      have hc' : 2 ^ (64 - depth) ≤ q.1 := Nat.le_of_not_lt hc
      have : 0 < q.1 >>> (64 - depth) := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_pos_iff.mpr ⟨Nat.two_pow_pos _, hc'⟩
      omega
    have hd64 : depth < 64 := by
      by_contra hc
      have h64 : depth = 64 := by omega
      rw [h64, show 64 - 64 = 0 from rfl, Nat.pow_zero] at hlt
      omega
    have hwrap : q.1 * 2 ^ depth < 2 ^ 64 := by
      calc q.1 * 2 ^ depth < 2 ^ (64 - depth) * 2 ^ depth := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
        _ = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
    have hpos2 : 1 ≤ (q.1 <<< (depth % 64)) % 2 ^ 64 := by
      rw [Nat.mod_eq_of_lt hd64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hwrap]
      have := Nat.le_mul_of_pos_right q.1 (Nat.two_pow_pos depth)
      omega
    exact Nat.le_trans hpos2 Nat.left_le_or

/-- The state after the leaf of a position step (the turn of `gindexStep` after `gindexLeaf`). -/
def afterLeaf (st : GState) (n : TypeNode) (leaf next : Nat) (packed : Bool) : GState :=
  if n.chunks = chunksSpine then spineTurn st leaf next packed
  else ⟨next, (splice (isListKind n.kind) (treeDepth n.chunks) leaf st.index st.over).1, packed,
    (splice (isListKind n.kind) (treeDepth n.chunks) leaf st.index st.over).2⟩

theorem run_sim (D : Descriptor) (hc : ∀ i, (nodeRec D i).chunks < 2 ^ 64) :
    ∀ (steps : List Nat) (a r : GState), Sim a r →
      (∀ c, asmRun D a steps = .error c ↔ gindexRun D r steps = .error c) ∧
      (∀ a', asmRun D a steps = .ok a' → ∃ r', gindexRun D r steps = .ok r' ∧ Sim a' r') ∧
      (∀ r', gindexRun D r steps = .ok r' → ∃ a', asmRun D a steps = .ok a')
  | [], a, r, h => by
    refine ⟨fun c => by simp [asmRun, gindexRun], fun a' ha => ?_, fun r' hr => ⟨a, rfl⟩⟩
    simp only [asmRun, Except.ok.injEq] at ha
    exact ⟨r, rfl, ha ▸ h⟩
  | s :: rest, a, r, h => by
    have hs := step_sim D hc a r h s rest.isEmpty
    unfold asmRun gindexRun
    generalize asmStep D a s rest.isEmpty = A at hs ⊢
    generalize gindexStep D r s rest.isEmpty = B at hs ⊢
    cases A <;> cases B <;> simp only [OutSim] at hs <;> dsimp only
    · exact run_sim D hc rest _ _ hs
    · refine ⟨by simp, fun a' ha => ?_, fun r' _ => ⟨_, rfl⟩⟩
      simp only [Except.ok.injEq] at ha; subst ha
      exact ⟨_, rfl, hs⟩
    · subst hs
      exact ⟨fun c => Iff.rfl, by simp, by simp⟩

theorem asmWalk_eq (D : Descriptor) (hc : ∀ i, (nodeRec D i).chunks < 2 ^ 64) (steps : List Nat) :
    asmWalk D steps = gindexWalk D steps := by
  have h0 : Sim ⟨D.root, 1, false, false⟩ ⟨D.root, 1, false, false⟩ := ⟨rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨he, ho, hr⟩ := run_sim D hc steps _ _ h0
  unfold asmWalk gindexWalk
  cases ha : asmRun D ⟨D.root, 1, false, false⟩ steps with
  | error c => rw [(he c).mp ha]
  | ok a' =>
    obtain ⟨r', hr', hs⟩ := ho a' ha
    rw [hr']
    obtain ⟨-, -, hov, hix⟩ := hs
    simp only
    rw [hov]
    cases hro : r'.over
    · simp [hix (by rw [hov]; exact hro)]
    · simp

end Ssz.X86_64.ssz_get_generalized_index
