import SszProofs.RISCV64.ssz_get_generalized_index.Ops2
import SszReference.Reference.GindexWalk
import SszProofs.Reference.GindexWalk

/-! The loop of `ssz_get_generalized_index` against `Reference.gindexStep`: the public
data of a call, the memory context of the loop, the register view at the loop head,
and bounded runs. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (Placed imageSpan)

/-- The public data of a call: the image base, the contract memory on the readable
bytes (`V`), and the arguments. -/
structure Pub where
  base : Addr
  V : Crypto.Baseline.Memory
  d : Nat
  path : Nat
  gix : Nat

namespace Pub
def D (P : Pub) : Descriptor := descriptorAt P.V P.d
def t0 (P : Pub) : Nat := P.d + P.D.nodesOffset
def t1 (P : Pub) : Nat := P.d + P.D.fieldsOffset
def p0 (P : Pub) : Nat := P.path + pathOffset P.V P.path
def cnt (P : Pub) : Nat := pathCount P.V P.path
def steps (P : Pub) : List Nat := pathSteps P.V P.path
end Pub

/-- An 8-byte field the loop may read: in the descriptor, the `Path` header, or a step. -/
def ReadQ (P : Pub) (q : Nat) : Prop :=
  (P.d ≤ q ∧ q + 8 ≤ P.d + P.D.size) ∨ (P.path ≤ q ∧ q + 8 ≤ P.path + 24) ∨
    (P.p0 ≤ q ∧ q + 8 ≤ P.p0 + 8 * P.cnt)

/-- The memory context: every such field is readable and holds its public value. -/
def Ctx (P : Pub) (m0 M : Memory) : Prop :=
  ∀ q, ReadQ P q → m0.canRead (BitVec.ofNat 64 q) 8 = true ∧
    M.read64 (BitVec.ofNat 64 q) = BitVec.ofNat 64 (u64At P.V q)

/-- What the walk needs of a node: its element node, or its field records, exist. -/
structure NodeOk (D : Descriptor) (i : Nat) : Prop where
  lt : i < D.nodesCount
  kind : (nodeRec D i).kind ≤ 9
  seq : (nodeRec D i).kind = kindVector ∨ (nodeRec D i).kind = kindList → (nodeRec D i).element < D.nodesCount
  cont : (nodeRec D i).kind = kindContainer →
    (nodeRec D i).element + (nodeRec D i).length ≤ D.fieldsCount ∧
      ∀ j, j < (nodeRec D i).length → (fieldRec D ((nodeRec D i).element + j)).node < D.nodesCount
  spine : (nodeRec D i).chunks = chunksSpine →
    (nodeRec D i).kind = kindList ∨ (nodeRec D i).kind = kindBitList ∨ (nodeRec D i).kind = kindContainer

/-- The layout facts the machine proof uses. -/
structure Good (P : Pub) : Prop where
  dA : P.d % 8 = 0
  dF : P.d + P.D.size ≤ 2 ^ 64
  no : 48 ≤ P.D.nodesOffset
  noA : P.D.nodesOffset % 8 = 0
  nf : P.D.nodesOffset + 72 * P.D.nodesCount ≤ P.D.fieldsOffset
  foA : P.D.fieldsOffset % 8 = 0
  fs : P.D.fieldsOffset + 32 * P.D.fieldsCount ≤ P.D.size
  root : P.D.root < P.D.nodesCount
  nodes : ∀ i, i < P.D.nodesCount → NodeOk P.D i
  pA : P.path % 8 = 0
  pO : 24 ≤ pathOffset P.V P.path
  pOA : pathOffset P.V P.path % 8 = 0
  pS : pathOffset P.V P.path + 8 * P.cnt ≤ pathSize P.V P.path
  pF : P.path + pathSize P.V P.path ≤ 2 ^ 64
  gA : P.gix % 8 = 0
  gF : P.gix + 8 ≤ 2 ^ 64

/-- A flag register. -/
def b2 (b : Bool) : Addr := if b then 1 else 0

/-- A register view given as a list of (register number, value). -/
def regsOf (l : List (Nat × Addr)) : Regs := fun x => l.lookup x.toNat

/-- The registers that stay fixed through the loop, and the step counter `k`. -/
def baseL (P : Pub) (k : Nat) : List (Nat × Addr) :=
  [(0, 0), (5, BitVec.ofNat 64 P.t0), (6, BitVec.ofNat 64 P.t1), (28, BitVec.ofNat 64 P.p0),
    (29, BitVec.ofNat 64 P.cnt), (30, BitVec.ofNat 64 k)]

/-- A view: the `extra` registers on top of `baseL`. -/
def vw (P : Pub) (k : Nat) (extra : List (Nat × Addr)) : Regs := regsOf (extra ++ baseL P k)

/-- The address of `TypeNode` number `i`. -/
def naddr (P : Pub) (i : Nat) : Addr := BitVec.ofNat 64 (P.t0 + 72 * i)

/-- The register view at the loop head (`1:`) before step `k`, in walk state `st`. -/
def headR (P : Pub) (k : Nat) (st : GState) : Regs :=
  vw P k [(7, naddr P st.node), (10, BitVec.ofNat 64 st.index), (13, b2 st.packed), (18, b2 st.over)]

/-- A read the loop may make: an 8-byte field of `ReadQ`. -/
def RdOk (P : Pub) (a : Addr) : Prop := ∃ q, ReadQ P q ∧ a = BitVec.ofNat 64 q

/-- A run of at most `c` instructions whose accesses and count depend only on the view. -/
def RunB (P : Pub) (N : Nat) (R : Regs) (N' : Nat) (R' : Regs) (c : Nat) : Prop :=
  ∃ A n, n ≤ c ∧ Run P.base (Ctx P) (RdOk P) N R N' R' A n

theorem RunB.of {P : Pub} {N N' : Nat} {R R' : Regs} {A : List Access} {n c : Nat}
    (h : Run P.base (Ctx P) (RdOk P) N R N' R' A n) (hn : n ≤ c) : RunB P N R N' R' c := ⟨A, n, hn, h⟩

theorem RunB.trans {P : Pub} {N N1 N2 : Nat} {R R1 R2 : Regs} {c1 c2 : Nat}
    (h1 : RunB P N R N1 R1 c1) (h2 : RunB P N1 R1 N2 R2 c2) : RunB P N R N2 R2 (c1 + c2) := by
  obtain ⟨A1, n1, l1, r1⟩ := h1
  obtain ⟨A2, n2, l2, r2⟩ := h2
  exact ⟨_, _, by omega, r1.trans r2⟩

theorem RunB.mono {P : Pub} {N N' : Nat} {R R' : Regs} {c c' : Nat}
    (h : RunB P N R N' R' c) (hc : c ≤ c') : RunB P N R N' R' c' := by
  obtain ⟨A, n, l, r⟩ := h
  exact ⟨A, n, by omega, r⟩

theorem RunB.weaken {P : Pub} {N N' : Nat} {R R1 R2 : Regs} {c : Nat}
    (h : RunB P N R N' R1 c) (hw : ∀ x v, R2 x = some v → R1 x = some v) : RunB P N R N' R2 c := by
  obtain ⟨A, n, l, r⟩ := h
  exact ⟨A, n, l, r.weaken hw⟩

theorem RunB.strengthen {P : Pub} {N N' : Nat} {R R1 R' : Regs} {c : Nat}
    (h : RunB P N R1 N' R' c) (hw : ∀ x v, R1 x = some v → R x = some v) : RunB P N R N' R' c := by
  obtain ⟨A, n, l, r⟩ := h
  exact ⟨A, n, l, r.strengthen hw⟩

theorem regsOf_weaken {R : Regs} {l : List (Nat × Addr)}
    (h : ∀ p ∈ l, p.1 < 32 ∧ R (BitVec.ofNat 5 p.1) = some p.2) :
    ∀ x v, regsOf l x = some v → R x = some v := by
  intro x v hx
  unfold regsOf at hx
  induction l generalizing v with
  | nil => simp at hx
  | cons p l ih =>
    obtain ⟨n, w⟩ := p
    simp only [List.lookup_cons] at hx
    split at hx
    · next e =>
      simp only [Option.some.injEq] at hx
      subst hx
      have := (h (n, w) (by simp)).2
      simp only [beq_iff_eq] at e
      have ex : x = BitVec.ofNat 5 n := by rw [← e]; simp
      rw [ex]; exact this
    · exact ih (fun p hp => h p (by simp [hp])) v hx

/-- Weaken a run's end view to a view list: `wk` checks each entry. -/
macro "wk" : tactic => `(tactic| (apply Ssz.RISCV64.GG.regsOf_weaken; simp only [List.cons_append, List.nil_append, baseL,
  List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; and_intros <;> first | decide | rfl))

/-- Load of a readable field. -/
theorem ctx_load {P : Pub} {q : Nat} {addr : Addr} (hq : ReadQ P q) (ha : addr.toNat = q) (al : q % 8 = 0) :
    RdOk P addr ∧ ∀ m0 M, Ctx P m0 M → addr.toNat % 8 = 0 ∧ m0.canRead addr 8 = true ∧
      M.read64 addr = BitVec.ofNat 64 (u64At P.V q) := by
  have e : addr = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq; rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := addr.isLt; omega)]
  refine ⟨⟨q, hq, e⟩, ?_⟩
  intro m0 M cx
  subst e
  obtain ⟨c1, c2⟩ := cx q hq
  exact ⟨by rw [ha]; exact al, c1, c2⟩

/-! ## The loop turn as the RISC-V code computes it

`stepA` is `Reference.gindexStep` with two differences. `sll` shifts by the depth
modulo 64, so at depth 64 the index register keeps its bits; the overflow flag is
then set (the index is not 0), so the final result does not change. The spine
placement pushes its bits one at a time into a 64 bit register, and the overflow flag
collects every top bit that falls out: `spineA` states what the registers hold at the
end (the index modulo 2^64, and the flag). `stepA_sim` states that both agree. -/

def shiftA (i1 depth leaf : Nat) : Nat := (i1 <<< (depth % 64)) % 2 ^ 64 ||| leaf

def shiftR (i1 depth leaf : Nat) : Nat := (i1 <<< depth) % 2 ^ 64 ||| leaf

/-- The registers after the spine placement of `leaf` (labels 62 to 68). -/
def spineA (st : GState) (leaf next : Nat) (packed : Bool) : GState :=
  ⟨next, spineIndex st.index leaf % 2 ^ 64, packed, st.over || decide (2 ^ 64 ≤ spineIndex st.index leaf)⟩

/-- One loop turn over the node record `n` and the leaf result `L`, with the depth shift `sh`
and the spine placement `sp`. -/
def turn (sh : Nat → Nat → Nat → Nat) (sp : GState → Nat → Nat → Bool → GState) (st : GState) (n : TypeNode)
    (L : Except Nat (Nat × Nat × Bool)) (step : Nat) (last : Bool) : GOut :=
  if st.packed then .fail Status.NO_PARTS
  else if n.kind ≤ kindBoolean then .fail Status.NO_PARTS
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
    match L with
    | .error c => .fail c
    | .ok (leaf, next, packed) =>
      if n.chunks = chunksSpine then .next (sp st leaf next packed) else
      let depth := treeDepth n.chunks
      let (i1, o1) :=
        if isListKind n.kind then (st.index * 2 % 2 ^ 64, st.over || decide (2 ^ 63 ≤ st.index))
        else (st.index, st.over)
      let (i2, o2) :=
        if depth = 0 then (i1, o1)
        else (sh i1 depth leaf, o1 || decide (i1 >>> (64 - depth) ≠ 0))
      .next ⟨next, i2, packed, o2⟩

def stepA (D : Descriptor) (st : GState) (step : Nat) (last : Bool) : GOut :=
  turn shiftA spineA st (nodeRec D st.node) (gindexLeaf D st (nodeRec D st.node) step) step last

theorem gindexStep_turn (D : Descriptor) (st : GState) (step : Nat) (last : Bool) :
    gindexStep D st step last =
      turn shiftR spineTurn st (nodeRec D st.node) (gindexLeaf D st (nodeRec D st.node) step) step last := by
  unfold gindexStep turn
  dsimp only
  generalize gindexLeaf D st (nodeRec D st.node) step = L
  generalize nodeRec D st.node = n
  cases L <;> rfl

def runA (D : Descriptor) : GState → List Nat → Except Nat GState
  | st, [] => .ok st
  | st, step :: rest =>
    match stepA D st step rest.isEmpty with
    | .fail c => .error c
    | .stop st' => .ok st'
    | .next st' => runA D st' rest

/-- The RISC-V state `a` stands for the reference state `r`. -/
def Sim (a r : GState) : Prop :=
  a.node = r.node ∧ a.packed = r.packed ∧ a.over = r.over ∧ (r.over = false → a.index = r.index)

/-- A reference state that has not overflowed has an index of at least 1. -/
def RI (r : GState) : Prop := r.over = false → 1 ≤ r.index

def SimOut : GOut → GOut → Prop
  | .fail c, .fail c' => c = c'
  | .stop a, .stop r => Sim a r
  | .next a, .next r => Sim a r
  | _, _ => False

end Ssz.RISCV64.GG

namespace Ssz.RISCV64.GG
open Ssz.Layout Ssz.Reference

theorem or_sim (o : Bool) (a r : Nat) (h : o = false → a = r) (f : Nat → Bool) :
    (o || f a) = (o || f r) := by
  cases o
  · rw [h rfl]
  · rfl

theorem shift_sim (a r : Nat) (o : Bool) (h : o = false → a = r) (d leaf : Nat) (hd : d ≤ 64) (hd0 : d ≠ 0)
    (h2 : (o || decide (r >>> (64 - d) ≠ 0)) = false) : shiftA a d leaf = (r <<< d) % 2 ^ 64 ||| leaf := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Decidable.not_not] at h2
  rw [h h2.1]
  unfold shiftA
  by_cases e : d = 64
  · subst e
    simp only [Nat.sub_self, Nat.shiftRight_zero] at h2
    rw [h2.2]; simp
  · rw [Nat.mod_eq_of_lt (by omega : d < 64)]

theorem spineIndex_pos {g0 : Nat} (hg : 1 ≤ g0) {c : Nat} (hc : c < 2 ^ 64) : 1 ≤ spineIndex g0 c := by
  have h := spineIndex_bits hg hc
  by_contra h0
  have h1 : spineIndex g0 c = 0 := by omega
  rw [h1] at h
  have h2 : Nat.log2 0 = 0 := by decide
  have h3 : 2 ≤ spineAdded c := by
    show 2 ≤ 2 + (spineWalk c 0).2 / 2 + (spineWalk c 0).2
    omega
  omega

/-- The spine placement of the registers stands for the reference one. -/
theorem spine_sim (a r : GState) (h : Sim a r) (hr : RI r) (leaf next : Nat) (pk : Bool) (hl : leaf < 2 ^ 64) :
    Sim (spineA a leaf next pk) (spineTurn r leaf next pk) := by
  obtain ⟨hn, hp, ho, hi⟩ := h
  unfold spineA spineTurn
  by_cases hov : r.over = true
  · rw [if_pos hov]
    refine ⟨rfl, rfl, ?_, fun h => by simp at h⟩
    show (a.over || decide (2 ^ 64 ≤ spineIndex a.index leaf)) = true
    simp [ho, hov]
  · have hov' : r.over = false := by simpa using hov
    have h1 := hr hov'
    have ia := hi hov'
    rw [if_neg hov]
    by_cases hf : Nat.log2 r.index + 1 + spineAdded leaf ≤ 64
    · rw [if_pos hf]
      have hlt : spineIndex r.index leaf < 2 ^ 64 := (spineIndex_lt_iff h1 hl).mpr hf
      refine ⟨rfl, rfl, ?_, fun _ => ?_⟩
      · show (a.over || decide (2 ^ 64 ≤ spineIndex a.index leaf)) = false
        rw [ia, ho, hov']
        have : ¬ 2 ^ 64 ≤ spineIndex r.index leaf := by omega
        rw [decide_eq_false this]; rfl
      · show spineIndex a.index leaf % 2 ^ 64 = spineIndex r.index leaf
        rw [ia]; exact Nat.mod_eq_of_lt hlt
    · rw [if_neg hf]
      have hge : ¬ spineIndex r.index leaf < 2 ^ 64 := fun h => hf ((spineIndex_lt_iff h1 hl).mp h)
      refine ⟨rfl, rfl, ?_, fun h => by simp at h⟩
      show (a.over || decide (2 ^ 64 ≤ spineIndex a.index leaf)) = true
      rw [ia]
      have : 2 ^ 64 ≤ spineIndex r.index leaf := by omega
      rw [decide_eq_true this, Bool.or_true]

/-- The stop of the length and the active fields steps. -/
theorem stop_sim (a r : GState) (hn : a.node = r.node) (hi : r.over = false → a.index = r.index) :
    Sim ⟨a.node, a.index * 2 % 2 ^ 64 + 1, r.packed, r.over || decide (2 ^ 63 ≤ a.index)⟩
      ⟨r.node, r.index * 2 % 2 ^ 64 + 1, r.packed, r.over || decide (2 ^ 63 ≤ r.index)⟩ := by
  refine ⟨hn, rfl, or_sim _ _ _ hi (fun i => decide (2 ^ 63 ≤ i)), fun h0 => ?_⟩
  simp only [Bool.or_eq_false_iff] at h0
  show a.index * 2 % 2 ^ 64 + 1 = r.index * 2 % 2 ^ 64 + 1
  rw [hi h0.1]

theorem turn_sim (a r : GState) (h : Sim a r) (hr : RI r) (n : TypeNode) (L : Except Nat (Nat × Nat × Bool)) (s : Nat)
    (last : Bool) (hd : treeDepth n.chunks ≤ 64) (hL : ∀ v, L = .ok v → v.1 < 2 ^ 64) :
    SimOut (turn shiftA spineA a n L s last) (turn shiftR spineTurn r n L s last) := by
  have h' := h
  obtain ⟨hn, hp, ho, hi⟩ := h
  unfold turn
  rw [hp, ho]
  cases hpk : r.packed
  · simp only [Bool.false_eq_true, if_false]
    by_cases k : n.kind ≤ kindBoolean
    · simp only [k, if_true]; rfl
    simp only [k, if_false]
    by_cases sl : s = stepLength
    · simp only [sl, if_true]
      by_cases lk : isListKind n.kind = true
      · simp only [lk, if_true]
        cases last
        · rfl
        · simp only [Bool.not_true, Bool.false_eq_true, if_false]
          have := stop_sim a r hn hi
          rw [hpk] at this; exact this
      · simp only [lk]; rfl
    simp only [sl, if_false]
    by_cases sa : s = stepActiveFields
    · simp only [sa, if_true]
      by_cases hc : n.kind = kindContainer ∧ n.chunks = chunksSpine
      · simp only [hc, and_self, if_true]
        cases last
        · rfl
        · simp only [Bool.not_true, Bool.false_eq_true, if_false]
          have := stop_sim a r hn hi
          rw [hpk] at this; exact this
      · simp only [hc, if_false]; rfl
    simp only [sa, if_false]
    cases L with
    | error c => rfl
    | ok v =>
      obtain ⟨leaf, next, packed⟩ := v
      dsimp only
      by_cases hs : n.chunks = chunksSpine
      · simp only [hs, if_true]
        exact spine_sim a r h' hr leaf next packed (hL _ rfl)
      simp only [hs, if_false]
      by_cases lk : isListKind n.kind = true
      · simp only [lk, if_true]
        by_cases d0 : treeDepth n.chunks = 0
        · simp only [d0, if_true]
          refine ⟨rfl, rfl, or_sim _ _ _ hi (fun i => decide (2 ^ 63 ≤ i)), fun h0 => ?_⟩
          simp only [Bool.or_eq_false_iff] at h0
          show a.index * 2 % 2 ^ 64 = r.index * 2 % 2 ^ 64
          rw [hi h0.1]
        · simp only [d0, if_false]
          have h1 : (r.over || decide (2 ^ 63 ≤ a.index)) = false → a.index * 2 % 2 ^ 64 = r.index * 2 % 2 ^ 64 := by
            intro h0; simp only [Bool.or_eq_false_iff] at h0; rw [hi h0.1]
          rw [or_sim _ _ _ hi (fun i => decide (2 ^ 63 ≤ i))] at h1 ⊢
          refine ⟨rfl, rfl, or_sim _ _ _ h1 (fun i => decide (i >>> (64 - treeDepth n.chunks) ≠ 0)), fun h0 => ?_⟩
          exact shift_sim _ _ _ h1 _ leaf hd d0 h0
      · simp only [lk, Bool.false_eq_true, if_false]
        by_cases d0 : treeDepth n.chunks = 0
        · simp only [d0, if_true]
          exact ⟨rfl, rfl, rfl, hi⟩
        · simp only [d0, if_false]
          refine ⟨rfl, rfl, or_sim _ _ _ hi (fun i => decide (i >>> (64 - treeDepth n.chunks) ≠ 0)), fun h0 => ?_⟩
          exact shift_sim _ _ _ hi _ leaf hd d0 h0
  · rfl

theorem stepA_sim (D : Descriptor) (a r : GState) (h : Sim a r) (hr : RI r) (s : Nat) (last : Bool)
    (hd : treeDepth (nodeRec D r.node).chunks ≤ 64)
    (hL : ∀ v, gindexLeaf D r (nodeRec D r.node) s = .ok v → v.1 < 2 ^ 64) :
    SimOut (stepA D a s last) (gindexStep D r s last) := by
  have leafEq : gindexLeaf D a (nodeRec D a.node) s = gindexLeaf D r (nodeRec D r.node) s := by
    unfold gindexLeaf; rw [h.1]
  unfold stepA; rw [gindexStep_turn, leafEq, h.1]
  exact turn_sim a r h hr _ _ s last hd hL

end Ssz.RISCV64.GG
