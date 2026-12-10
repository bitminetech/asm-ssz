import SszProofs.ARM64.ssz_get_generalized_index.SpineRel
import SszProofs.Reference.GindexWalk

/-!
One pass of the model loop against one turn of the node walk
`Ssz.Reference.gindexStep` (`iter_sim`): the same refusal, the same end, or the
next loop state for the next walk state; and every load of the pass reads 8
bytes of the descriptor or of the `Path`.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Crypto.Baseline Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.GindexStep Ssz.Proofs.Reference.MerkleReaders Ssz.Proofs.Reference.MerkleNodes
open Ssz.Proofs.Reference.MerkleSeq Ssz.Proofs.Reference.GindexArith

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- 8 readable bytes at `a`: in the descriptor, the `Path` header, or the steps. -/
def Rd (m : Crypto.Baseline.Memory) (d path : Nat) (a : Nat) : Prop :=
  (d ≤ a ∧ a + 8 ≤ d + (descriptorAt m d).size) ∨ (path ≤ a ∧ a + 8 ≤ path + 24) ∨
    (path + pathOffset m path ≤ a ∧ a + 8 ≤ path + pathOffset m path + 8 * pathCount m path)

/-- The read function and the loop constants of one call. -/
structure W (m : Crypto.Baseline.Memory) (d path : Nat) (rd : BitVec 64 → BitVec 64) (K : Kc) : Prop where
  valid : DescriptorValid m d
  hdr : PathHeader m path
  rd : ∀ a, Rd m d path a → rd (BitVec.ofNat 64 a) = BitVec.ofNat 64 (u64At m a)
  k9 : K.x9 = BitVec.ofNat 64 (d + (descriptorAt m d).nodesOffset)
  k10 : K.x10 = BitVec.ofNat 64 (d + (descriptorAt m d).fieldsOffset)
  k12 : K.x12 = BitVec.ofNat 64 (path + pathOffset m path)
  k13 : K.x13 = BitVec.ofNat 64 (pathCount m path)

def stepAt (m : Crypto.Baseline.Memory) (path k : Nat) : Nat := u64At m (path + pathOffset m path + 8 * k)

/-- Every load of the model steps reads 8 readable bytes. -/
def LoadsOk (m : Crypto.Baseline.Memory) (d path : Nat) (xs : List MEv) : Prop :=
  ∀ x ∈ loads xs, ∃ a, x = BitVec.ofNat 64 a ∧ Rd m d path a

/-- The loop registers stand for the walk state after `k` steps. -/
structure LRel (D : Descriptor) (l : Lp) (st : GState) (k : Nat) : Prop where
  x14 : l.x14 = BitVec.ofNat 64 k
  x3 : l.x3 = if st.packed then 1#64 else 0#64
  x11 : st.packed = false → l.x11 = BitVec.ofNat 64 (D.nodeAddr st.node)
  rel : MRel l.x1 l.x15 st.index st.over
  idx : st.index < 2 ^ 64

/-- Where a model pass ends against where a walk turn ends. -/
def Corr (D : Descriptor) (k : Nat) : Out → GOut → Prop
  | .next l, .next st => LRel D l st (k + 1)
  | .done l, .stop st => MRel l.x1 l.x15 st.index st.over ∧ st.index < 2 ^ 64
  | .fail o, .fail c => failStatus o = BitVec.ofNat 64 c ∧ c < 2 ^ 64 ∧
    (o = 3320 ∨ o = 3328 ∨ o = 3336 ∨ o = 3344 ∨ o = 3352)
  | _, _ => False

theorem u64_lt (m : Crypto.Baseline.Memory) (a : Nat) : u64At m a < 2 ^ 64 := Ssz.Proofs.Reference.MerklePacked.readLE_lt m 8 a

theorem loadsOk_append {m : Crypto.Baseline.Memory} {d path : Nat} {a b : List MEv} (ha : LoadsOk m d path a)
    (hb : LoadsOk m d path b) : LoadsOk m d path (a ++ b) := by
  intro x hx
  simp only [loads, List.filterMap_append, List.mem_append] at hx
  rcases hx with h | h
  · exact ha x h
  · exact hb x h

theorem loadsOk_ps {m : Crypto.Baseline.Memory} {d path : Nat} (os : List Nat) : LoadsOk m d path (Ps os) := by
  intro x hx
  simp [loads, Ps, P] at hx

theorem loadsOk_cons_P {m : Crypto.Baseline.Memory} {d path : Nat} {o : Nat} {xs : List MEv} (h : LoadsOk m d path xs) :
    LoadsOk m d path (P o :: xs) := by
  intro x hx
  simp only [loads, List.filterMap_cons, P] at hx
  exact h x hx

theorem loadsOk_cons_R {m : Crypto.Baseline.Memory} {d path : Nat} {o a : Nat} {xs : List MEv} (ha : Rd m d path a)
    (h : LoadsOk m d path xs) : LoadsOk m d path (R o (BitVec.ofNat 64 a) :: xs) := by
  intro x hx
  simp only [loads, List.filterMap_cons, R, List.mem_cons] at hx
  rcases hx with e | e
  · exact ⟨a, e, ha⟩
  · exact h x e

theorem loadsOk_nil {m : Crypto.Baseline.Memory} {d path : Nat} : LoadsOk m d path [] := by
  intro x hx; simp [loads] at hx

theorem loadsOk_of_ps {m : Crypto.Baseline.Memory} {d path : Nat} {xs : List MEv} (h : ∃ os, xs = Ps os) :
    LoadsOk m d path xs := by
  obtain ⟨os, rfl⟩ := h
  exact loadsOk_ps os

theorem spLoop_ps : ∀ (n : Nat) (x6 x8 : BitVec 64), ∃ os, (spLoop n x6 x8).1 = Ps os
  | 0, x6, x8 => ⟨[], rfl⟩
  | n + 1, x6, x8 => by
    rw [spLoop]
    by_cases h1 : x6.toNat < 64
    · rw [if_pos h1]
      by_cases h2 : (shift64 1#64 .LSL x6.toNat).toNat ≤ x8.toNat
      · rw [if_pos h2]
        obtain ⟨os, e⟩ := spLoop_ps n (x6 + 2#64) (x8 - shift64 1#64 .LSL x6.toNat)
        refine ⟨[3144, 3148, 3152, 3156, 3160, 3164, 3168, 3172, 3176] ++ os, ?_⟩
        show Ps [3144, 3148, 3152, 3156, 3160, 3164, 3168, 3172, 3176] ++
          (spLoop n (x6 + 2#64) (x8 - shift64 1#64 .LSL x6.toNat)).1 = _
        rw [e]
        simp [Ps]
      · rw [if_neg h2]
        exact ⟨_, rfl⟩
    · rw [if_neg h1]
      exact ⟨_, rfl⟩

theorem spD_ps (d rem x1 x15 : BitVec 64) : ∃ os, (spD d rem x1 x15).1 = Ps os := by
  unfold spD
  split_ifs
  · exact ⟨[3236], rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem sp65_loads {m : Crypto.Baseline.Memory} {d path : Nat} (x8 x16 : BitVec 64) (l : Lp) :
    LoadsOk m d path (sp65 x8 x16 l).1 := by
  simp only [sp65]
  exact loadsOk_append (loadsOk_append (loadsOk_append (loadsOk_append (loadsOk_ps _)
    (loadsOk_of_ps (spLoop_ps _ _ _))) (loadsOk_ps _)) (loadsOk_of_ps (spD_ps _ _ _ _))) (loadsOk_ps _)

/-! ## Descriptor reads -/

section

variable {m : Crypto.Baseline.Memory} {d path : Nat} {rd : BitVec 64 → BitVec 64} {K : Kc}

theorem node_rd (w : W m d path rd K) {j : Nat} (hj : j < (descriptorAt m d).nodesCount) (c : Nat) (hc : c + 8 ≤ 72) :
    Rd m d path ((descriptorAt m d).nodeAddr j + c) := by
  obtain ⟨_, _, _, _, h3, _, h5, _⟩ := w.valid
  left
  unfold Descriptor.nodeAddr nodeStride
  simp only [descriptorAt, nodeStride, fieldStride] at *
  constructor
  · omega
  · have : 72 * j + 72 ≤ 72 * u64At m (d + 16) := by omega
    omega

theorem node_val (w : W m d path rd K) {j : Nat} (hj : j < (descriptorAt m d).nodesCount) (c : Nat) (hc : c + 8 ≤ 72) :
    rd (BitVec.ofNat 64 ((descriptorAt m d).nodeAddr j) + BitVec.ofNat 64 c) =
      BitVec.ofNat 64 (u64At m ((descriptorAt m d).nodeAddr j + c)) := by
  rw [bv_add]; exact w.rd _ (node_rd w hj c hc)

theorem node_addr (w : W m d path rd K) (j : Nat) :
    K.x9 + BitVec.ofNat 64 j * 72#64 = BitVec.ofNat 64 ((descriptorAt m d).nodeAddr j) := by
  rw [w.k9, bv_lin]; unfold Descriptor.nodeAddr nodeStride; simp only [descriptorAt]; congr 1; ring

theorem kind_eq (j : Nat) (D : Descriptor) : (nodeRec D j).kind = u64At D.mem (D.nodeAddr j) := rfl
theorem length_eq (j : Nat) (D : Descriptor) : (nodeRec D j).length = u64At D.mem (D.nodeAddr j + 8) := rfl
theorem element_eq (j : Nat) (D : Descriptor) : (nodeRec D j).element = u64At D.mem (D.nodeAddr j + 16) := rfl
theorem ssz_eq (j : Nat) (D : Descriptor) : (nodeRec D j).sszSize = u64At D.mem (D.nodeAddr j + 24) := rfl
theorem chunks_eq (j : Nat) (D : Descriptor) : (nodeRec D j).chunks = u64At D.mem (D.nodeAddr j + 56) := rfl

theorem step_rd (w : W m d path rd K) {k : Nat} (hk : k < pathCount m path) :
    Rd m d path (path + pathOffset m path + 8 * k) := by
  right; right; constructor <;> omega

theorem step_addr (w : W m d path rd K) (k : Nat) :
    K.x12 + (BitVec.ofNat 64 k <<< 3) = BitVec.ofNat 64 (path + pathOffset m path + 8 * k) := by
  rw [w.k12, bv_shl, bv_add]; congr 1; omega

theorem field_rd (w : W m d path rd K) {f : Nat} (hf : f < (descriptorAt m d).fieldsCount) :
    Rd m d path ((descriptorAt m d).fieldAddr f) := by
  obtain ⟨_, _, _, _, _, _, h5, _⟩ := w.valid
  left
  unfold Descriptor.fieldAddr fieldStride
  simp only [descriptorAt, nodeStride, fieldStride] at *
  constructor
  · omega
  · have : 32 * f + 32 ≤ 32 * u64At m (d + 32) := by omega
    omega

theorem field_rd' (w : W m d path rd K) {f : Nat} (hf : f < (descriptorAt m d).fieldsCount) (c : Nat)
    (hc : c + 8 ≤ 32) : Rd m d path ((descriptorAt m d).fieldAddr f + c) := by
  obtain ⟨_, _, _, _, _, _, h5, _⟩ := w.valid
  left
  unfold Descriptor.fieldAddr fieldStride
  simp only [descriptorAt, nodeStride, fieldStride] at *
  constructor
  · omega
  · have : 32 * f + 32 ≤ 32 * u64At m (d + 32) := by omega
    omega

theorem flags_eq (j : Nat) (D : Descriptor) : (fieldRec D j).flags = u64At D.mem (D.fieldAddr j + 24) := rfl

theorem field_addr (w : W m d path rd K) (e s : Nat) :
    K.x10 + ((BitVec.ofNat 64 e + BitVec.ofNat 64 s) <<< 5) =
      BitVec.ofNat 64 ((descriptorAt m d).fieldAddr (e + s)) := by
  rw [w.k10, bv_add, bv_shl, bv_add]; unfold Descriptor.fieldAddr fieldStride; simp only [descriptorAt]
  congr 1; ring

end

/-! ## The walk's turn in the model's terms -/

theorem step_pos (D : Descriptor) (st : GState) (s : Nat) (last : Bool) (hp : st.packed = false)
    (hk : ¬(nodeRec D st.node).kind ≤ kindBoolean) (hs : s ≠ stepLength) (hs2 : s ≠ stepActiveFields)
    (hsp : (nodeRec D st.node).chunks ≠ chunksSpine) :
    gindexStep D st s last =
      match gindexLeaf D st (nodeRec D st.node) s with
      | .error c => .fail c
      | .ok (leaf, next, pk) =>
        .next ⟨next, (nstep2 (treeDepth (nodeRec D st.node).chunks) leaf
            (nstep1 (isListKind (nodeRec D st.node).kind) st.index st.over)).1, pk,
          (nstep2 (treeDepth (nodeRec D st.node).chunks) leaf
            (nstep1 (isListKind (nodeRec D st.node).kind) st.index st.over)).2⟩ := by
  unfold gindexStep
  rw [if_neg (by rw [hp]; decide)]
  dsimp only
  generalize nodeRec D st.node = n at hk hsp ⊢
  rw [if_neg hk, if_neg hs, if_neg hs2]
  generalize gindexLeaf D st n s = r
  rcases r with c | ⟨leaf, next, pk⟩
  · rfl
  · simp only [nstep1, nstep2, hsp, if_false]
    by_cases h1 : isListKind n.kind = true <;> by_cases h2 : treeDepth n.chunks = 0 <;> simp [h1, h2]

theorem step_spine (D : Descriptor) (st : GState) (s : Nat) (last : Bool) (hp : st.packed = false)
    (hk : ¬(nodeRec D st.node).kind ≤ kindBoolean) (hs : s ≠ stepLength) (hs2 : s ≠ stepActiveFields)
    (hsp : (nodeRec D st.node).chunks = chunksSpine) :
    gindexStep D st s last =
      match gindexLeaf D st (nodeRec D st.node) s with
      | .error c => .fail c
      | .ok (leaf, next, pk) => .next (spineTurn st leaf next pk) := by
  unfold gindexStep
  rw [if_neg (by rw [hp]; decide)]
  dsimp only
  generalize nodeRec D st.node = n at hk hsp ⊢
  rw [if_neg hk, if_neg hs, if_neg hs2]
  generalize gindexLeaf D st n s = r
  rcases r with c | ⟨leaf, next, pk⟩
  · rfl
  · simp only [hsp, if_true]

theorem lenK_list (kind : Nat) (hk : kind < 2 ^ 64) : (lenK (BitVec.ofNat 64 kind)).2 = isListKind kind := by
  unfold lenK isListKind kindByteList kindBitList kindList
  by_cases h4 : kind = 4
  · subst h4; rfl
  by_cases h6 : kind = 6
  · subst h6; rfl
  have n4 : BitVec.ofNat 64 kind ≠ 4#64 := fun e => h4 ((bv_eq_iff _ 4 hk (by decide)).mp e)
  have n6 : BitVec.ofNat 64 kind ≠ 6#64 := fun e => h6 ((bv_eq_iff _ 6 hk (by decide)).mp e)
  simp only [n4, n6, if_false, h4, h6]
  by_cases h8 : kind = 8
  · subst h8; rfl
  have n8 : BitVec.ofNat 64 kind ≠ 8#64 := fun e => h8 ((bv_eq_iff _ 8 hk (by decide)).mp e)
  simp [n8, h8, h4, h6]

theorem t50_list (kind : Nat) (hk : kind < 2 ^ 64) : (t50 (BitVec.ofNat 64 kind)).2 = isListKind kind := by
  have := lenK_list kind hk
  unfold lenK at this; unfold t50
  by_cases h8 : BitVec.ofNat 64 kind = 8#64
  · have : kind = 8 := (bv_eq_iff _ 8 hk (by decide)).mp h8
    subst this; try rfl
  by_cases h4 : BitVec.ofNat 64 kind = 4#64
  · have : kind = 4 := (bv_eq_iff _ 4 hk (by decide)).mp h4
    subst this; try rfl
  have n6 : (BitVec.ofNat 64 kind = 6#64) ↔ kind = 6 := bv_eq_iff _ 6 hk (by decide)
  simp only [h8, h4, if_false] at this ⊢
  by_cases h6 : kind = 6
  · subst h6; rfl
  · have : BitVec.ofNat 64 kind ≠ 6#64 := fun e => h6 (n6.mp e)
    have k4 : kind ≠ 4 := fun e => h4 (by rw [e])
    have k8 : kind ≠ 8 := fun e => h8 (by rw [e])
    simp [isListKind, kindByteList, kindBitList, kindList, k4, k8, h6, this]

/-- `50:` to `53:` against the list shift and depth splice of the walk. -/
theorem tail_sim {x16 : BitVec 64} {l : Lp} {i : Nat} {o : Bool} {kind depth leaf : Nat}
    (hi : i < 2 ^ 64) (h : MRel l.x1 l.x15 i o) (hk : kind < 2 ^ 64) (hd : depth ≤ 64) (hl : leaf < 2 ^ 64) :
    ∃ x1' x15', (tail (BitVec.ofNat 64 kind) (BitVec.ofNat 64 depth) (BitVec.ofNat 64 leaf) x16 l).2 =
        .next ⟨x1', l.x3, x16, l.x14 + 1#64, x15'⟩ ∧
      MRel x1' x15' (nstep2 depth leaf (nstep1 (isListKind kind) i o)).1
        (nstep2 depth leaf (nstep1 (isListKind kind) i o)).2 ∧
      (nstep2 depth leaf (nstep1 (isListKind kind) i o)).1 < 2 ^ 64 := by
  refine ⟨_, _, rfl, ?_, ?_⟩
  · have h1 := rel_list l.x1 l.x15 i o hi h (isListKind kind)
    rw [← t50_list kind hk] at h1 ⊢
    have hi1 := nstep1_lt (t50 (BitVec.ofNat 64 kind)).2 i o hi
    have h2 := rel_depth _ _ _ _ _ hi1 h1 depth leaf hd hl rfl
    exact h2
  · exact nstep2_lt _ _ _ (nstep1_lt _ _ _ hi) hl

/-! ## Leaves -/

theorem leaf_field (D : Descriptor) (st : GState) (n : TypeNode) (s : Nat) (h9 : n.kind = kindContainer)
    (hsp : n.chunks ≠ chunksSpine) :
    gindexLeaf D st n s = if n.length ≤ s then .error Status.NO_SUCH_FIELD
      else .ok (s, (fieldRec D (n.element + s)).node, false) := by
  unfold gindexLeaf; rw [if_pos h9]
  by_cases hle : n.length ≤ s
  · rw [if_pos hle, if_pos hle]
  · rw [if_neg hle, if_neg hle]
    simp only [hsp, if_false]

theorem leaf_out (D : Descriptor) (st : GState) (n : TypeNode) (s : Nat) (h9 : n.kind ≠ kindContainer)
    (hsp : n.chunks ≠ chunksSpine) (h : n.length ≤ s) : gindexLeaf D st n s = .error Status.NO_SUCH_POSITION := by
  unfold gindexLeaf; rw [if_neg h9, if_pos ⟨hsp, h⟩]

theorem leaf_bytes (D : Descriptor) (st : GState) (n : TypeNode) (s : Nat) (h9 : n.kind ≠ kindContainer)
    (hsp : n.chunks ≠ chunksSpine) (h : ¬n.length ≤ s) (hb : n.kind = kindByteVector ∨ n.kind = kindByteList) :
    gindexLeaf D st n s = .ok (s / 32, st.node, true) := by
  unfold gindexLeaf; rw [if_neg h9, if_neg (fun hh => h hh.2), if_pos hb]

theorem leaf_bits (D : Descriptor) (st : GState) (n : TypeNode) (s : Nat) (h9 : n.kind ≠ kindContainer)
    (hsp : n.chunks ≠ chunksSpine) (h : ¬n.length ≤ s) (hb : ¬(n.kind = kindByteVector ∨ n.kind = kindByteList))
    (hc : n.kind = kindBitVector ∨ n.kind = kindBitList) :
    gindexLeaf D st n s = .ok (s / 256, st.node, true) := by
  unfold gindexLeaf; rw [if_neg h9, if_neg (fun hh => h hh.2), if_neg hb, if_pos hc]

theorem leaf_vec (D : Descriptor) (st : GState) (n : TypeNode) (s : Nat) (h9 : n.kind ≠ kindContainer)
    (hsp : n.chunks ≠ chunksSpine) (h : ¬n.length ≤ s) (hb : ¬(n.kind = kindByteVector ∨ n.kind = kindByteList))
    (hc : ¬(n.kind = kindBitVector ∨ n.kind = kindBitList)) :
    gindexLeaf D st n s = .ok (s * (if (nodeRec D n.element).kind ≤ kindBoolean then (nodeRec D n.element).sszSize
      else 32) / 32 % 2 ^ 64, n.element, false) := by
  unfold gindexLeaf; rw [if_neg h9, if_neg (fun hh => h hh.2), if_neg hb, if_neg hc]

/-- The kind of a node that stands for an EthLib type is 1 to 9. -/
theorem kind_range {D : Descriptor} {g j : Nat} {dd : EthLib.Serialization.Ssz.Desc} {n : TypeNode}
    (hd : D.desc g j = some dd) (hn : D.node? j = some n) : 1 ≤ n.kind ∧ n.kind ≤ 9 := by
  cases g with
  | zero => simp [Descriptor.desc] at hd
  | succ g =>
  rw [desc_succ D g j n hn] at hd
  by_contra hk
  have : n.kind ≠ kindUint ∧ n.kind ≠ kindBoolean ∧ n.kind ≠ kindByteVector ∧ n.kind ≠ kindByteList ∧
      n.kind ≠ kindBitVector ∧ n.kind ≠ kindBitList ∧ n.kind ≠ kindVector ∧ n.kind ≠ kindList ∧
      n.kind ≠ kindContainer := by
    simp only [kindUint, kindBoolean, kindByteVector, kindByteList, kindBitVector, kindBitList, kindVector,
      kindList, kindContainer]
    omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := this
  simp [a1, a2, a3, a4, a5, a6, a7, a8, a9] at hd

macro "lok" : tactic => `(tactic| repeat (first | with_reducible apply loadsOk_cons_P | with_reducible apply loadsOk_nil | with_reducible apply loadsOk_cons_R))

theorem valid_parts {D : Descriptor} {j : Nat} {n : TypeNode} (hv : D.NodeValid j) (hn : D.node? j = some n) :
    ((n.kind = kindVector ∨ n.kind = kindList) → j < n.element ∧ n.element < D.nodesCount) ∧
      (n.kind = kindContainer → n.element + n.length ≤ D.fieldsCount) := by
  obtain ⟨n', info, hn', _, _, _, _, _, _, _, hseq, hcont, _⟩ := hv
  rw [hn] at hn'; cases hn'
  exact ⟨hseq, fun h => (hcont h).1⟩

theorem tail_loads {m : Crypto.Baseline.Memory} {d path : Nat} (x5 x6 x8 x16 : BitVec 64) (l : Lp) :
    LoadsOk m d path (tail x5 x6 x8 x16 l).1 := by
  have a : ∃ os, (t50 x5).1 = Ps os := by unfold t50; split_ifs <;> exact ⟨_, rfl⟩
  have b : ∀ c y z, ∃ os, (t51 c y z).1 = Ps os := by
    intro c y z; unfold t51; split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨[], rfl⟩
  have c : ∀ y z, ∃ os, (t52 x6 x8 y z).1 = Ps os := by intro y z; unfold t52; split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨o1, e1⟩ := a
  obtain ⟨o2, e2⟩ := b (t50 x5).2 l.x1 l.x15
  obtain ⟨o3, e3⟩ := c (t51 (t50 x5).2 l.x1 l.x15).2.1 (t51 (t50 x5).2 l.x1 l.x15).2.2
  simp only [tail, e1, e2, e3]
  exact loadsOk_append (loadsOk_append (loadsOk_append (loadsOk_ps _) (loadsOk_ps _)) (loadsOk_ps _)) (loadsOk_ps _)

/-! ## A position step -/

section

variable {m : Crypto.Baseline.Memory} {d path : Nat} {rd : BitVec 64 → BitVec 64} {K : Kc}

theorem next_rel {D : Descriptor} {l : Lp} {st : GState} {k : Nat} (hl : LRel D l st k)
    {x1' x15' x3' x16 : BitVec 64} {next : Nat} {pk : Bool} {io : Nat × Bool}
    (hrel : MRel x1' x15' io.1 io.2) (hio : io.1 < 2 ^ 64) (h3 : x3' = if pk then 1#64 else 0#64)
    (h16 : pk = false → x16 = BitVec.ofNat 64 (D.nodeAddr next)) :
    LRel D ⟨x1', x3', x16, l.x14 + 1#64, x15'⟩ ⟨next, io.1, pk, io.2⟩ (k + 1) where
  x14 := by rw [hl.x14, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_add]
  x3 := h3
  x11 := h16
  rel := hrel
  idx := hio

theorem next_rel_st {D : Descriptor} {l : Lp} {st : GState} {k : Nat} (hl : LRel D l st k)
    {x1' x15' x3' x16 : BitVec 64} {st' : GState} (hrel : MRel x1' x15' st'.index st'.over)
    (hio : st'.index < 2 ^ 64) (h3 : x3' = if st'.packed then 1#64 else 0#64)
    (h16 : st'.packed = false → x16 = BitVec.ofNat 64 (D.nodeAddr st'.node)) :
    LRel D ⟨x1', x3', x16, l.x14 + 1#64, x15'⟩ st' (k + 1) where
  x14 := by rw [hl.x14, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_add]
  x3 := h3
  x11 := h16
  rel := hrel
  idx := hio

/-- A position step on a node with `chunks` = `SSZ_CHUNKS_SPINE`: the leaf goes on the spine. -/
theorem spine_sim (w : W m d path rd K) {st : GState} {n : TypeNode} (hp : st.packed = false)
    (hn : (descriptorAt m d).node? st.node = some n) (hsp : n.chunks = chunksSpine) (hk3 : 3 ≤ n.kind)
    (hk9 : n.kind ≤ 9) {l : Lp} {k : Nat} (hl : LRel (descriptorAt m d) l st k) {A : Nat} (hA : 1 ≤ A)
    (hrel : Rel st.index st.over A) {s : Nat} (hslt : s < 2 ^ 64) :
    LoadsOk m d path (spinePath K rd (BitVec.ofNat 64 s) (BitVec.ofNat 64 n.kind) l).1 ∧
      Corr (descriptorAt m d) k (spinePath K rd (BitVec.ofNat 64 s) (BitVec.ofNat 64 n.kind) l).2
        (match gindexLeaf (descriptorAt m d) st n s with
          | .error c => GOut.fail c
          | .ok (leaf, next, pk) => GOut.next (spineTurn st leaf next pk)) := by
  have hlt := node_lt hn
  have hv : (descriptorAt m d).NodeValid st.node := w.valid.2.2.2.2.2.2.2.2.1 _ hlt
  have hnr := nodeRec_eq hn
  have x11 := hl.x11 hp
  have x3z : l.x3 = 0#64 := by rw [hl.x3, hp]; rfl
  have a8 : l.x11 + 8#64 = BitVec.ofNat 64 ((descriptorAt m d).nodeAddr st.node + 8) := by rw [x11, bv_add]
  have a16 : l.x11 + 16#64 = BitVec.ofNat 64 ((descriptorAt m d).nodeAddr st.node + 16) := by rw [x11, bv_add]
  have v8 : rd (l.x11 + 8#64) = BitVec.ofNat 64 n.length := by
    rw [a8, w.rd _ (node_rd w hlt 8 (by decide)), ← hnr]; rfl
  have v16 : rd (l.x11 + 16#64) = BitVec.ofNat 64 n.element := by
    rw [a16, w.rd _ (node_rd w hlt 16 (by decide)), ← hnr]; rfl
  have hlen : n.length < 2 ^ 64 := by rw [← hnr]; exact len_lt _ _
  have hkind : n.kind < 2 ^ 64 := by omega
  have hxsl : (BitVec.ofNat 64 n.length).toNat ≤ (BitVec.ofNat 64 s).toNat ↔ n.length ≤ s := by
    rw [bv_toNat _ hlen, bv_toNat _ hslt]
  have lt64 : ∀ q : Nat, q ≤ s → q < 2 ^ 64 := fun q hq => by omega
  have keq : ∀ c : Nat, c < 2 ^ 64 → (BitVec.ofNat 64 n.kind = BitVec.ofNat 64 c ↔ n.kind = c) :=
    fun c hc => bv_eq_iff _ c hkind hc
  rcases Ssz.Proofs.Reference.GindexNodes.spine_shape hv hn hsp with ⟨k8, _⟩ | ⟨k6, _⟩ | k9
  · -- a progressive list
    have k8' : n.kind = 8 := k8
    have h9 : n.kind ≠ kindContainer := by rw [k8]; decide
    have hb : ¬(n.kind = kindByteVector ∨ n.kind = kindByteList) := by rw [k8]; decide
    have hc : ¬(n.kind = kindBitVector ∨ n.kind = kindBitList) := by rw [k8]; decide
    have hseq : n.kind = kindVector ∨ n.kind = kindList := Or.inr k8
    have hel := ((valid_parts hv hn).1 hseq).2
    rw [Ssz.Proofs.Reference.GindexTurn.leaf_seq_spine _ st n s h9 hsp hb hc]
    have ne9 : BitVec.ofNat 64 n.kind ≠ 9#64 := fun e => by
      have := (keq 9 (by decide)).mp e; omega
    have ne6 : BitVec.ofNat 64 n.kind ≠ 6#64 := fun e => by
      have := (keq 6 (by decide)).mp e; omega
    unfold spinePath
    rw [if_neg ne9, if_neg ne6]
    have en : vecEn K rd l = BitVec.ofNat 64 ((descriptorAt m d).nodeAddr n.element) := by
      unfold vecEn; rw [v16, node_addr w]
    have vk : rd (BitVec.ofNat 64 ((descriptorAt m d).nodeAddr n.element)) =
        BitVec.ofNat 64 (nodeRec (descriptorAt m d) n.element).kind :=
      w.rd _ (by simpa using node_rd w hel 0 (by decide))
    have ekl : (nodeRec (descriptorAt m d) n.element).kind < 2 ^ 64 := u64_lt _ _
    have vs : rd (BitVec.ofNat 64 ((descriptorAt m d).nodeAddr n.element) + 24#64) =
        BitVec.ofNat 64 (nodeRec (descriptorAt m d) n.element).sszSize := by
      rw [bv_add]; exact w.rd _ (node_rd w hel 24 (by decide))
    have esl : (nodeRec (descriptorAt m d) n.element).sszSize < 2 ^ 64 := u64_lt _ _
    have hsz : (spSz rd (vecEn K rd l)).2 = BitVec.ofNat 64
        (if (nodeRec (descriptorAt m d) n.element).kind ≤ kindBoolean then
          (nodeRec (descriptorAt m d) n.element).sszSize else 32) := by
      unfold spSz; rw [en, vk, bv_toNat _ ekl]
      by_cases b : (nodeRec (descriptorAt m d) n.element).kind ≤ 2
      · rw [if_pos b, if_pos (show _ ≤ kindBoolean from b)]; exact vs
      · rw [if_neg b, if_neg (show ¬_ ≤ kindBoolean from b)]
    have szl : (if (nodeRec (descriptorAt m d) n.element).kind ≤ kindBoolean then
        (nodeRec (descriptorAt m d) n.element).sszSize else 32) < 2 ^ 64 := by split <;> omega
    have hleaf : s * (if (nodeRec (descriptorAt m d) n.element).kind ≤ kindBoolean then
        (nodeRec (descriptorAt m d) n.element).sszSize else 32) / 32 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have h8 : packed (BitVec.ofNat 64 s) (spSz rd (vecEn K rd l)).2 = BitVec.ofNat 64
        (s * (if (nodeRec (descriptorAt m d) n.element).kind ≤ kindBoolean then
          (nodeRec (descriptorAt m d) n.element).sszSize else 32) / 32 % 2 ^ 64) := by
      rw [hsz]; exact packed_eq _ _ hslt szl
    obtain ⟨hrel', hio'⟩ := spVal_rel st A hA hrel hl.rel hl.idx _ n.element false hleaf h8
    refine ⟨?_, ?_⟩
    · simp only [pre]
      apply loadsOk_append (loadsOk_ps _)
      apply loadsOk_append (loadsOk_ps _)
      unfold spList
      simp only [pre]
      apply loadsOk_append _ (sp65_loads _ _ _)
      apply loadsOk_append _ (loadsOk_ps _)
      apply loadsOk_append
      · rw [a16, en]
        exact (loadsOk_cons_R (node_rd w hlt 16 (by decide)) (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_R (by simpa using node_rd w hel 0 (by decide)) (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_P loadsOk_nil)))))))
      · unfold spSz; rw [en, vk, bv_toNat _ ekl]
        split
        · rw [bv_add]; exact loadsOk_cons_R (node_rd w hel 24 (by decide)) loadsOk_nil
        · exact loadsOk_nil
    · simp only [pre, spList, sp65]
      refine next_rel_st hl ?_ hio' ?_ ?_
      · exact hrel'
      · rw [spineTurn_packed]; rw [x3z]; rfl
      · intro _
        rw [spineTurn_node, en]
  · -- a progressive bit list
    have k6' : n.kind = 6 := k6
    have h9 : n.kind ≠ kindContainer := by rw [k6]; decide
    have hb : ¬(n.kind = kindByteVector ∨ n.kind = kindByteList) := by rw [k6]; decide
    have hb' : n.kind = kindBitVector ∨ n.kind = kindBitList := Or.inr k6
    rw [Ssz.Proofs.Reference.GindexTurn.leaf_packed_spine _ st n s h9 hsp hb hb']
    have ne9 : BitVec.ofNat 64 n.kind ≠ 9#64 := fun e => by
      have := (keq 9 (by decide)).mp e; omega
    have e6 : BitVec.ofNat 64 n.kind = 6#64 := by rw [k6]; rfl
    unfold spinePath
    rw [if_neg ne9, if_pos e6]
    have lt256 : s / 256 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hslt
    have sh8 : BitVec.ofNat 64 s >>> 8 = BitVec.ofNat 64 (s / 256) := bv_shr s 8 hslt
    obtain ⟨hrel', hio'⟩ := spVal_rel st A hA hrel hl.rel hl.idx _ st.node true lt256 sh8
    refine ⟨?_, ?_⟩
    · simp only [pre]
      apply loadsOk_append (loadsOk_ps _)
      apply loadsOk_append (loadsOk_ps _)
      unfold spBits
      simp only [pre]
      exact loadsOk_append (loadsOk_ps _) (sp65_loads _ _ _)
    · simp only [pre, spBits, sp65]
      refine next_rel_st hl ?_ hio' ?_ ?_
      · exact hrel'
      · rw [spineTurn_packed]; rfl
      · intro h
        rw [spineTurn_packed] at h; cases h
  · -- a progressive container
    have ne6 : (BitVec.ofNat 64 n.kind = 9#64) := by rw [k9]; rfl
    unfold spinePath
    rw [if_pos ne6]
    have hfc := (valid_parts hv hn).2 k9
    rw [Ssz.Proofs.Reference.GindexTurn.leaf_container_spine _ st n s k9 hsp]
    by_cases out : n.length ≤ s
    · rw [if_pos out]
      unfold spCont
      rw [if_pos (by rw [v8]; exact hxsl.mpr out)]
      refine ⟨?_, ?_⟩
      · simp only [pre]
        apply loadsOk_append (loadsOk_ps _)
        rw [a8]
        exact loadsOk_cons_R (node_rd w hlt 8 (by decide)) (loadsOk_cons_P (loadsOk_cons_P loadsOk_nil))
      · exact ⟨by decide, by decide, by decide⟩
    · rw [if_neg out]
      have hf : n.element + s < (descriptorAt m d).fieldsCount := by omega
      unfold spCont
      rw [if_neg (by rw [v8]; exact fun h => out (hxsl.mp h))]
      have fa : K.x10 + ((rd (l.x11 + 16#64) + BitVec.ofNat 64 s) <<< 5) =
          BitVec.ofNat 64 ((descriptorAt m d).fieldAddr (n.element + s)) := by rw [v16, field_addr w]
      have fa24 : K.x10 + ((rd (l.x11 + 16#64) + BitVec.ofNat 64 s) <<< 5) + 24#64 =
          BitVec.ofNat 64 ((descriptorAt m d).fieldAddr (n.element + s) + 24) := by rw [fa, bv_add]
      have vf : rd (BitVec.ofNat 64 ((descriptorAt m d).fieldAddr (n.element + s))) =
          BitVec.ofNat 64 (fieldRec (descriptorAt m d) (n.element + s)).node := w.rd _ (field_rd w hf)
      have vfl : rd (BitVec.ofNat 64 ((descriptorAt m d).fieldAddr (n.element + s) + 24)) =
          BitVec.ofNat 64 (fieldRec (descriptorAt m d) (n.element + s)).flags :=
        w.rd _ (field_rd' w hf 24 (by decide))
      have hflt : (fieldRec (descriptorAt m d) (n.element + s)).flags < 2 ^ 64 := u64_lt _ _
      have hpos : (fieldRec (descriptorAt m d) (n.element + s)).flags >>> fieldPositionShift =
          (fieldRec (descriptorAt m d) (n.element + s)).flags / 2 ^ 8 := by
        rw [Nat.shiftRight_eq_div_pow]; rfl
      have hposlt : (fieldRec (descriptorAt m d) (n.element + s)).flags >>> fieldPositionShift < 2 ^ 64 := by
        rw [hpos]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hflt
      have h8 : rd (K.x10 + ((rd (l.x11 + 16#64) + BitVec.ofNat 64 s) <<< 5) + 24#64) >>> 8 =
          BitVec.ofNat 64 ((fieldRec (descriptorAt m d) (n.element + s)).flags >>> fieldPositionShift) := by
        rw [fa24, vfl, bv_shr _ 8 hflt, hpos]
      obtain ⟨hrel', hio'⟩ := spVal_rel st A hA hrel hl.rel hl.idx _ (fieldRec (descriptorAt m d) (n.element + s)).node
        false hposlt h8
      refine ⟨?_, ?_⟩
      · simp only [pre]
        apply loadsOk_append (loadsOk_ps _)
        apply loadsOk_append _ (sp65_loads _ _ _)
        rw [fa24, fa, a8, a16]
        exact loadsOk_cons_R (node_rd w hlt 8 (by decide)) (loadsOk_cons_P (loadsOk_cons_P
          (loadsOk_cons_R (node_rd w hlt 16 (by decide)) (loadsOk_cons_P (loadsOk_cons_P
            (loadsOk_cons_R (field_rd' w hf 24 (by decide)) (loadsOk_cons_P (loadsOk_cons_R (field_rd w hf)
              (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_P loadsOk_nil)))))))))))
      · simp only [pre, sp65]
        refine next_rel_st hl ?_ hio' ?_ ?_
        · exact hrel'
        · rw [spineTurn_packed]; rw [x3z]; rfl
        · intro _
          rw [spineTurn_node, fa, vf, node_addr w]

theorem pos_sim (w : W m d path rd K) {st : GState} {n : TypeNode} (hp : st.packed = false)
    (hn : (descriptorAt m d).node? st.node = some n) (hk3 : 3 ≤ n.kind) (hk9 : n.kind ≤ 9)
    {l : Lp} {k : Nat} (hl : LRel (descriptorAt m d) l st k) {A : Nat} (hA : 1 ≤ A)
    (hrel : Rel st.index st.over A) {s : Nat} (hs : s ≠ stepLength) (hs2 : s ≠ stepActiveFields)
    (hslt : s < 2 ^ 64) (last : Bool) :
    LoadsOk m d path (posPath K rd (BitVec.ofNat 64 s) (BitVec.ofNat 64 n.kind) l).1 ∧
      Corr (descriptorAt m d) k (posPath K rd (BitVec.ofNat 64 s) (BitVec.ofNat 64 n.kind) l).2
        (gindexStep (descriptorAt m d) st s last) := by
  have hlt := node_lt hn
  have hv : (descriptorAt m d).NodeValid st.node := w.valid.2.2.2.2.2.2.2.2.1 _ hlt
  have hnr := nodeRec_eq hn
  have x11 := hl.x11 hp
  have hkb : ¬n.kind ≤ kindBoolean := by simp only [kindBoolean]; omega
  have a56 : l.x11 + 56#64 = BitVec.ofNat 64 ((descriptorAt m d).nodeAddr st.node + 56) := by rw [x11, bv_add]
  have a8 : l.x11 + 8#64 = BitVec.ofNat 64 ((descriptorAt m d).nodeAddr st.node + 8) := by rw [x11, bv_add]
  have a16 : l.x11 + 16#64 = BitVec.ofNat 64 ((descriptorAt m d).nodeAddr st.node + 16) := by rw [x11, bv_add]
  have v56 : rd (l.x11 + 56#64) = BitVec.ofNat 64 n.chunks := by
    rw [a56, w.rd _ (node_rd w hlt 56 (by decide)), ← hnr]; rfl
  have v8 : rd (l.x11 + 8#64) = BitVec.ofNat 64 n.length := by
    rw [a8, w.rd _ (node_rd w hlt 8 (by decide)), ← hnr]; rfl
  have v16 : rd (l.x11 + 16#64) = BitVec.ofNat 64 n.element := by
    rw [a16, w.rd _ (node_rd w hlt 16 (by decide)), ← hnr]; rfl
  have hchunks : n.chunks < 2 ^ 64 := by rw [← hnr]; exact chunks_lt _ _
  have hlen : n.length < 2 ^ 64 := by rw [← hnr]; exact len_lt _ _
  have hkind : n.kind < 2 ^ 64 := by omega
  have hdle : treeDepth n.chunks ≤ 64 := by rw [← hnr]; exact Ssz.Proofs.Reference.GindexTurn.depth_le _ _
  have pre_ok : LoadsOk m d path [R 2720 (l.x11 + 56#64), P 2724, P 2728, P 2732, P 2736, P 2740, P 2744, P 2748,
      R 2752 (l.x11 + 8#64), P 2756, P 2760] := by
    rw [a56, a8]
    exact loadsOk_cons_R (node_rd w hlt 56 (by decide)) (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_P
      (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_R (node_rd w hlt 8 (by decide))
        (loadsOk_cons_P (loadsOk_cons_P loadsOk_nil))))))))))
  have x3z : l.x3 = 0#64 := by rw [hl.x3, hp]; rfl
  by_cases hsp : n.chunks = chunksSpine
  · rw [step_spine _ st s last hp (by rw [hnr]; exact hkb) hs hs2 (by rw [hnr]; exact hsp), hnr]
    have hc1 : (rd (l.x11 + 56#64)).toNat = 2 ^ 64 - 1 := by rw [v56, bv_toNat _ hchunks]; exact hsp
    unfold posPath
    rw [if_pos hc1]
    obtain ⟨lo, co⟩ := spine_sim w hp hn hsp hk3 hk9 hl hA hrel hslt
    have pre3 : LoadsOk m d path [R 2720 (l.x11 + 56#64), P 2724, P 2728] := by
      rw [a56]
      exact loadsOk_cons_R (node_rd w hlt 56 (by decide)) (loadsOk_cons_P (loadsOk_cons_P loadsOk_nil))
    exact ⟨loadsOk_append pre3 lo, co⟩
  rw [step_pos _ st s last hp (by rw [hnr]; exact hkb) hs hs2 (by rw [hnr]; exact hsp), hnr]
  unfold posPath
  rw [if_neg (by rw [v56, bv_toNat _ hchunks]; exact hsp)]
  simp only [v56, v8, dep_eq _ hchunks]
  have hls : (BitVec.ofNat 64 n.length).toNat ≤ (BitVec.ofNat 64 s).toNat ↔ n.length ≤ s := by
    rw [bv_toNat _ hlen, bv_toNat _ hslt]
  by_cases h9 : n.kind = kindContainer
  · rw [if_pos (by rw [h9]; rfl), leaf_field _ st n s h9 hsp]
    simp only [fieldPath, hls]
    by_cases out : n.length ≤ s
    · simp only [out, if_true]
      exact ⟨loadsOk_append pre_ok (loadsOk_ps _), by decide, by decide, by decide⟩
    simp only [out, if_false]
    have hfc := (valid_parts hv hn).2 h9
    have hf : n.element + s < (descriptorAt m d).fieldsCount := by omega
    have fa : K.x10 + ((rd (l.x11 + 16#64) + BitVec.ofNat 64 s) <<< 5) =
        BitVec.ofNat 64 ((descriptorAt m d).fieldAddr (n.element + s)) := by rw [v16, field_addr w]
    have vf : rd (BitVec.ofNat 64 ((descriptorAt m d).fieldAddr (n.element + s))) =
        BitVec.ofNat 64 (fieldRec (descriptorAt m d) (n.element + s)).node := w.rd _ (field_rd w hf)
    rw [fa, vf, node_addr w]
    obtain ⟨x1', x15', ht, hrel, hio⟩ := tail_sim (x16 := BitVec.ofNat 64 ((descriptorAt m d).nodeAddr
      (fieldRec (descriptorAt m d) (n.element + s)).node)) hl.idx hl.rel hkind hdle hslt
    refine ⟨?_, ?_⟩
    · simp only [pre]
      apply loadsOk_append pre_ok
      apply loadsOk_append
      · rw [a16]
        exact (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_R (node_rd w hlt 16 (by decide)) (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_R (field_rd w hf) (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_P loadsOk_nil))))))))))
      · exact tail_loads _ _ _ _ _
    · simp only [pre]
      rw [ht]
      exact next_rel hl hrel hio x3z (fun _ => rfl)
  rw [if_neg (by intro e; exact h9 ((bv_eq_iff _ 9 hkind (by decide)).mp e))]
  simp only [elemPath, hls]
  by_cases out : n.length ≤ s
  · rw [if_pos out, leaf_out _ st n s h9 hsp out]
    exact ⟨loadsOk_append pre_ok (loadsOk_ps _), by decide, by decide, by decide⟩
  rw [if_neg out]
  have ne9 : BitVec.ofNat 64 n.kind ≠ 9#64 := fun e => h9 ((bv_eq_iff _ 9 hkind (by decide)).mp e)
  have keq : ∀ c : Nat, c < 2 ^ 64 → (BitVec.ofNat 64 n.kind = BitVec.ofNat 64 c ↔ n.kind = c) :=
    fun c hc => bv_eq_iff _ c hkind hc
  have pk_rel : ∀ {x1' x15' : BitVec 64} {io : Nat × Bool}, MRel x1' x15' io.1 io.2 → io.1 < 2 ^ 64 →
      LRel (descriptorAt m d) ⟨x1', 1#64, l.x11, l.x14 + 1#64, x15'⟩ ⟨st.node, io.1, true, io.2⟩ (k + 1) :=
    fun hrel hio => next_rel hl hrel hio rfl (fun h => by cases h)
  have lt32 : s / 32 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hslt
  have lt256 : s / 256 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hslt
  have sh5 : BitVec.ofNat 64 s >>> 5 = BitVec.ofNat 64 (s / 32) := bv_shr s 5 hslt
  have sh8 : BitVec.ofNat 64 s >>> 8 = BitVec.ofNat 64 (s / 256) := bv_shr s 8 hslt
  by_cases hb : n.kind = kindByteVector ∨ n.kind = kindByteList
  · rw [leaf_bytes _ st n s h9 hsp out hb]
    obtain ⟨x1', x15', ht, hrel, hio⟩ := tail_sim (x16 := l.x11) (l := { l with x3 := 1#64 }) hl.idx hl.rel hkind
      hdle lt32
    rcases hb with e | e
    · rw [if_pos ((keq 3 (by decide)).mpr e)]
      refine ⟨loadsOk_append pre_ok (loadsOk_append (loadsOk_ps _) (tail_loads _ _ _ _ _)), ?_⟩
      simp only [pre, sh5]; rw [ht]; exact pk_rel hrel hio
    · rw [if_neg (by rw [keq 3 (by decide), e]; decide), if_pos ((keq 4 (by decide)).mpr e)]
      refine ⟨loadsOk_append pre_ok (loadsOk_append (loadsOk_ps _) (tail_loads _ _ _ _ _)), ?_⟩
      simp only [pre, sh5]; rw [ht]; exact pk_rel hrel hio
  have n3 : BitVec.ofNat 64 n.kind ≠ 3#64 := fun e => hb (Or.inl ((keq 3 (by decide)).mp e))
  have n4 : BitVec.ofNat 64 n.kind ≠ 4#64 := fun e => hb (Or.inr ((keq 4 (by decide)).mp e))
  rw [if_neg n3, if_neg n4]
  by_cases hc : n.kind = kindBitVector ∨ n.kind = kindBitList
  · rw [leaf_bits _ st n s h9 hsp out hb hc]
    obtain ⟨x1', x15', ht, hrel, hio⟩ := tail_sim (x16 := l.x11) (l := { l with x3 := 1#64 }) hl.idx hl.rel hkind
      hdle lt256
    rcases hc with e | e
    · rw [if_pos ((keq 5 (by decide)).mpr e)]
      refine ⟨loadsOk_append pre_ok (loadsOk_append (loadsOk_ps _) (tail_loads _ _ _ _ _)), ?_⟩
      simp only [pre, sh8]; rw [ht]; exact pk_rel hrel hio
    · rw [if_neg (by rw [keq 5 (by decide), e]; decide), if_pos ((keq 6 (by decide)).mpr e)]
      refine ⟨loadsOk_append pre_ok (loadsOk_append (loadsOk_ps _) (tail_loads _ _ _ _ _)), ?_⟩
      simp only [pre, sh8]; rw [ht]; exact pk_rel hrel hio
  have n5 : BitVec.ofNat 64 n.kind ≠ 5#64 := fun e => hc (Or.inl ((keq 5 (by decide)).mp e))
  have n6 : BitVec.ofNat 64 n.kind ≠ 6#64 := fun e => hc (Or.inr ((keq 6 (by decide)).mp e))
  rw [if_neg n5, if_neg n6, leaf_vec _ st n s h9 hsp out hb hc]
  -- a vector or a list
  have hseq : n.kind = kindVector ∨ n.kind = kindList := by
    simp only [kindByteVector, kindByteList, kindBitVector, kindBitList, kindVector, kindList,
      kindContainer] at hb hc h9 ⊢
    omega
  have hel := ((valid_parts hv hn).1 hseq).2
  have en : vecEn K rd l = BitVec.ofNat 64 ((descriptorAt m d).nodeAddr n.element) := by
    unfold vecEn; rw [v16, node_addr w]
  have vk : rd (BitVec.ofNat 64 ((descriptorAt m d).nodeAddr n.element)) =
      BitVec.ofNat 64 (nodeRec (descriptorAt m d) n.element).kind :=
    w.rd _ (by simpa using node_rd w hel 0 (by decide))
  have ekl : (nodeRec (descriptorAt m d) n.element).kind < 2 ^ 64 := u64_lt _ _
  have vs : rd (BitVec.ofNat 64 ((descriptorAt m d).nodeAddr n.element) + 24#64) =
      BitVec.ofNat 64 (nodeRec (descriptorAt m d) n.element).sszSize := by
    rw [bv_add]; exact w.rd _ (node_rd w hel 24 (by decide))
  have esl : (nodeRec (descriptorAt m d) n.element).sszSize < 2 ^ 64 := u64_lt _ _
  have hsz : (vecSz rd (vecEn K rd l)).2 = BitVec.ofNat 64
      (if (nodeRec (descriptorAt m d) n.element).kind ≤ kindBoolean then (nodeRec (descriptorAt m d) n.element).sszSize
        else 32) := by
    unfold vecSz; rw [en, vk, bv_toNat _ ekl]
    by_cases b : (nodeRec (descriptorAt m d) n.element).kind ≤ 2
    · rw [if_pos b, if_pos (show _ ≤ kindBoolean from b)]; exact vs
    · rw [if_neg b, if_neg (show ¬_ ≤ kindBoolean from b)]
  have szl : (if (nodeRec (descriptorAt m d) n.element).kind ≤ kindBoolean then
      (nodeRec (descriptorAt m d) n.element).sszSize else 32) < 2 ^ 64 := by split <;> omega
  have hleaf : s * (if (nodeRec (descriptorAt m d) n.element).kind ≤ kindBoolean then
      (nodeRec (descriptorAt m d) n.element).sszSize else 32) / 32 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  obtain ⟨x1', x15', ht, hrel, hio⟩ := tail_sim (x16 := vecEn K rd l) hl.idx hl.rel hkind hdle hleaf
  refine ⟨?_, ?_⟩
  · simp only [pre]
    apply loadsOk_append pre_ok
    apply loadsOk_append (loadsOk_ps _)
    unfold vecPath
    simp only [pre]
    apply loadsOk_append _ (tail_loads _ _ _ _ _)
    apply loadsOk_append _ (loadsOk_ps _)
    apply loadsOk_append
    · rw [a16, en]
      exact (loadsOk_cons_R (node_rd w hlt 16 (by decide)) (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_R (by simpa using node_rd w hel 0 (by decide)) (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_P loadsOk_nil)))))))
    · unfold vecSz; rw [en, vk, bv_toNat _ ekl]
      split
      · rw [bv_add]; exact loadsOk_cons_R (node_rd w hel 24 (by decide)) loadsOk_nil
      · exact loadsOk_nil
  · simp only [pre, vecPath]
    rw [hsz, packed_eq _ _ hslt szl, ht]
    rw [en]
    exact next_rel hl hrel hio x3z (fun _ => rfl)

end

end Ssz.ARM64.ssz_get_generalized_index
