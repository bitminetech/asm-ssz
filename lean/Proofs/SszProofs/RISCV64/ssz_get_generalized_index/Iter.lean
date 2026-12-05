import SszProofs.RISCV64.ssz_get_generalized_index.Tail

/-! One loop turn against `stepA` (and through `stepA_sim`, against `Reference.gindexStep`). -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (Placed imageSpan)

set_option maxHeartbeats 8000000

/-! ## `turn` case by case -/

section
variable (sh : Nat → Nat → Nat → Nat) (st : GState) (n : TypeNode) (L : Except Nat (Nat × Nat × Bool))
  (s : Nat) (last : Bool)

theorem turn_packed (h : st.packed = true) : turn sh st n L s last = .fail Status.NO_PARTS := by
  unfold turn; rw [if_pos h]

theorem turn_basic (h : st.packed = false) (hb : n.kind ≤ kindBoolean) :
    turn sh st n L s last = .fail Status.NO_PARTS := by
  unfold turn; rw [if_neg (by simp [h]), if_pos hb]

theorem turn_len (h : st.packed = false) (hb : ¬n.kind ≤ kindBoolean) (hs : s = stepLength) :
    turn sh st n L s last = if isListKind n.kind then
      (if !last then .fail Status.NO_PARTS_MIXIN
        else .stop { st with index := st.index * 2 % 2 ^ 64 + 1, over := st.over || decide (2 ^ 63 ≤ st.index) })
      else .fail Status.NO_MIXIN := by
  unfold turn; rw [if_neg (by simp [h]), if_neg hb, if_pos hs]

theorem turn_err (h : st.packed = false) (hb : ¬n.kind ≤ kindBoolean) (hs : s ≠ stepLength) {c : Nat}
    (hL : L = .error c) : turn sh st n L s last = .fail c := by
  unfold turn; rw [if_neg (by simp [h]), if_neg hb, if_neg hs, hL]

/-- The index and overflow flag after a position step. -/
def nextIdx (n : TypeNode) (leaf : Nat) : Nat × Bool :=
  let i1 := if isListKind n.kind then st.index * 2 % 2 ^ 64 else st.index
  let o1 := if isListKind n.kind then st.over || decide (2 ^ 63 ≤ st.index) else st.over
  let d := treeDepth n.chunks
  (if d = 0 then i1 else sh i1 d leaf, if d = 0 then o1 else o1 || decide (i1 >>> (64 - d) ≠ 0))

theorem turn_ok (h : st.packed = false) (hb : ¬n.kind ≤ kindBoolean) (hs : s ≠ stepLength) {leaf nxt : Nat}
    {pk : Bool} (hL : L = .ok (leaf, nxt, pk)) :
    turn sh st n L s last = .next ⟨nxt, (nextIdx sh st n leaf).1, pk, (nextIdx sh st n leaf).2⟩ := by
  unfold turn; rw [if_neg (by simp [h]), if_neg hb, if_neg hs, hL]
  unfold nextIdx
  by_cases hl : isListKind n.kind = true <;> by_cases hd : treeDepth n.chunks = 0 <;> simp [hl, hd]

end

/-! ## Leaves -/

theorem leaf_cont (D : Descriptor) (st : GState) (n : TypeNode) (s : Nat) (h9 : n.kind = 9) :
    gindexLeaf D st n s = if n.length ≤ s then .error Status.NO_SUCH_FIELD
      else .ok (s, (fieldRec D (n.element + s)).node, false) := by
  unfold gindexLeaf; rw [if_pos (show n.kind = kindContainer from h9)]

/-! ## One turn -/

/-- What one turn runs to, by its outcome. -/
def OutRun (P : Pub) (k : Nat) (st : GState) (c : Nat) : GOut → Prop
  | .fail code => RunB P 0x704 (headR P k st) 0x850 (regsOf [(10, BitVec.ofNat 64 code)]) c
  | .stop st' => RunB P 0x704 (headR P k st) 0x830
      (regsOf [(10, BitVec.ofNat 64 st'.index), (18, b2 st'.over), (0, 0)]) c ∧ st'.index < 2 ^ 64
  | .next st' => RunB P 0x704 (headR P k st) 0x704 (headR P (k + 1) st') c ∧
      st'.node < P.D.nodesCount ∧ st'.index < 2 ^ 64

def turnBound : Nat := 4 * 64 + 80

theorem shiftA_lt (i d leaf : Nat) (hl : leaf < 2 ^ 64) : shiftA i d leaf < 2 ^ 64 :=
  Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) hl

/-- The tail of a position step from `50:`. -/
theorem tail {P : Pub} (k : Nat) (st : GState) (hk : k + 1 < 2 ^ 64) (hx : st.index < 2 ^ 64) (pk : Bool)
    (leaf nxt : Nat) (hl : leaf < 2 ^ 64) :
    RunB P 0x7ee (view50 P k st pk leaf nxt) 0x704
      (headR P (k + 1) ⟨nxt, (nextIdx shiftA st (nodeRec P.D st.node) leaf).1, pk,
        (nextIdx shiftA st (nodeRec P.D st.node) leaf).2⟩) 20 := by
  have hd : bitlen (chunksOf P st - 1) ≤ 64 := by
    rw [← treeDepth_bitlen]; exact Ssz.Proofs.Reference.GindexTurn.depth_le P.D st.node
  have i1l : (if isListKind (kindOf P st) then st.index * 2 % 2 ^ 64 else st.index) < 2 ^ 64 := by
    split
    · exact Nat.mod_lt _ (by decide)
    · exact hx
  have h := ((list_part P k st pk leaf nxt hx).trans (depth_part P k st pk leaf nxt _ _ i1l hl hd)).trans
    (end_part P k st pk leaf nxt _ _ hk)
  unfold nextIdx
  rw [treeDepth_bitlen]
  exact h

theorem nextIdx_lt (st : GState) (n : TypeNode) (leaf : Nat) (hx : st.index < 2 ^ 64) (hl : leaf < 2 ^ 64) :
    (nextIdx shiftA st n leaf).1 < 2 ^ 64 := by
  unfold nextIdx
  simp only
  split
  · split
    · exact Nat.mod_lt _ (by decide)
    · exact hx
  · exact shiftA_lt _ _ _ hl

theorem next_out {P : Pub} (k : Nat) (st : GState) (hk1 : k + 1 < 2 ^ 64) (hx : st.index < 2 ^ 64) (pk : Bool)
    (leaf nxt : Nat) (hl : leaf < 2 ^ 64) (hn : nxt < P.D.nodesCount) {c : Nat}
    (R : RunB P 0x704 (headR P k st) 0x7ee (view50 P k st pk leaf nxt) c) (hc : c + 20 ≤ turnBound) :
    OutRun P k st turnBound
      (.next ⟨nxt, (nextIdx shiftA st (nodeRec P.D st.node) leaf).1, pk, (nextIdx shiftA st (nodeRec P.D st.node) leaf).2⟩) :=
  ⟨(R.trans (tail k st hk1 hx pk leaf nxt hl)).mono hc, hn, nextIdx_lt st _ leaf hx hl⟩

theorem iter {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hk : k < P.cnt) (hi : st.node < P.D.nodesCount)
    (hx : st.index < 2 ^ 64) (last : Bool) (hl : last = true ↔ k + 1 = P.cnt) :
    OutRun P k st turnBound (stepA P.D st (stepAt P k) last) := by
  have cF : P.cnt < 2 ^ 64 := by have := hg.p0F; omega
  have k1 : k + 1 < 2 ^ 64 := by omega
  have NO := hg.nodes _ hi
  have sl := stepAt_lt P k
  unfold stepA
  by_cases hp : st.packed = true
  · rw [turn_packed _ _ _ _ _ _ hp]
    exact (packed_exit hg k st hk hp).mono (by unfold turnBound; omega)
  have hp' : st.packed = false := by simpa using hp
  by_cases hb : (nodeRec P.D st.node).kind ≤ kindBoolean
  · rw [turn_basic _ _ _ _ _ _ hp' hb]
    exact (basic_exit hg k st hk hp' hi hb).mono (by unfold turnBound; omega)
  have KS := kind_seg hg k st hk hp' hi hb
  by_cases hs : stepAt P k = stepLength
  · rw [turn_len _ _ _ _ _ _ hp' hb hs]
    have pre := KS.trans (len_pre P k st hs)
    by_cases hli : isListKind (nodeRec P.D st.node).kind = true
    · rw [if_pos hli]
      have L2 := pre.trans (len_list P k st hli)
      cases last
      · have hn : k + 1 ≠ P.cnt := fun h => by have := hl.mpr h; cases this
        rw [if_pos (by decide)]
        exact (L2.trans (len_notlast P k st k1 cF hn)).mono (by unfold turnBound; omega)
      · rw [if_neg (by decide)]
        exact ⟨(L2.trans (len_last P k st k1 cF hx (hl.mp rfl))).mono (by unfold turnBound; omega),
          by show st.index * 2 % 2 ^ 64 + 1 < 2 ^ 64; omega⟩
    · rw [if_neg hli]
      have hn : isListKind (kindOf P st) = false := Bool.eq_false_of_not_eq_true hli
      exact (pre.trans (len_nomix P k st hn)).mono (by unfold turnBound; omega)
  have PS := KS.trans (pos_seg hg k st hi hs)
  by_cases h9 : (nodeRec P.D st.node).kind = 9
  · have lc := leaf_cont P.D st (nodeRec P.D st.node) (stepAt P k) h9
    by_cases hle : (nodeRec P.D st.node).length ≤ stepAt P k
    · rw [if_pos hle] at lc
      rw [turn_err _ _ _ _ _ _ hp' hb hs lc]
      exact (PS.trans (cont_fail P k st h9 hle)).mono (by unfold turnBound; omega)
    · rw [if_neg hle] at lc
      rw [turn_ok _ _ _ _ _ _ hp' hb hs lc]
      exact next_out k st k1 hx false (stepAt P k) _ sl ((NO.cont h9).2 _ (by omega))
        (PS.trans (cont_ok hg k st hi h9 (by omega))) (by unfold turnBound; omega)
  have h9' : (nodeRec P.D st.node).kind ≠ kindContainer := h9
  by_cases hle : (nodeRec P.D st.node).length ≤ stepAt P k
  · have lc : gindexLeaf P.D st (nodeRec P.D st.node) (stepAt P k) = .error Status.NO_SUCH_POSITION := by
      unfold gindexLeaf; rw [if_neg h9', if_pos hle]
    rw [turn_err _ _ _ _ _ _ hp' hb hs lc]
    exact (PS.trans (pos_fail P k st h9 hle)).mono (by unfold turnBound; omega)
  have PI := PS.trans (pos_in P k st h9 (by omega))
  by_cases hby : (nodeRec P.D st.node).kind = kindByteVector ∨ (nodeRec P.D st.node).kind = kindByteList
  · have lc := Ssz.Proofs.Reference.GindexTurn.leaf_packed P.D st (nodeRec P.D st.node) (stepAt P k) 32 h9'
      (Or.inl ⟨hby, rfl⟩)
    rw [if_neg hle] at lc
    rw [turn_ok _ _ _ _ _ _ hp' hb hs lc]
    exact next_out k st k1 hx true (stepAt P k / 32) st.node (by omega) hi
      ((PI.trans (to_bytes P k st hby)).trans (bytes_leaf P k st)) (by unfold turnBound; omega)
  have T22 := PI.trans (to_22 P k st (fun h => hby (Or.inl h)) (fun h => hby (Or.inr h)))
  by_cases hbi : (nodeRec P.D st.node).kind = kindBitVector ∨ (nodeRec P.D st.node).kind = kindBitList
  · have lc := Ssz.Proofs.Reference.GindexTurn.leaf_packed P.D st (nodeRec P.D st.node) (stepAt P k) 256 h9'
      (Or.inr ⟨hby, hbi, rfl⟩)
    rw [if_neg hle] at lc
    rw [turn_ok _ _ _ _ _ _ hp' hb hs lc]
    exact next_out k st k1 hx true (stepAt P k / 256) st.node (by omega) hi
      ((T22.trans (to_bits P k st hbi)).trans (bits_leaf P k st)) (by unfold turnBound; omega)
  have lc := Ssz.Proofs.Reference.GindexTurn.leaf_seq P.D st (nodeRec P.D st.node) (stepAt P k) h9' hby hbi
  rw [if_neg hle] at lc
  rw [turn_ok _ _ _ _ _ _ hp' hb hs lc]
  have k78 : (nodeRec P.D st.node).kind = kindVector ∨ (nodeRec P.D st.node).kind = kindList := by
    have := NO.kind
    simp only [kindByteVector, kindByteList, kindBitVector, kindBitList, kindVector, kindList, kindBoolean,
      not_or] at hby hbi hb ⊢
    omega
  have he := NO.seq k78
  exact ⟨(((((T22.trans (to_24 P k st (fun h => hbi (Or.inl h)) (fun h => hbi (Or.inr h)))).trans
      (seq_a hg k st hi)).trans (seq_b hg k st he)).trans (seq_c P k st)).trans
      (tail k st k1 hx false _ _ (Nat.mod_lt _ (by decide)))).mono (by unfold turnBound; omega),
    he, nextIdx_lt st (nodeRec P.D st.node) _ hx (Nat.mod_lt _ (by decide))⟩

end Ssz.RISCV64.GG
