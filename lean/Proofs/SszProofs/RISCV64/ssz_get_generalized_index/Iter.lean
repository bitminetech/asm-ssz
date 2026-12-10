import SszProofs.RISCV64.ssz_get_generalized_index.Tail
import SszProofs.RISCV64.ssz_get_generalized_index.Place

/-! One loop turn against `stepA` (and through `stepA_sim`, against `Reference.gindexStep`). -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (Placed imageSpan)

set_option maxHeartbeats 16000000

/-! ## `turn` case by case -/

section
variable (sh : Nat → Nat → Nat → Nat) (sp : GState → Nat → Nat → Bool → GState) (st : GState) (n : TypeNode)
  (L : Except Nat (Nat × Nat × Bool)) (s : Nat) (last : Bool)

theorem turn_packed (h : st.packed = true) : turn sh sp st n L s last = .fail Status.NO_PARTS := by
  unfold turn; rw [if_pos h]

theorem turn_basic (h : st.packed = false) (hb : n.kind ≤ kindBoolean) :
    turn sh sp st n L s last = .fail Status.NO_PARTS := by
  unfold turn; rw [if_neg (by simp [h]), if_pos hb]

theorem turn_len (h : st.packed = false) (hb : ¬n.kind ≤ kindBoolean) (hs : s = stepLength) :
    turn sh sp st n L s last = if isListKind n.kind then
      (if !last then .fail Status.NO_PARTS_MIXIN
        else .stop { st with index := st.index * 2 % 2 ^ 64 + 1, over := st.over || decide (2 ^ 63 ≤ st.index) })
      else .fail Status.NO_MIXIN := by
  unfold turn; rw [if_neg (by simp [h]), if_neg hb, if_pos hs]

theorem turn_act (h : st.packed = false) (hb : ¬n.kind ≤ kindBoolean) (hs : s ≠ stepLength)
    (ha : s = stepActiveFields) :
    turn sh sp st n L s last = if n.kind = kindContainer ∧ n.chunks = chunksSpine then
      (if !last then .fail Status.NO_PARTS_MIXIN
        else .stop { st with index := st.index * 2 % 2 ^ 64 + 1, over := st.over || decide (2 ^ 63 ≤ st.index) })
      else .fail Status.NO_MIXIN := by
  unfold turn; rw [if_neg (by simp [h]), if_neg hb, if_neg hs, if_pos ha]

theorem turn_err (h : st.packed = false) (hb : ¬n.kind ≤ kindBoolean) (hs : s ≠ stepLength)
    (ha : s ≠ stepActiveFields) {c : Nat} (hL : L = .error c) : turn sh sp st n L s last = .fail c := by
  unfold turn; rw [if_neg (by simp [h]), if_neg hb, if_neg hs, if_neg ha, hL]

/-- The index and overflow flag after a position step on a node that is not progressive. -/
def nextIdx (n : TypeNode) (leaf : Nat) : Nat × Bool :=
  let i1 := if isListKind n.kind then st.index * 2 % 2 ^ 64 else st.index
  let o1 := if isListKind n.kind then st.over || decide (2 ^ 63 ≤ st.index) else st.over
  let d := treeDepth n.chunks
  (if d = 0 then i1 else sh i1 d leaf, if d = 0 then o1 else o1 || decide (i1 >>> (64 - d) ≠ 0))

theorem turn_ok (h : st.packed = false) (hb : ¬n.kind ≤ kindBoolean) (hs : s ≠ stepLength)
    (ha : s ≠ stepActiveFields) {leaf nxt : Nat} {pk : Bool} (hL : L = .ok (leaf, nxt, pk))
    (hsp : n.chunks ≠ chunksSpine) :
    turn sh sp st n L s last = .next ⟨nxt, (nextIdx sh st n leaf).1, pk, (nextIdx sh st n leaf).2⟩ := by
  unfold turn
  rw [if_neg (by simp [h]), if_neg hb, if_neg hs, if_neg ha]
  subst hL
  unfold nextIdx
  by_cases hl : isListKind n.kind = true <;> by_cases hd : treeDepth n.chunks = 0 <;> simp [hsp, hl, hd]

theorem turn_ok_sp (h : st.packed = false) (hb : ¬n.kind ≤ kindBoolean) (hs : s ≠ stepLength)
    (ha : s ≠ stepActiveFields) {leaf nxt : Nat} {pk : Bool} (hL : L = .ok (leaf, nxt, pk))
    (hsp : n.chunks = chunksSpine) :
    turn sh sp st n L s last = .next (sp st leaf nxt pk) := by
  unfold turn
  rw [if_neg (by simp [h]), if_neg hb, if_neg hs, if_neg ha]
  subst hL
  simp [hsp]

end

/-! ## Leaves -/

theorem leaf_cont (D : Descriptor) (st : GState) (n : TypeNode) (s : Nat) (h9 : n.kind = 9) :
    gindexLeaf D st n s = if n.length ≤ s then .error Status.NO_SUCH_FIELD
      else .ok (if n.chunks = chunksSpine then (fieldRec D (n.element + s)).flags >>> fieldPositionShift else s,
        (fieldRec D (n.element + s)).node, false) := by
  unfold gindexLeaf; rw [if_pos (show n.kind = kindContainer from h9)]

theorem leaf_spine_bit (D : Descriptor) (st : GState) (n : TypeNode) (s : Nat) (hk : n.kind = kindBitList)
    (hsp : n.chunks = chunksSpine) : gindexLeaf D st n s = .ok (s / 256, st.node, true) := by
  have e1 : ¬ n.kind = kindContainer := by rw [hk]; decide
  have e2 : ¬ (n.chunks ≠ chunksSpine ∧ n.length ≤ s) := fun h => h.1 hsp
  have e3 : ¬ (n.kind = kindByteVector ∨ n.kind = kindByteList) := by rw [hk]; decide
  unfold gindexLeaf
  rw [if_neg e1, if_neg e2, if_neg e3, if_pos (Or.inr hk)]

theorem leaf_spine_seq (D : Descriptor) (st : GState) (n : TypeNode) (s : Nat) (h9 : n.kind ≠ kindContainer)
    (hsp : n.chunks = chunksSpine) (hb : ¬(n.kind = kindByteVector ∨ n.kind = kindByteList))
    (hb' : ¬(n.kind = kindBitVector ∨ n.kind = kindBitList)) :
    gindexLeaf D st n s = .ok (s * (if (nodeRec D n.element).kind ≤ kindBoolean then (nodeRec D n.element).sszSize else 32)
      / 32 % 2 ^ 64, n.element, false) := by
  have e2 : ¬ (n.chunks ≠ chunksSpine ∧ n.length ≤ s) := fun h => h.1 hsp
  unfold gindexLeaf
  rw [if_neg h9, if_neg e2, if_neg hb, if_neg hb']

theorem leaf_shift (f : TypeField) : f.flags >>> fieldPositionShift = f.flags / 256 := by
  rw [Nat.shiftRight_eq_div_pow]; rfl

/-! ## One turn -/

/-- What one turn runs to, by its outcome. -/
def OutRun (P : Pub) (k : Nat) (st : GState) (c : Nat) : GOut → Prop
  | .fail code => RunB P 0x8d4 (headR P k st) 0xaf0 (regsOf [(10, BitVec.ofNat 64 code)]) c
  | .stop st' => RunB P 0x8d4 (headR P k st) 0xad0
      (regsOf [(10, BitVec.ofNat 64 st'.index), (18, b2 st'.over), (0, 0)]) c ∧ st'.index < 2 ^ 64
  | .next st' => RunB P 0x8d4 (headR P k st) 0x8d4 (headR P (k + 1) st') c ∧
      st'.node < P.D.nodesCount ∧ st'.index < 2 ^ 64

def turnBound : Nat := 1500

theorem shiftA_lt (i d leaf : Nat) (hl : leaf < 2 ^ 64) : shiftA i d leaf < 2 ^ 64 :=
  Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) hl

/-- The tail of a position step from `50:` on a node that is not progressive. -/
theorem tail {P : Pub} (k : Nat) (st : GState) (hk : k + 1 < 2 ^ 64) (hx : st.index < 2 ^ 64) (pk : Bool)
    (leaf nxt : Nat) (hl : leaf < 2 ^ 64) :
    RunB P 0x9dc (view50 P k st pk leaf nxt (dN P st)) 0x8d4
      (headR P (k + 1) ⟨nxt, (nextIdx shiftA st (nodeRec P.D st.node) leaf).1, pk,
        (nextIdx shiftA st (nodeRec P.D st.node) leaf).2⟩) 22 := by
  have hd : bitlen (chunksOf P st - 1) ≤ 64 := by
    rw [← treeDepth_bitlen]; exact Ssz.Proofs.Reference.GindexTurn.depth_le P.D st.node
  have i1l : (if isListKind (kindOf P st) then st.index * 2 % 2 ^ 64 else st.index) < 2 ^ 64 := by
    split
    · exact Nat.mod_lt _ (by decide)
    · exact hx
  have h := ((ns_check P k st pk leaf nxt hd).trans (list_part P k st pk leaf nxt hx)).trans
    ((depth_part P k st pk leaf nxt _ _ i1l hl hd).trans (end_part P k st pk leaf nxt _ _ hk))
  unfold nextIdx
  rw [treeDepth_bitlen]
  exact h.mono (by omega)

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
    (R : RunB P 0x8d4 (headR P k st) 0x9dc (view50 P k st pk leaf nxt (dN P st)) c) (hc : c + 22 ≤ turnBound) :
    OutRun P k st turnBound
      (.next ⟨nxt, (nextIdx shiftA st (nodeRec P.D st.node) leaf).1, pk, (nextIdx shiftA st (nodeRec P.D st.node) leaf).2⟩) :=
  ⟨(R.trans (tail k st hk1 hx pk leaf nxt hl)).mono hc, hn, nextIdx_lt st _ leaf hx hl⟩

/-- A position step on a progressive node ends in the spine placement. -/
theorem next_out_sp {P : Pub} (k : Nat) (st : GState) (hk1 : k + 1 < 2 ^ 64) (hx : st.index < 2 ^ 64) (pk : Bool)
    (leaf nxt : Nat) (hl : leaf < 2 ^ 64) (hn : nxt < P.D.nodesCount) {c : Nat}
    (R : RunB P 0x8d4 (headR P k st) 0xa60 (view62 P k st pk leaf nxt) c) (hc : c + placeBound ≤ turnBound) :
    OutRun P k st turnBound (.next (spineA st leaf nxt pk)) :=
  ⟨(R.trans (place P k st pk leaf nxt hx hl hk1)).mono hc, hn, Nat.mod_lt _ (by decide)⟩

theorem iter {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hk : k < P.cnt) (hi : st.node < P.D.nodesCount)
    (hx : st.index < 2 ^ 64) (last : Bool) (hl : last = true ↔ k + 1 = P.cnt) :
    OutRun P k st turnBound (stepA P.D st (stepAt P k) last) := by
  have cF : P.cnt < 2 ^ 64 := by have := hg.p0F; omega
  have k1 : k + 1 < 2 ^ 64 := by omega
  have NO := hg.nodes _ hi
  have sl := stepAt_lt P k
  unfold stepA
  by_cases hp : st.packed = true
  · rw [turn_packed _ _ _ _ _ _ _ hp]
    exact (packed_exit hg k st hk hp).mono (by unfold turnBound; omega)
  have hp' : st.packed = false := by simpa using hp
  by_cases hb : (nodeRec P.D st.node).kind ≤ kindBoolean
  · rw [turn_basic _ _ _ _ _ _ _ hp' hb]
    exact (basic_exit hg k st hk hp' hi hb).mono (by unfold turnBound; omega)
  have KS := kind_seg hg k st hk hp' hi hb
  by_cases hs : stepAt P k = stepLength
  · rw [turn_len _ _ _ _ _ _ _ hp' hb hs]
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
      exact (pre.trans (len_nomix P k st (by show isListKind (nodeRec P.D st.node).kind = false; simpa using hli))).mono (by unfold turnBound; omega)
  by_cases hs2 : stepAt P k = stepActiveFields
  · rw [turn_act _ _ _ _ _ _ _ hp' hb hs hs2]
    have pre := KS.trans (act_pre P k st hs2)
    by_cases hc : kindOf P st = 9 ∧ chunksOf P st = chunksSpine
    · rw [if_pos (show (nodeRec P.D st.node).kind = kindContainer ∧ (nodeRec P.D st.node).chunks = chunksSpine from hc)]
      have L2 := pre.trans (act_ok hg k st hi hc.1 hc.2)
      cases last
      · have hn : k + 1 ≠ P.cnt := fun h => by have := hl.mpr h; cases this
        rw [if_pos (by decide)]
        exact (L2.trans (len_notlast P k st k1 cF hn)).mono (by unfold turnBound; omega)
      · rw [if_neg (by decide)]
        exact ⟨(L2.trans (len_last P k st k1 cF hx (hl.mp rfl))).mono (by unfold turnBound; omega),
          by show st.index * 2 % 2 ^ 64 + 1 < 2 ^ 64; omega⟩
    · rw [if_neg (show ¬((nodeRec P.D st.node).kind = kindContainer ∧ (nodeRec P.D st.node).chunks = chunksSpine) from hc)]
      by_cases h9 : kindOf P st = 9
      · have hc' : chunksOf P st ≠ chunksSpine := fun h => hc ⟨h9, h⟩
        exact (pre.trans (act_no_spine hg k st hi h9 hc')).mono (by unfold turnBound; omega)
      · exact (pre.trans (act_bad_kind P k st h9)).mono (by unfold turnBound; omega)
  by_cases hsp : chunksOf P st = chunksSpine
  · -- a progressive node
    have hsp' : (nodeRec P.D st.node).chunks = chunksSpine := hsp
    have PS := KS.trans (pos_spine hg k st hi hs hs2 hsp)
    by_cases h9 : (nodeRec P.D st.node).kind = 9
    · have lc := leaf_cont P.D st (nodeRec P.D st.node) (stepAt P k) h9
      by_cases hle : (nodeRec P.D st.node).length ≤ stepAt P k
      · rw [if_pos hle] at lc
        rw [turn_err _ _ _ _ _ _ _ hp' hb hs hs2 lc]
        exact (PS.trans (spine_cont_fail hg k st hi h9 hle)).mono (by unfold turnBound; omega)
      · rw [if_neg hle, if_pos hsp', leaf_shift] at lc
        rw [turn_ok_sp _ _ _ _ _ _ _ hp' hb hs hs2 lc hsp']
        exact next_out_sp k st k1 hx false _ _
          (lt_of_le_of_lt (Nat.div_le_self _ _) (flags_lt P _)) ((NO.cont h9).2 _ (by omega))
          (PS.trans (spine_cont_ok hg k st hi h9 (by omega))) (by unfold turnBound placeBound; omega)
    · have h9' : (nodeRec P.D st.node).kind ≠ kindContainer := h9
      have PN := PS.trans (spine_not9 hg k st hi h9)
      by_cases h6 : (nodeRec P.D st.node).kind = 6
      · have lc := leaf_spine_bit P.D st (nodeRec P.D st.node) (stepAt P k) h6 hsp'
        rw [turn_ok_sp _ _ _ _ _ _ _ hp' hb hs hs2 lc hsp']
        exact next_out_sp k st k1 hx true _ _ (by have := Nat.div_le_self (stepAt P k) 256; omega) hi
          (PN.trans (spine_bit P k st (chunksOf P st) h6)) (by unfold turnBound placeBound; omega)
      · have NS := NO.spine hsp'
        have k8 : (nodeRec P.D st.node).kind = kindList := by
          rcases NS with h | h | h
          · exact h
          · exact absurd h h6
          · exact absurd h h9
        have hby : ¬((nodeRec P.D st.node).kind = kindByteVector ∨ (nodeRec P.D st.node).kind = kindByteList) := by
          rw [k8]; decide
        have hbi : ¬((nodeRec P.D st.node).kind = kindBitVector ∨ (nodeRec P.D st.node).kind = kindBitList) := by
          rw [k8]; decide
        have lc := leaf_spine_seq P.D st (nodeRec P.D st.node) (stepAt P k) h9' hsp' hby hbi
        rw [turn_ok_sp _ _ _ _ _ _ _ hp' hb hs hs2 lc hsp']
        have he := NO.seq (Or.inr k8)
        exact next_out_sp k st k1 hx false _ _ (Nat.mod_lt _ (by decide)) he
          (PS.trans (spine_list hg k st hi he hsp h9 h6)) (by unfold turnBound placeBound; omega)
  -- a node that is not progressive
  have hns : chunksOf P st ≠ chunksSpine := hsp
  have hns' : (nodeRec P.D st.node).chunks ≠ chunksSpine := hsp
  have PS := KS.trans (pos_seg hg k st hi hs hs2 hns)
  by_cases h9 : (nodeRec P.D st.node).kind = 9
  · have lc := leaf_cont P.D st (nodeRec P.D st.node) (stepAt P k) h9
    by_cases hle : (nodeRec P.D st.node).length ≤ stepAt P k
    · rw [if_pos hle] at lc
      rw [turn_err _ _ _ _ _ _ _ hp' hb hs hs2 lc]
      exact (PS.trans (cont_fail P k st h9 hle)).mono (by unfold turnBound; omega)
    · rw [if_neg hle, if_neg hns'] at lc
      rw [turn_ok _ _ _ _ _ _ _ hp' hb hs hs2 lc hns']
      exact next_out k st k1 hx false (stepAt P k) _ sl ((NO.cont h9).2 _ (by omega))
        (PS.trans (cont_ok hg k st hi h9 (by omega))) (by unfold turnBound; omega)
  have h9' : (nodeRec P.D st.node).kind ≠ kindContainer := h9
  by_cases hle : (nodeRec P.D st.node).length ≤ stepAt P k
  · have lc : gindexLeaf P.D st (nodeRec P.D st.node) (stepAt P k) = .error Status.NO_SUCH_POSITION := by
      unfold gindexLeaf; rw [if_neg h9', if_pos ⟨hns', hle⟩]
    rw [turn_err _ _ _ _ _ _ _ hp' hb hs hs2 lc]
    exact (PS.trans (pos_fail P k st h9 hle)).mono (by unfold turnBound; omega)
  have PI := PS.trans (pos_in P k st h9 (by omega))
  by_cases hby : (nodeRec P.D st.node).kind = kindByteVector ∨ (nodeRec P.D st.node).kind = kindByteList
  · have lc := Ssz.Proofs.Reference.GindexTurn.leaf_packed P.D st (nodeRec P.D st.node) (stepAt P k) 32 h9' hns'
      (Or.inl ⟨hby, rfl⟩)
    rw [if_neg hle] at lc
    rw [turn_ok _ _ _ _ _ _ _ hp' hb hs hs2 lc hns']
    exact next_out k st k1 hx true (stepAt P k / 32) st.node (by omega) hi
      ((PI.trans (to_bytes P k st hby)).trans (bytes_leaf P k st)) (by unfold turnBound; omega)
  have T22 := PI.trans (to_22 P k st (fun h => hby (Or.inl h)) (fun h => hby (Or.inr h)))
  by_cases hbi : (nodeRec P.D st.node).kind = kindBitVector ∨ (nodeRec P.D st.node).kind = kindBitList
  · have lc := Ssz.Proofs.Reference.GindexTurn.leaf_packed P.D st (nodeRec P.D st.node) (stepAt P k) 256 h9' hns'
      (Or.inr ⟨hby, hbi, rfl⟩)
    rw [if_neg hle] at lc
    rw [turn_ok _ _ _ _ _ _ _ hp' hb hs hs2 lc hns']
    exact next_out k st k1 hx true (stepAt P k / 256) st.node (by omega) hi
      ((T22.trans (to_bits P k st hbi)).trans (bits_leaf P k st)) (by unfold turnBound; omega)
  have lc := Ssz.Proofs.Reference.GindexTurn.leaf_seq P.D st (nodeRec P.D st.node) (stepAt P k) h9' hns' hby hbi
  rw [if_neg hle] at lc
  rw [turn_ok _ _ _ _ _ _ _ hp' hb hs hs2 lc hns']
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
