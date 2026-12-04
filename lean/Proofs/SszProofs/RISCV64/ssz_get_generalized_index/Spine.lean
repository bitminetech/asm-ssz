import SszProofs.RISCV64.ssz_get_generalized_index.Leaf

/-! The position step of a progressive node (`chunks` = `SSZ_CHUNKS_SPINE`): the check at `10:`,
the leaf and next node of a container, a bit list and a list (`60:` to `62:`), and the check at
`50:` that sends every leaf of a progressive node to the spine placement at `62:`. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_get_generalized_index.Listed

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem flags_lt (P : Pub) (j : Nat) : (fieldRec P.D j).flags < 2 ^ 64 := u64_lt _ _

/-- The view at `60:`: the chunks of the node in a6. -/
def view60 (P : Pub) (k : Nat) (st : GState) : Regs :=
  vw P k [(16, BitVec.ofNat 64 (chunksOf P st)), (15, BitVec.ofNat 64 (kindOf P st)),
    (14, BitVec.ofNat 64 (stepAt P k)), (7, naddr P st.node), (10, BitVec.ofNat 64 st.index), (13, 0),
    (18, b2 st.over)]

/-- The view at `62:`: the leaf in t6, the next node address in a1, the packed flag in a3. -/
def view62 (P : Pub) (k : Nat) (st : GState) (pk : Bool) (leaf nxt : Nat) : Regs :=
  vw P k [(11, naddr P nxt), (31, BitVec.ofNat 64 leaf), (13, b2 pk), (10, BitVec.ofNat 64 st.index),
    (18, b2 st.over)]

/-- From the kind dispatch to `60:`: a progressive node. -/
theorem pos_spine {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hi : st.node < P.D.nodesCount)
    (hs : stepAt P k ≠ stepLength) (hs2 : stepAt P k ≠ stepActiveFields) (hc : chunksOf P st = chunksSpine) :
    RunB P 0x8ee (viewK P k st) 0xa24 (view60 P k st) 7 :=
  RunB.of (Run.weaken (
    (addiR (R := viewK P k st) at_5e (by img) (by decide) rfl (by decide) rfl)
    |>.trans (brT (vx := BitVec.ofNat 64 (stepAt P k)) (vy := BitVec.ofNat 64 stepLength) at_60 (by img) (by decide) rfl
      (by rw [Function.update_self]; rfl)
      (by rw [ne_tk (stepAt_lt P k) (by unfold stepLength; omega), decide_eq_false hs]; try rfl) (by decide))
    |>.trans (addiR at_8c (by img) (by decide) rfl (by decide) rfl)
    |>.trans (brT (vx := BitVec.ofNat 64 (stepAt P k)) (vy := BitVec.ofNat 64 stepActiveFields) at_8e (by img)
      (by decide) rfl (by rw [Function.update_self]; rfl)
      (by rw [ne_tk (stepAt_lt P k) act_lt, decide_eq_false hs2]; try rfl) (by decide))
    |>.trans (load at_a4 (by img) (by decide) rfl (by decide) rfl
      (node_load hg hi _ (fun n => n.chunks) (by decide) (by decide) (fld_chunks P st.node)))
    |>.trans (addiR at_a8 (by img) (by decide) rfl (by decide) rfl)
    |>.trans (brT (vx := BitVec.ofNat 64 (chunksOf P st)) (vy := BitVec.ofNat 64 chunksSpine) at_aa (by img)
      (by decide) rfl rfl (by rw [eq_tk (chunks_lt P st) spine_lt, hc]; rfl) (by decide)))
    (by unfold view60 viewK vw; wk)) (le_refl _)

/-- A container step past the last field. -/
theorem spine_cont_fail {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hi : st.node < P.D.nodesCount)
    (h9 : kindOf P st = 9) (hl : (nodeRec P.D st.node).length ≤ stepAt P k) :
    RunB P 0xa24 (view60 P k st) 0xaf0 (regsOf [(10, BitVec.ofNat 64 21)]) 6 :=
  (RunB.of (c := 4) (
    (load (R := view60 P k st) at_194 (by img) (by decide) rfl (by decide) rfl
      (node_load hg hi _ (fun n => n.length) (by decide) (by decide) (fld_length P st.node)))
    |>.trans (addiR at_198 (by img) (by decide) rfl (by decide) rfl)
    |>.trans (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 9) at_19a (by img) (by decide) rfl rfl
      (by rw [ne_tk (kind_lt P st) (by decide), h9]; rfl))
    |>.trans (brT (vx := BitVec.ofNat 64 (stepAt P k)) (vy := BitVec.ofNat 64 (nodeRec P.D st.node).length) at_19e
      (by img) (by decide) rfl rfl (geu_true (stepAt_lt P k) (len_lt P st) hl) (by decide))) (le_refl _)).trans
    (exit_at P (N := 0xae6) at_256 at_258 (by decide) (by decide) (by decide) rfl)

/-- A container step: the leaf is the layout position (the flags over 256), the next node the field's node. -/
theorem spine_cont_ok {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hi : st.node < P.D.nodesCount)
    (h9 : kindOf P st = 9) (hl : stepAt P k < (nodeRec P.D st.node).length) :
    RunB P 0xa24 (view60 P k st) 0xa60
      (view62 P k st false ((fieldRec P.D ((nodeRec P.D st.node).element + stepAt P k)).flags / 256)
        (fieldRec P.D ((nodeRec P.D st.node).element + stepAt P k)).node) 15 := by
  have nc := (hg.nodes _ hi).cont h9
  have sl := stepAt_lt P k
  have el := elem_lt P st
  have fF : P.t1 + 32 * ((nodeRec P.D st.node).element + stepAt P k) + 32 ≤ P.d + P.D.size := by
    have := hg.fs; unfold Pub.t1; omega
  have dF := hg.dF
  have tA : P.t1 % 8 = 0 := by have := hg.dA; have := hg.foA; unfold Pub.t1; omega
  have h : RunB P 0xa24 (view60 P k st) 0xa60 (vw P k [
      (11, BitVec.ofNat 64 ((BitVec.ofNat 64 (fieldRec P.D ((nodeRec P.D st.node).element + stepAt P k)).node).toNat *
        (BitVec.ofNat 64 72).toNat) + BitVec.ofNat 64 P.t0),
      (31, BitVec.ofNat 64 (fieldRec P.D ((nodeRec P.D st.node).element + stepAt P k)).flags >>>
        (8 : BitVec 6).toNat),
      (13, b2 false), (10, BitVec.ofNat 64 st.index), (18, b2 st.over)]) 15 :=
    RunB.of (Run.weaken (
      (load (R := view60 P k st) at_194 (by img) (by decide) rfl (by decide) rfl
        (node_load hg hi _ (fun n => n.length) (by decide) (by decide) (fld_length P st.node)))
      |>.trans (addiR at_198 (by img) (by decide) rfl (by decide) rfl)
      |>.trans (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 9) at_19a (by img) (by decide) rfl rfl
        (by rw [ne_tk (kind_lt P st) (by decide), h9]; rfl))
      |>.trans (brF (vx := BitVec.ofNat 64 (stepAt P k)) (vy := BitVec.ofNat 64 (nodeRec P.D st.node).length) at_19e
        (by img) (by decide) rfl rfl (geu_false sl (len_lt P st) hl))
      |>.trans (load at_1a2 (by img) (by decide) rfl (by decide) rfl
        (node_load hg hi _ (fun n => n.element) (by decide) (by decide) (fld_element P st.node)))
      |>.trans (addR at_1a6 (by img) (by decide) rfl (by decide) rfl rfl)
      |>.trans (slliR at_1a8 (by img) (by decide) rfl (by decide) rfl)
      |>.trans (addR at_1aa (by img) (by decide) rfl (by decide) rfl rfl)
      |>.trans (load (val := BitVec.ofNat 64 (fieldRec P.D ((nodeRec P.D st.node).element + stepAt P k)).flags)
        at_1ac (by img) (by decide) rfl (by decide) rfl (by
          have := ctx_load (P := P) (q := P.t1 + 32 * ((nodeRec P.D st.node).element + stepAt P k) + 24)
            (Or.inl ⟨by unfold Pub.t1; omega, by omega⟩) (field_addr24 el sl (by omega)) (by omega)
          rwa [fld_flags] at this))
      |>.trans (srliR at_1b0 (by img) (by decide) rfl (by decide) rfl)
      |>.trans (load (val := BitVec.ofNat 64 (fieldRec P.D ((nodeRec P.D st.node).element + stepAt P k)).node)
        at_1b4 (by img) (by decide) rfl (by decide) rfl (by
          have := ctx_load (P := P) (q := P.t1 + 32 * ((nodeRec P.D st.node).element + stepAt P k))
            (Or.inl ⟨by unfold Pub.t1; omega, by omega⟩) (field_addr el sl (by omega)) (by omega)
          rwa [fld_node] at this))
      |>.trans (addiR at_1b6 (by img) (by decide) rfl (by decide) rfl)
      |>.trans (mulLoR (vy := BitVec.ofNat 64 72) at_1ba (by img) (by decide) rfl (by decide) rfl rfl)
      |>.trans (addR at_1be (by img) (by decide) rfl (by decide) rfl rfl)
      |>.trans (jumpR at_1c0 (by img) (by decide) (by decide))) (by unfold view60 vw; wk)) (by omega)
  rw [naddr_eq P (f := (fieldRec P.D ((nodeRec P.D st.node).element + stepAt P k)).node) (u64_lt _ _),
    shr_lit (flags_lt P ((nodeRec P.D st.node).element + stepAt P k))] at h
  exact h

/-- A node that is not a container: on to `61:`. -/
theorem spine_not9 {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hi : st.node < P.D.nodesCount)
    (hk : kindOf P st ≠ 9) :
    RunB P 0xa24 (view60 P k st) 0xa52 (viewQ P k st (chunksOf P st)) 3 :=
  RunB.of (Run.weaken (
    (load (R := view60 P k st) at_194 (by img) (by decide) rfl (by decide) rfl
      (node_load hg hi _ (fun n => n.length) (by decide) (by decide) (fld_length P st.node)))
    |>.trans (addiR at_198 (by img) (by decide) rfl (by decide) rfl)
    |>.trans (brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 9) at_19a (by img) (by decide) rfl rfl
      (by rw [ne_tk (kind_lt P st) (by decide), decide_eq_false hk]; try rfl) (by decide)))
    (by unfold view60 viewQ vw; wk)) (le_refl _)

/-- `61:` on a bit list: the leaf is the position over 256, inside a packed leaf. -/
theorem spine_bit (P : Pub) (k : Nat) (st : GState) (dv : Nat) (h6 : kindOf P st = 6) :
    RunB P 0xa52 (viewQ P k st dv) 0xa60 (view62 P k st true (stepAt P k / 256) st.node) 5 := by
  have h : RunB P 0xa52 (viewQ P k st dv) 0xa60 (vw P k [(11, naddr P st.node),
      (31, BitVec.ofNat 64 (stepAt P k) >>> (8 : BitVec 6).toNat), (13, b2 true),
      (10, BitVec.ofNat 64 st.index), (18, b2 st.over)]) 5 :=
    RunB.of (Run.weaken (
      (addiR (R := viewQ P k st dv) at_1c2 (by img) (by decide) rfl (by decide) rfl)
      |>.trans (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 6) at_1c4 (by img) (by decide) rfl rfl
        (by rw [ne_tk (kind_lt P st) (by decide), h6]; rfl))
      |>.trans (srliR at_1c8 (by img) (by decide) rfl (by decide) rfl)
      |>.trans (addiR at_1cc (by img) (by decide) rfl (by decide) rfl)
      |>.trans (mvR at_1ce (by img) (by decide) rfl (by decide) rfl)) (by unfold viewQ vw; wk)) (le_refl _)
  rw [shr_lit (stepAt_lt P k)] at h
  exact h

/-- `61:` on a node that is not a bit list: on to `24:`. -/
theorem spine_to24 (P : Pub) (k : Nat) (st : GState) (dv : Nat) (h6 : kindOf P st ≠ 6) :
    RunB P 0xa52 (viewQ P k st dv) 0x9ac (viewQ P k st dv) 2 :=
  RunB.of (Run.weaken (
    (addiR (R := viewQ P k st dv) at_1c2 (by img) (by decide) rfl (by decide) rfl)
    |>.trans (brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 6) at_1c4 (by img) (by decide) rfl rfl
      (by rw [ne_tk (kind_lt P st) (by decide), decide_eq_false h6]; try rfl) (by decide)))
    (by unfold viewQ vw; wk)) (le_refl _)

/-- `50:` on a progressive node: the leaf goes to the spine placement. -/
theorem spine_check (P : Pub) (k : Nat) (st : GState) (pk : Bool) (leaf nxt : Nat)
    (hc : chunksOf P st = chunksSpine) :
    RunB P 0x9dc (view50 P k st pk leaf nxt (chunksOf P st)) 0xa60 (view62 P k st pk leaf nxt) 2 :=
  RunB.of (Run.weaken (
    (addiR (R := view50 P k st pk leaf nxt (chunksOf P st)) at_14c (by img) (by decide) rfl (by decide) rfl)
    |>.trans (brT (vx := BitVec.ofNat 64 (chunksOf P st)) (vy := BitVec.ofNat 64 chunksSpine) at_14e (by img)
      (by decide) rfl rfl (by rw [eq_tk (chunks_lt P st) spine_lt, hc]; rfl) (by decide)))
    (by unfold view50 view62 vw; wk)) (le_refl _)

/-- `50:` on a node that is not progressive: on to the list shift at `52:`. -/
theorem ns_check (P : Pub) (k : Nat) (st : GState) (pk : Bool) (leaf nxt : Nat) (hd : dN P st ≤ 64) :
    RunB P 0x9dc (view50 P k st pk leaf nxt (dN P st)) 0x9e2 (view50 P k st pk leaf nxt (dN P st)) 2 :=
  RunB.of (Run.weaken (
    (addiR (R := view50 P k st pk leaf nxt (dN P st)) at_14c (by img) (by decide) rfl (by decide) rfl)
    |>.trans (brF (vx := BitVec.ofNat 64 (dN P st)) (vy := BitVec.ofNat 64 chunksSpine) at_14e (by img)
      (by decide) rfl rfl (by
        rw [eq_tk (by omega) spine_lt, decide_eq_false (by unfold chunksSpine; omega)]; try rfl)))
    (by unfold view50 vw; wk)) (le_refl _)

/-- A list on a progressive node: the leaf and next node of a position step, up to `62:`. -/
theorem spine_list {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hi : st.node < P.D.nodesCount)
    (he : elemOf P st < P.D.nodesCount) (hc : chunksOf P st = chunksSpine)
    (h9 : kindOf P st ≠ 9) (h6 : kindOf P st ≠ 6) :
    RunB P 0xa24 (view60 P k st) 0xa60
      (view62 P k st false (stepAt P k * sizeOf P st / 32 % 2 ^ 64) (elemOf P st)) 22 :=
  ((((((spine_not9 hg k st hi h9).trans (spine_to24 P k st (chunksOf P st) h6)).trans
    (seq_a hg k st hi)).trans (seq_b hg k st he)).trans (seq_c P k st)).trans (spine_check P k st false _ _ hc)).mono
    (by omega)

end Ssz.RISCV64.GG
