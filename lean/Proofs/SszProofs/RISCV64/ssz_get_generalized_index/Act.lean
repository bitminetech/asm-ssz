import SszProofs.RISCV64.ssz_get_generalized_index.Len

/-! The active fields step (`SSZ_STEP_ACTIVE_FIELDS`) of one loop turn (label `9:`): it is
accepted on a progressive container, as the length step is on a list, and refused with
`SSZ_NO_MIXIN` on any other node. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_get_generalized_index.Listed

set_option maxHeartbeats 2000000

theorem act_lt : stepActiveFields < 2 ^ 64 := by unfold stepActiveFields; omega

theorem spine_lt : chunksSpine < 2 ^ 64 := by unfold chunksSpine; omega

/-- The chunks of the current node. -/
def chunksOf (P : Pub) (st : GState) : Nat := (nodeRec P.D st.node).chunks

theorem chunks_lt (P : Pub) (st : GState) : chunksOf P st < 2 ^ 64 := u64_lt _ _

/-- `li s1, -1; bne a4, s1` (taken) and `li s1, -2; bne a4, s1` (not taken): the active fields
step arrives at `li s1, 9`. -/
theorem act_pre (P : Pub) (k : Nat) (st : GState) (hs : stepAt P k = stepActiveFields) :
    RunB P 0x8ee (viewK P k st) 0x922 (viewK P k st) 4 := by
  have hne : stepAt P k ≠ stepLength := by rw [hs]; unfold stepActiveFields stepLength; omega
  refine RunB.of (Run.weaken ((addiR at_5e (by img) (by decide) rfl (by decide) rfl)
    |>.trans (brT (vx := BitVec.ofNat 64 (stepAt P k)) (vy := BitVec.ofNat 64 stepLength) at_60 (by img) (by decide) rfl
      (by rw [Function.update_self]; rfl)
      (by rw [ne_tk (stepAt_lt P k) (by unfold stepLength; omega), decide_eq_false hne]; try rfl) (by decide))
    |>.trans (addiR at_8c (by img) (by decide) rfl (by decide) rfl)
    |>.trans (brF (vx := BitVec.ofNat 64 (stepAt P k)) (vy := BitVec.ofNat 64 stepActiveFields) at_8e (by img)
      (by decide) rfl (by rw [Function.update_self]; rfl)
      (by rw [ne_tk (stepAt_lt P k) act_lt, hs]; rfl))) (by unfold viewK vw; wk)) (le_refl _)

/-- The active fields step on a node that is not a container. -/
theorem act_bad_kind (P : Pub) (k : Nat) (st : GState) (hk : kindOf P st ≠ 9) :
    RunB P 0x922 (viewK P k st) 0xaf0 (regsOf [(10, BitVec.ofNat 64 19)]) 4 :=
  (RunB.of (c := 2) ((addiR at_92 (by img) (by decide) rfl (by decide) rfl).trans
    (brT (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 9) at_94 (by img) (by decide) rfl rfl
      (by rw [ne_tk (kind_lt P st) (by decide), decide_eq_false hk]; try rfl) (by decide))) (le_refl _)).trans
    (exit_at P (N := 0xade) at_24e at_250 (by decide) (by decide) (by decide) rfl)

/-- The active fields step on a container that is not progressive. -/
theorem act_no_spine {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hi : st.node < P.D.nodesCount)
    (hk : kindOf P st = 9) (hc : chunksOf P st ≠ chunksSpine) :
    RunB P 0x922 (viewK P k st) 0xaf0 (regsOf [(10, BitVec.ofNat 64 19)]) 7 :=
  (RunB.of (c := 5) (
    (addiR (R := viewK P k st) at_92 (by img) (by decide) rfl (by decide) rfl)
    |>.trans (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 9) at_94 (by img) (by decide) rfl rfl
      (by rw [ne_tk (kind_lt P st) (by decide), hk]; rfl))
    |>.trans (load at_98 (by img) (by decide) rfl (by decide) rfl
      (node_load hg hi _ (fun n => n.chunks) (by decide) (by decide) (fld_chunks P st.node)))
    |>.trans (addiR at_9c (by img) (by decide) rfl (by decide) rfl)
    |>.trans (brT (vx := BitVec.ofNat 64 (chunksOf P st)) (vy := BitVec.ofNat 64 chunksSpine) at_9e (by img)
      (by decide) rfl rfl (by rw [ne_tk (chunks_lt P st) spine_lt, decide_eq_false hc]; try rfl) (by decide)))
    (le_refl _)).trans
    (exit_at P (N := 0xade) at_24e at_250 (by decide) (by decide) (by decide) rfl)

/-- The active fields step on a progressive container: on to `2:`. -/
theorem act_ok {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hi : st.node < P.D.nodesCount)
    (hk : kindOf P st = 9) (hc : chunksOf P st = chunksSpine) :
    RunB P 0x922 (viewK P k st) 0x906 (viewK P k st) 6 :=
  RunB.of (Run.weaken (
    (addiR (R := viewK P k st) at_92 (by img) (by decide) rfl (by decide) rfl)
    |>.trans (brF (vx := BitVec.ofNat 64 (kindOf P st)) (vy := BitVec.ofNat 64 9) at_94 (by img) (by decide) rfl rfl
      (by rw [ne_tk (kind_lt P st) (by decide), hk]; rfl))
    |>.trans (load at_98 (by img) (by decide) rfl (by decide) rfl
      (node_load hg hi _ (fun n => n.chunks) (by decide) (by decide) (fld_chunks P st.node)))
    |>.trans (addiR at_9c (by img) (by decide) rfl (by decide) rfl)
    |>.trans (brF (vx := BitVec.ofNat 64 (chunksOf P st)) (vy := BitVec.ofNat 64 chunksSpine) at_9e (by img)
      (by decide) rfl rfl (by rw [ne_tk (chunks_lt P st) spine_lt, hc]; rfl))
    |>.trans (jumpR at_a2 (by img) (by decide) (by decide))) (by unfold viewK vw; wk)) (le_refl _)

end Ssz.RISCV64.GG
