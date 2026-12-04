import SszProofs.RISCV64.ssz_get_generalized_index.Depth

/-! The position step of one loop turn up to the container check (`10:` to `12:`). -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_get_generalized_index.Listed

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- The view at `12:` with the tree depth in s1. -/
def viewD (P : Pub) (k : Nat) (st : GState) : Regs :=
  vw P k [(9, BitVec.ofNat 64 (bitlen (chunksOf P st - 1))), (15, BitVec.ofNat 64 (kindOf P st)),
    (14, BitVec.ofNat 64 (stepAt P k)), (7, naddr P st.node), (10, BitVec.ofNat 64 st.index), (13, 0),
    (18, b2 st.over)]

theorem minus_one {c : Nat} (h0 : c ≠ 0) (h : c < 2 ^ 64) :
    BitVec.ofNat 64 c + 0xffffffffffffffff = BitVec.ofNat 64 (c - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_of h, toNat_of (by omega)]
  have : (0xffffffffffffffff : Addr).toNat = 2 ^ 64 - 1 := by simp
  rw [this]; omega

theorem pos_pre {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hi : st.node < P.D.nodesCount)
    (hs : stepAt P k ≠ stepLength) (hs2 : stepAt P k ≠ stepActiveFields) (hns : chunksOf P st ≠ chunksSpine) :
    RunB P 0x8ee (viewK P k st) 0x952 (viewD P k st) (4 * 64 + 13) := by
  have cl : chunksOf P st < 2 ^ 64 := u64_lt _ _
  have pre := RunB.of (P := P) (c := 8) (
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
    |>.trans (brF (vx := BitVec.ofNat 64 (chunksOf P st)) (vy := BitVec.ofNat 64 chunksSpine) at_aa (by img)
      (by decide) rfl rfl (by rw [eq_tk cl spine_lt, decide_eq_false hns]; try rfl))
    |>.trans (addiR at_ae (by img) (by decide) rfl (by decide) rfl)) (le_refl _)
  by_cases c0 : chunksOf P st = 0
  · have h := pre.trans (RunB.of (c := 1) (brT (T := 0x952) (vx := BitVec.ofNat 64 (chunksOf P st)) (vy := 0) at_b0 (by img) (by decide)
      rfl rfl (by rw [c0]; rfl) (by decide)) (le_refl _))
    have w : RunB P 0x8ee (viewK P k st) 0x952 (viewD P k st) 9 := by
      refine h.weaken ?_
      unfold viewD vw
      apply Ssz.RISCV64.GG.regsOf_weaken
      simp only [List.cons_append, List.nil_append, baseL, List.forall_mem_cons, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨⟨by decide, ?_⟩, ?_⟩
      · rw [c0, bitlen]; rfl
      · and_intros <;> first | decide | rfl
    exact w.mono (by omega)
  · have h1 := pre.trans (RunB.of (c := 2) ((brF (vx := BitVec.ofNat 64 (chunksOf P st)) (vy := 0) at_b0 (by img)
      (by decide) rfl rfl (by rw [show (0 : Addr) = BitVec.ofNat 64 0 from rfl, eq_tk cl (by decide)]; simp [c0])).trans
      (addiR at_b4 (by img) (by decide) rfl (by decide) rfl)) (le_refl _))
    have h2 := h1.trans (depth_loop P (chunksOf P st - 1) 0 _
      (by rw [Function.update_self]; exact congrArg some (minus_one (c := (nodeRec P.D st.node).chunks) c0 cl)) rfl rfl (by omega)
      (by have := bitlen_le (chunksOf P st - 1) (by omega); omega))
    rw [Nat.zero_add] at h2
    refine (h2.weaken ?_).mono (by have := bitlen_le (chunksOf P st - 1) (by omega); omega)
    unfold viewD vw
    wk

/-- The view at the container check (`li s1, 9; bne a5, s1`): depth in a6, length in a7. -/
def viewP (P : Pub) (k : Nat) (st : GState) : Regs :=
  vw P k [(9, BitVec.ofNat 64 9), (17, BitVec.ofNat 64 (nodeRec P.D st.node).length),
    (16, BitVec.ofNat 64 (bitlen (chunksOf P st - 1))), (15, BitVec.ofNat 64 (kindOf P st)),
    (14, BitVec.ofNat 64 (stepAt P k)), (7, naddr P st.node), (10, BitVec.ofNat 64 st.index), (13, 0),
    (18, b2 st.over)]

theorem pos_seg {P : Pub} (hg : Good P) (k : Nat) (st : GState) (hi : st.node < P.D.nodesCount)
    (hs : stepAt P k ≠ stepLength) (hs2 : stepAt P k ≠ stepActiveFields) (hns : chunksOf P st ≠ chunksSpine) :
    RunB P 0x8ee (viewK P k st) 0x95a (viewP P k st) (4 * 64 + 16) :=
  (pos_pre hg k st hi hs hs2 hns).trans (RunB.of (c := 3) (Run.weaken (((mvR at_c2 (by img) (by decide) rfl (by decide) rfl).trans
    (load at_c4 (by img) (by decide) rfl (by decide) rfl
      (node_load hg hi _ (fun n => n.length) (by decide) (by decide) (fld_length P st.node)))).trans
    (addiR at_c8 (by img) (by decide) rfl (by decide) rfl)) (by unfold viewP vw; wk)) (le_refl _))

end Ssz.RISCV64.GG
