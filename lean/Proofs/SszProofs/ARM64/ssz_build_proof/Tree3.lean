import SszProofs.ARM64.ssz_build_proof.Tree2

/-!
`ssz_build_proof`: the end of the tree loop. `tree_exit`: at label 36 with no turn left
(`step ≥ T` or `step ≥ depth`) the loop goes to label 38 (4012, `At38`). `tree_loop`: from
any label 36 state, the turns down to label 38, with `(q, nodes)` as `treeLoop` gives them.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags flags_c)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The state at label 38 (4012): the turns down the tree are done. -/
structure At38 (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used0 : Nat)
    (acc0 : List ByteArray) (TD base T step q : Nat) (accT : List ByteArray) (t : State) : Prop where
  cr : Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) t
  pc : t.pc = e.base + BitVec.ofNat 64 4012
  wT : t.mem.read64 (S0 e.state + BitVec.ofNat 64 176) = BitVec.ofNat 64 T
  wD : t.mem.read64 (S0 e.state + BitVec.ofNat 64 184) = BitVec.ofNat 64 TD
  wF : t.mem.read64 (S0 e.state + BitVec.ofNat 64 192) = BitVec.ofNat 64 base
  hb : TreeBase (refL m a i s).depth TD base
  wq : t.mem.read64 (S0 e.state + BitVec.ofNat 64 160) = BitVec.ofNat 64 q
  hT : used0 + T = dN m a
  sT : step ≤ T
  sD : step ≤ TD
  stop : ¬(step < T ∧ step < TD)
  qlt : q < 2 ^ step
  loop : Ssz.Reference.treeLoop (sibF m a i s) base (index m a) T TD 0 0 [] = (q, accT)

section
variable {e : Env} {m : Bytes} {a : Args}

/-- No turn left: label 38. -/
theorem tree_exit (he : entry m a) (A : Adm e m a) (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef}
    {used0 : Nat} {acc0 : List ByteArray} {TD base T step q : Nat} {accT : List ByteArray} {t : State}
    (h : At36 e m a P lv w i s used0 acc0 TD base T step q accT t) (hs : ¬(step < T ∧ step < TD)) :
    ∃ g, Piece e m a 7 t g ∧ At38 e m a P lv w i s used0 acc0 TD base T step q accT g := by
  have c := h.cr
  have dl := dN_lt h0
  have hT := h.hT
  have sT := h.sT
  have dD := h.hb.le64 (refL_depth m a i s)
  obtain ⟨u1, p1, c1, r1⟩ := fload A c.ctx (k := 168) (by decide) i3844 rfl (by decide) (by decide) h.pc (by omega)
  obtain ⟨u2, p2, c2, r2⟩ := fload A c1 (k := 176) (by decide) i3848 rfl (by decide) (by decide) r1.pc (by omega)
  obtain ⟨u3, p3, c3, r3⟩ := fload A c2 (k := 184) (by decide) i3852 rfl (by decide) (by decide) r2.pc (by omega)
  have v11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 step := by
    rw [r3.other 11#5 (by decide), r2.other 11#5 (by decide), r1.val, h.ws]
  have v9 : u3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 T := by
    rw [r3.other 9#5 (by decide), r2.val, r1.mem, h.wT]
  have v10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 TD := by
    rw [r3.val, r2.mem, r1.mem, h.wD]
  have cr3 : Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) u3 :=
    Cr.regOut he A (Cr.regOut he A (Cr.regOut he A c c1 r1 (by decide)) c2 r2 (by decide)) c3 r3 (by decide)
  have m3 : u3.mem = t.mem := by rw [r3.mem, r2.mem, r1.mem]
  have p3' : Piece e m a 3 t u3 := (p1.trans p2).trans p3
  have done : ∀ g : State, Piece e m a 7 t g → Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) g →
      g.pc = e.base + BitVec.ofNat 64 4012 → g.mem = t.mem → At38 e m a P lv w i s used0 acc0 TD base T step q accT g := by
    intro g _ cg pg mg
    refine ⟨cg, pg, by rw [mg]; exact h.wT, by rw [mg]; exact h.wD, by rw [mg]; exact h.wF, h.hb, by rw [mg]; exact h.wq, h.hT, h.sT, h.sD, hs,
      h.qlt, ?_⟩
    rw [← h.loop, Ssz.Reference.treeLoop, if_neg hs]
  obtain ⟨u4, s4, c4, f4⟩ := hstep_cmp (ret := ret e) c3 r3.pc (by decide) i3856
  by_cases h1 : T ≤ step
  · obtain ⟨u5, s5, c5, j5⟩ := hstep_bcond_taken (ret := ret e) (d := 4012) c4 f4.pc (by decide) i3860 (by decide)
      (by
        rw [f4.pstate, ConditionHolds, flags_c, v11, v9, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
        simp; omega)
    exact ⟨u5, (p3'.trans ((Piece.one s4 (ok_pev A)).trans (Piece.one s5 (ok_pev A)))).mono (by omega),
      done u5 ((p3'.trans ((Piece.one s4 (ok_pev A)).trans (Piece.one s5 (ok_pev A)))).mono (by omega))
        (Cr.jump he A (Cr.flag he A cr3 c4 f4) c5 j5) j5.pc (by rw [j5.mem, f4.mem, m3])⟩
  · obtain ⟨u5, s5, c5, j5⟩ := hstep_bcond_next (ret := ret e) c4 f4.pc (by decide) i3860
      (by
        rw [f4.pstate, ConditionHolds, flags_c, v11, v9, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
        simp; omega)
    obtain ⟨u6, s6, c6, f6⟩ := hstep_cmp (ret := ret e) c5 j5.pc (by decide) i3864
    have v11' : u5.readReg64 (.gpr 11#5) = BitVec.ofNat 64 step := by rw [j5.regs, f4.regs, v11]
    have v10' : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 TD := by rw [j5.regs, f4.regs, v10]
    obtain ⟨u7, s7, c7, j7⟩ := hstep_bcond_taken (ret := ret e) (d := 4012) c6 f6.pc (by decide) i3868 (by decide)
      (by
        rw [f6.pstate, ConditionHolds, flags_c, v11', v10', toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
        simp; omega)
    have p7 : Piece e m a 7 t u7 := (((p3'.trans (Piece.one s4 (ok_pev A))).trans (Piece.one s5 (ok_pev A))).trans
      (Piece.one s6 (ok_pev A))).trans (Piece.one s7 (ok_pev A))
    exact ⟨u7, p7, done u7 p7 (Cr.jump he A (Cr.flag he A (Cr.jump he A (Cr.flag he A cr3 c4 f4) c5 j5) c6 f6) c7 j7)
      j7.pc (by rw [j7.mem, f6.mem, j5.mem, f4.mem, m3])⟩

/-- The whole tree loop from label 36 to label 38. -/
theorem tree_loop (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (b8 : e.base.toNat % 8 = 0) (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef} {used0 : Nat}
    {acc0 : List ByteArray} {TD base T : Nat} :
    ∀ n step q accT t, TD - step = n → At36 e m a P lv w i s used0 acc0 TD base T step q accT t →
      ∃ step' q' accT' g, Piece e m a (n * (35 + subB) + 7) t g ∧
        At38 e m a P lv w i s used0 acc0 TD base T step' q' accT' g
  | 0, step, q, accT, t, hn, h => by
    obtain ⟨g, pg, hg⟩ := tree_exit he A h0 h (by omega)
    exact ⟨step, q, accT, g, pg.mono (by omega), hg⟩
  | n + 1, step, q, accT, t, hn, h => by
    by_cases hs : step < T ∧ step < TD
    · obtain ⟨g, pg, hg⟩ := tree_step he A big b8 h0 h hs
      obtain ⟨step', q', accT', g', pg', hg'⟩ := tree_loop he A big b8 h0 n _ _ _ g (by omega) hg
      exact ⟨step', q', accT', g', (pg.trans pg').mono (by rw [Nat.add_mul, Nat.one_mul]; omega), hg'⟩
    · obtain ⟨g, pg, hg⟩ := tree_exit he A h0 h hs
      exact ⟨step, q, accT, g, pg.mono (by omega), hg⟩

end

end Ssz.ARM64.ssz_build_proof
