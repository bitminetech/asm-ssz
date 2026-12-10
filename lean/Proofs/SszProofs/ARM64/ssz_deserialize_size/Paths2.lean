import SszProofs.ARM64.ssz_deserialize_size.Paths1

/-!
`ssz_deserialize_size`: from the entry to the CBZ on `ssz_size` (8696) when `scratch` is
large enough (`upto_setB`), and to the small exit (`to_small`): ENTER, the head, the CBC at
8568, SETUP_CTX and the slot and cursor setup, all with `Good` events and under `Wall`.
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.DeserializeSize Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args} {ret : BitVec 64}

theorem w0_wall (A : Adm e m a) (p : BitVec 64) (h : W0 e p) : Wall e m a p := by
  have r := room A
  have S := S0_toNat r.1
  rcases h with h | ⟨h1, h2⟩ | h
  · exact h.elim
  · omega
  · exact Or.inr (Or.inr h)

/-- The caller prefix that reaches the root-size branch after successful scratch setup. -/
def setupTrace (base : BitVec 64) (s : State) : List Event :=
  (enterTrace base 8496 s.sp 160 ++ headTr base s) ++
    ([pev base 8568 (S0 s)] ++ (setTrA base s ++ setTrB base s))

/-- Entry to the CBZ at 8696: `scratch` large enough. -/
theorem upto_setB_trace (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    ∃ u, Seg e.base e.sha ret e.state u (setupTrace e.base e.state) ∧
      (setupTrace e.base e.state).length ≤ 100 ∧ GoodH e m a (setupTrace e.base e.state) ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u ∧ SetB e.base e.state u := by
  obtain ⟨u, sg, c, ho⟩ := head_all (ret := ret) he A
  have c' : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u := c.widen (w0_wall A)
  have G0 := (good_enter A).append (good_head he A)
  obtain ⟨u1, s1, c1, j1⟩ := qstep_bcond_next (ret := ret) c' ho.pc (by decide) i8568
    (by rw [ho.flags, cc_iff he A]; exact decide_eq_false big)
  have hin : SetIn e.base e.state u1 :=
    ⟨j1.pc, by rw [j1.mem, ho.mem], c1.sp, by rw [j1.regs, ho.x0], by rw [j1.regs, ho.x20],
      by rw [j1.regs, ho.x21], by rw [j1.regs, ho.x22], by rw [j1.regs, ho.x23]⟩
  obtain ⟨u2, s2, c2, sa⟩ := setup_a (ret := ret) c1 hin (cw_scr0 he A big) (scr_wall he A big)
    (rdT he A (k := 8) (by have := dfacts he; omega)) (rdT he A (k := 24) (by have := dfacts he; omega))
  obtain ⟨u3, s3, c3, sb⟩ := setup_b (ret := ret) c2 sa (al0 A) (cw_scr0 he A big) (scr_wall he A big)
    (frameW A).wsl (frameW A).hWs (rdB he A (k := 8) (by omega)) (rdB he A (k := 16) (by omega))
    (rdN he A (k := 0) (by omega)) (rdN he A (k := 24) (by omega))
  refine ⟨u3, sg.trans (s1.trans (s2.trans s3)), ?_, ?_, c3, sb⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, setupTrace, enterTrace, headTr, setTrA, setTrB]
    omega
  · exact G0.append ((good_pev A 8568).append ((good_setA he A big).append (good_setB he A big)))


/-- Entry to the CBZ at 8696 with the trace hidden. -/
theorem upto_setB (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    ∃ u L, Seg e.base e.sha ret e.state u L ∧ L.length ≤ 100 ∧ GoodH e m a L ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u ∧ SetB e.base e.state u := by
  obtain ⟨u, seg, len, good, ctx, set⟩ := upto_setB_trace (ret := ret) he A big
  exact ⟨u, setupTrace e.base e.state, seg, len, good, ctx, set⟩

end

end Ssz.ARM64.ssz_deserialize_size
