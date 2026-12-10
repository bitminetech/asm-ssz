import SszProofs.ARM64.ssz_level_root.Body

/-!
`ssz_level_root` at 1316, after the callee call of either path: the facts the mixin stage needs.
The bounded path returns to 1304 and jumps to 1316 (`mid_of_sub`); the spine path returns to 1316
(`mid_of_prog`).
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame Ssz.Reference
  Ssz.Contract.L0 Ssz.Proofs.Reference.CallSite.ProgressiveBounds
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The facts at 1316. -/
structure MidOut (e : Env) (m : Bytes) (a : LevelRoot.Args) (f : State) (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f
  pc : f.pc = e.base + BitVec.ofNat 64 1316
  sp : f.sp = S0 e.state
  x19 : f.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx
  x20 : f.readReg64 (.gpr 20#5) = rL e.state
  x22 : f.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a.out
  good : Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a) evs
  steps : evs.length ≤ subStepsP cst K (rootLv m a) + progStepsP cst K (rootLv m a) + 2
  out : rootAt (fun p => f.mem.read8 p) a.out =
    dataRoot (LevelRoot.D m a) m (valueFuel (LevelRoot.D m a)) (LevelRoot.L m a)
  walk : WalkOf m (valueLevel (LevelRoot.D m a) m a.node a.slot) (levelAt (fun p => f.mem.read8 p) a.level)
  noMix : (LevelRoot.L m a).mixin = 0 → LevelRoot.result m a Status.OK (fun p => f.mem.read8 p)
  kept0 : ∀ p, ¬LevelRoot.writable m a p → ¬stack e p → f.mem.read8 p = m p
  work : SameBytes m (fun p => f.mem.read8 p) a.work 8

theorem kept19 : Kept 19#5 := Or.inr ⟨by decide, by decide⟩
theorem kept20 : Kept 20#5 := Or.inr ⟨by decide, by decide⟩
theorem kept22 : Kept 22#5 := Or.inr ⟨by decide, by decide⟩

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args}

theorem mid_of_sub (he : LevelRoot.entry m a) (A : Adm e m a) {u f : State} {evs : List Event}
    (c0 : Ctx e.base e.sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) u)
    (po : BlOut e.base 1300 e.state u (dep e.state))
    (sgS : Seg e.base e.sha (e.state.readReg64 (x 30)) u f (mkEvent e.sha (.bl 0x7c#64) u :: evs))
    (so : SubOut e m a u f evs) :
    ∃ g evsM, Seg e.base e.sha (e.state.readReg64 (x 30)) u g evsM ∧ MidOut e m a g evsM ∧
      evsM = (mkEvent e.sha (.bl 0x7c#64) u :: evs) ++ [pev e.base 1304 (S0 e.state)] := by
  obtain ⟨g, s1, c1, j1⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 1316) so.ctx so.pc (by decide) i1304
    (by decide)
  have kept0 : ∀ p, ¬LevelRoot.writable m a p → ¬stack e p → g.mem.read8 p = m p := fun p hw hs => by
    rw [j1.mem]; exact (so.kept p hw hs).trans (pre_byte he A c0 hs)
  refine ⟨g, _, sgS.trans s1, ⟨c1, j1.pc, by rw [c1.sp], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, kept0, ?_⟩, rfl⟩
  · rw [j1.regs, so.regs _ kept19, po.x19, reg0 A]
  · rw [j1.regs, so.regs _ kept20, po.x20]
  · rw [j1.regs, so.regs _ kept22, po.x22, reg3 A]
  · have h := (so.good).append (good_of_own (names := names) (fun ev hev => by
      simp only [List.mem_singleton] at hev; subst hev; exact ownOk_pev' he A) :
        Good e (LevelRoot.readable m a) (LevelRoot.writable m a) names (Bnd m a) [pev e.base 1304 (S0 e.state)])
    exact h
  · simp only [List.length_append, List.length_cons, List.length_nil]
    have := so.steps
    omega
  · have e1 : (fun p => g.mem.read8 p) = fun p => f.mem.read8 p := by rw [j1.mem]
    rw [e1]; exact so.out
  · have e1 : (fun p => g.mem.read8 p) = fun p => f.mem.read8 p := by rw [j1.mem]
    rw [e1]; exact so.walk
  · intro h0
    have e1 : (fun p => g.mem.read8 p) = fun p => f.mem.read8 p := by rw [j1.mem]
    rw [e1]; exact so.noMix h0
  · have e1 : (fun p => g.mem.read8 p) = fun p => f.mem.read8 p := by rw [j1.mem]
    rw [e1]; exact so.work

theorem mid_of_prog (he : LevelRoot.entry m a) (A : Adm e m a) {u f : State} {evs : List Event}
    (c0 : Ctx e.base e.sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) u)
    (po : BlOut e.base 1312 e.state u 0#64)
    (sgS : Seg e.base e.sha (e.state.readReg64 (x 30)) u f (mkEvent e.sha (.bl 0x260#64) u :: evs))
    (so : ProgOut e m a u f evs) :
    ∃ g evsM, Seg e.base e.sha (e.state.readReg64 (x 30)) u g evsM ∧ MidOut e m a g evsM ∧
      evsM = mkEvent e.sha (.bl 0x260#64) u :: evs := by
  refine ⟨f, _, sgS, ⟨so.ctx, so.pc, so.sp, ?_, ?_, ?_, so.good, ?_, so.out, so.walk, so.noMix, fun p hw hs =>
    (so.kept p hw hs).trans (pre_byte he A c0 hs), so.work⟩, rfl⟩
  · rw [so.regs _ kept19, po.x19, reg0 A]
  · rw [so.regs _ kept20, po.x20]
  · rw [so.regs _ kept22, po.x22, reg3 A]
  · simp only [List.length_cons]
    have := so.steps
    omega

end

end Ssz.ARM64.ssz_level_root
