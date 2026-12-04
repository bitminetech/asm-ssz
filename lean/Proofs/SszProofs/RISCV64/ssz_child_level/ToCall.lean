import SszProofs.RISCV64.ssz_child_level.Positions

/-! From the entry of `ssz_child_level` to its `jal ssz_value_level` (offset 0x310): the
prologue, the three modes, and the moves of the callee arguments. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.RISCV64
open Ssz.Contract.ChildLevel
open Ssz.Layout
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_child_level.Listed
open Ssz.RISCV64.Machine (Env)

local notation "ofN" => BitVec.ofNat 64

/-- At the call: a0 = ctx, a1 = node, a2 = slot (the lowered `sp`), a3 = child, and the
registers s1 to s4 and `sp`. -/
def callL (a : Args) (P : Pub) : List (Nat × Addr) :=
  [(0, 0), (2, P.sp + -(ofN 128)), (9, ofN a.ctx), (18, ofN a.level), (19, ofN P.idx), (20, ofN a.child),
    (10, ofN a.ctx), (11, ofN P.node), (12, P.sp + -(ofN 128)), (13, ofN a.child)]

def viewJ (a : Args) (P : Pub) : Regs := regsOf (callL a P)

theorem join (base : Addr) (a : Args) (P : Pub) :
    RunG base a P 0x30a (Wmid a P) (fun _ _ => viewN a P) 0x310 (Wmid a P) (fun _ _ => viewJ a P) 3 := by
  exact RunG.ofQ (fun e m g => by
    refine RQ.weaken (((
      q1 (mvR at_ea (by img) (by decide) rfl (by decide) rfl)).trans
      (q1 (mvR at_ec (by img) (by decide) rfl (by decide) rfl))).trans
      (q1 (mvR at_ee (by img) (by decide) rfl (by decide) rfl))) ?_
    unfold viewJ callL viewN coreS fixN; wk) (le_refl _)

/-- The instruction bound of the code from the mode test to the callee's node: at most
28 outside the scan loops, 5 per size header (variable mode), 6 per record passed (positions mode). -/
def midSteps (P : Pub) : Nat := 28 + 5 * P.idx + 6 * P.hit

/-- The instruction bound of the code before the call. -/
def preSteps (P : Pub) : Nat := 18 + midSteps P + 3

/-- From the mode test to the callee's node, when the mode is not positions or the scan finds a record. -/
theorem midCall (base : Addr) (a : Args) (P : Pub) (hok : P.mode ≠ modePositions ∨ P.hit < P.len) :
    RunG base a P 0x248 W0 (fun _ _ => viewM a P) 0x30a (Wmid a P) (fun _ _ => viewN a P) (midSteps P) := by
  by_cases h1 : P.mode = modeFixed
  · exact (fixed base a P h1).mono (by unfold midSteps; omega)
  by_cases h2 : P.mode = modeVariable
  · exact (variableMode base a P h2).mono (by unfold midSteps; omega)
  by_cases h4 : P.mode = modePositions
  · have hf : P.hit < P.len := by
      rcases hok with h | h
      · exact absurd h4 h
      · exact h
    exact (positionsFound base a P h4 hf).mono (by unfold midSteps; omega)
  · exact (fields base a P h1 h2 h4).mono (by unfold midSteps; omega)

theorem toCall (base : Addr) (a : Args) (P : Pub) (hok : P.mode ≠ modePositions ∨ P.hit < P.len) :
    RunG base a P 0x220 (fun _ _ => []) (fun e _ => view0 a e.cpu) 0x310 (Wmid a P) (fun _ _ => viewJ a P)
      (preSteps P) :=
  (((pre base a P).trans (midCall base a P hok)).trans (join base a P))

/-- The gap: the scan finds no field at the position; the code runs to the gap exit. -/
theorem toGap (base : Addr) (a : Args) (P : Pub) (hm : P.mode = modePositions) (hg : P.hit = P.len) :
    RunG base a P 0x220 (fun _ _ => []) (fun e _ => view0 a e.cpu) 0x318 W0 (fun _ _ => viewS a P P.len)
      (18 + (13 + (6 * P.len + 1))) :=
  (pre base a P).trans (positionsGap base a P hm hg)

end Ssz.RISCV64.ssz_child_level
