import SszProofs.RISCV64.ssz_child_level.Walk

/-! From the entry of `ssz_child_level` to its `jal ssz_value_level` (offset 0x12ac): the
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
    RunG base a P 0x12a6 (Wmid a P) (fun _ _ => viewN a P) 0x12ac (Wmid a P) (fun _ _ => viewJ a P) 3 := by
  exact RunG.ofQ (fun e m g => by
    refine RQ.weaken (((
      q1 (mvR at_b6 (by img) (by decide) rfl (by decide) rfl)).trans
      (q1 (mvR at_b8 (by img) (by decide) rfl (by decide) rfl))).trans
      (q1 (mvR at_ba (by img) (by decide) rfl (by decide) rfl))) ?_
    unfold viewJ callL viewN coreS fixN; wk) (le_refl _)

/-- The instruction bound of the code before the call. -/
def preSteps (P : Pub) : Nat := 18 + (9 + (5 * P.idx + 1) + 8 + 21) + 3

theorem toCall (base : Addr) (a : Args) (P : Pub) :
    RunG base a P 0x11f0 (fun _ _ => []) (fun e _ => view0 a e.cpu) 0x12ac (Wmid a P) (fun _ _ => viewJ a P)
      (preSteps P) := by
  have mid : RunG base a P 0x1218 W0 (fun _ _ => viewM a P) 0x12a6 (Wmid a P) (fun _ _ => viewN a P)
      (9 + (5 * P.idx + 1) + 8 + 21) := by
    by_cases h1 : P.mode = modeFixed
    · exact (fixed base a P h1).mono (by omega)
    by_cases h2 : P.mode = modeVariable
    · exact (variableMode base a P h2).mono (by omega)
    · exact (fields base a P h1 h2).mono (by omega)
  exact ((pre base a P).trans mid).trans (join base a P)

end Ssz.RISCV64.ssz_child_level
