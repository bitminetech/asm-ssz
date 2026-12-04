import SszProofs.ARM64.ssz_child_level.Var
import SszProofs.ARM64.ssz_child_level.Cont
import SszProofs.ARM64.ssz_child_level.Call

/-!
The values of a call of `ssz_child_level` from its entry state `s` (text offset
624), read in the memory after ENTER (`m0`): the arguments, the index, the
mode, the child slot and the child's `TypeNode`, the memory at the BL
(`memBl`), the events up to the BL (`preTr`), and the write sets: `W0` (the
callee's `Slot` at SP + 96 and the child `Level`) and `W` (also the walk fields
of `level`).
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level

set_option maxRecDepth 100000

/-- The state after ENTER and its memory. -/
abbrev s0 (s : State) : State := enterState s 128
abbrev m0 (s : State) : Memory := (s0 s).mem
abbrev S0 (s : State) : BitVec 64 := (s0 s).sp

/-- The arguments `ctx`, `level`, `index`, `child`. -/
abbrev cC (s : State) : BitVec 64 := (s0 s).readReg64 (.gpr 0#5)
abbrev cL (s : State) : BitVec 64 := (s0 s).readReg64 (.gpr 1#5)
abbrev cX (s : State) : BitVec 64 := (s0 s).readReg64 (.gpr 2#5)
abbrev cH (s : State) : BitVec 64 := (s0 s).readReg64 (.gpr 3#5)

/-- The index and the mode. -/
abbrev cI (s : State) : BitVec 64 := (m0 s).read64 (cX s + 0#64)
abbrev cM (s : State) : BitVec 64 := (m0 s).read64 (cL s + 0#64)

/-- The fixed-mode child address `b + index × c`. -/
abbrev fP (s : State) : BitVec 64 := (m0 s).read64 (cL s + 24#64) + cI s * (m0 s).read64 (cL s + 32#64)

/-- The field found in POSITIONS mode: the first record whose position is the index. -/
def posIdx (s : State) : Option Nat :=
  scanK (m0 s) (cI s) ((m0 s).read64 (cN (m0 s) (cL s) + 8#64)).toNat (r0Of (m0 s) (cL s) (cC s))

/-- Its field record. -/
def posR (s : State) : BitVec 64 :=
  r0Of (m0 s) (cL s) (cC s) + BitVec.ofNat 64 (32 * (posIdx s).getD 0)

/-- The child slot (`p`, `b`, `form`) and the child's `TypeNode` (X1 at the BL). -/
def slotP (s : State) : BitVec 64 :=
  if cM s = 1#64 then fP s else if cM s = 2#64 then varV (m0 s) (cL s) (cI s)
  else if cM s = 4#64 then rP (m0 s) (cL s) (posR s) else cP (m0 s) (cL s) (cC s) (cI s)
def slotB (s : State) : BitVec 64 :=
  if cM s = 1#64 then fP s else if cM s = 2#64 then varV (m0 s) (cL s) (cI s) else cB (m0 s) (cL s)
def slotF (s : State) : BitVec 64 := if cM s = 1#64 then 0#64 else if cM s = 2#64 then 1#64 else 0#64
def argA (s : State) : BitVec 64 :=
  if cM s = 1#64 then (m0 s).read64 (cL s + 16#64) else if cM s = 2#64 then (m0 s).read64 (cL s + 16#64)
  else if cM s = 4#64 then rA (m0 s) (cC s) (posR s)
  else cA (m0 s) (cL s) (cC s) (cI s)

/-- The memory before the slot stores: the walk fields written in variable mode. -/
def memW (s : State) : Memory :=
  if cM s = 1#64 then m0 s
  else if cM s = 2#64 then ((m0 s).write64 (cL s + 64#64) (cI s)).write64 (cL s + 72#64) (varV (m0 s) (cL s) (cI s))
  else m0 s

/-- The memory at the BL. -/
def memBl (s : State) : Memory :=
  (((memW s).write64 (S0 s + 96#64) (slotP s)).write64 (S0 s + 104#64) (slotB s)).write64 (S0 s + 112#64) (slotF s)

/-- The events of the mode paths, 672 to 908 (the events of the scan end at 936 when no field is found). -/
def modeTr (base : BitVec 64) (s : State) : List Event :=
  if cM s = 1#64 then fieldsTrace base (S0 s) (cL s) (fP s)
  else if cM s = 2#64 then [pev base 672 (S0 s), pev base 676 (S0 s)] ++ varTr base (S0 s) (cL s) (cI s) (m0 s)
  else if cM s = 4#64 then [pev base 672 (S0 s), pev base 676 (S0 s)] ++ posTr base (S0 s) (cL s) (cC s) (cI s) (m0 s)
  else [pev base 672 (S0 s), pev base 676 (S0 s)] ++ contTr base (S0 s) (cL s) (cC s) (cI s) (m0 s)

/-- The events from the entry up to the BL. -/
def preTr (base : BitVec 64) (s : State) : List Event :=
  enterTrace base 624 s.sp 128 ++ proTrace base (S0 s) (cL s) (cX s) ++ modeTr base s ++ argTrace base (S0 s)

/-- The write sets. -/
def W0 (s : State) (p : BitVec 64) : Prop := Within (S0 s + 96#64) 24 p ∨ Within (cH s) 80 p
def W (s : State) (p : BitVec 64) : Prop := W0 s p ∨ Within (cL s + 64#64) 16 p

/-- Only X18 is held fixed by `Ctx`; LEAVE restores X19 to X30 from the frame. -/
def F18 (n : Nat) : Bool := n == 18

end Ssz.ARM64.ssz_child_level
