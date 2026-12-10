import SszProofs.RISCV64.ssz_decode_value.PathC0

/-! Group C, label 20 before the loop (0x1620 → 0x163c): the scope check (refusal 201,
`SCOPE`, `c20Scope`), then `NODE s8` of the element, `s9 := length`, `s10 := p` (`c20Pre`). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.ssz_decode_value.PathE (en eAddr nodeWords)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {C : Call} (g : Good C)
include g

/-- Scope ≠ `ssz_size`: `bne s7, t1` to 0x1c84, refusal 201 (`SCOPE` = 2). -/
theorem Good.c20Scope (cf : CF C) (h : scope C.m C.a ≠ (nd C).sszSize) :
    RunC C 0x1620 (V20 C) (MLc C (st0 C)) 0x1cbe (viewErr C 2) (Frm C) 3 := by
  have hs := span_ge
  have B := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := V20 C) (M := MLc C (st0 C)) (T := 0x1c84) at_e0
    (by omega) (by decide) rfl rfl (by rw [tkF_ne cf.sc64 cf.ssz64]; simp [h]) (by decide))
  have Rf := PathE.refuse (C := C) (R := V20 C) (M := MLc C (st0 C)) (c := 2) at_744 at_746 (by omega) (by decide)
    (by decide) (by unfold V20 keep; wkrF) (fun _ h => h.1)
  exact B.trans Rf

theorem Good.ctxNodesC : u64At C.m (C.a.ctx + 0) = C.a.desc + (D C.m C.a).nodesOffset := by
  rw [Nat.add_zero]; exact PathE.ctxNodes_eq g

/-- Scope = `ssz_size`: 0x1620 → 0x163c, the loop state before the first entry. -/
theorem Good.c20Pre (cf : CF C) (h : scope C.m C.a = (nd C).sszSize) :
    RunC C 0x1620 (V20 C) (MLc C (st0 C)) 0x163c (VLc C 0) (MLc C (st0 C)) 8 := by
  have hs := span_ge
  have hM : ∀ mem, MLc C (st0 C) mem → Frm C mem := fun _ h => h.1
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := V20 C) (M := MLc C (st0 C)) at_e0 (by omega) (by decide)
    rfl rfl (by rw [tkF_ne cf.sc64 cf.ssz64]; simp [h]))
  have R2 := RunC.snoc R1 (PathE.ldArg g (k := 16) at_e4 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  rw [(nodeWords C _).2.1] at R2
  have R3 := RunC.snoc R2 (PathE.ldCtx g (k := 0) at_e8 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  have R4 := RunC.snoc R3 (RunC.f1 (ssz_encode_value.E.li at_ec (by omega) (by decide) (by decide)))
  have R5 := RunC.snoc R4 (RunC.f1 (ssz_encode_value.E.mul (vx := ofN (nd C).element) (vy := 0x48)
    (val := ofN ((nd C).element * 72)) at_f0 (by omega) (by decide) (by decide) rfl rfl
    (by rw [toNat_ofN_small (by have := cf.el64; omega)]; rfl)))
  have hcn := g.ctxNodesC
  have hea : (nd C).element * 72 + u64At C.m (C.a.ctx + 0) = eAddr C := by
    rw [hcn]
    show _ = (D C.m C.a).nodeAddr (nd C).element
    rw [nodeAddr_eq]
    ring
  have R6 := RunC.snoc R5 (RunC.f1 (ssz_encode_value.E.add (vx := ofN ((nd C).element * 72))
    (vy := ofN (u64At C.m (C.a.ctx + 0))) (val := ofN (eAddr C)) at_f4 (by omega) (by decide) (by decide) rfl rfl
    (by rw [← BitVec.ofNat_add, hea])))
  have R7 := RunC.snoc R6 (PathE.ldArg g (k := 8) at_f6 (by omega) (by decide) (by decide) rfl rfl (by decide)
    (by decide) hM)
  rw [(nodeWords C _).1] at R7
  have R8 := RunC.snoc R7 (RunC.f1 (ssz_encode_value.E.mv (vy := ofN (sl C).p) at_fa (by omega) (by decide)
    (by decide) rfl))
  refine R8.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  unfold VLc
  rw [Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
  unfold keep V20
  wkrF

end

end Ssz.RISCV64.ssz_decode_value
