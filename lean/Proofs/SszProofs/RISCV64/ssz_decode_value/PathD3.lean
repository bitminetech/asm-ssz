import SszProofs.RISCV64.ssz_decode_value.PathD2
import SszProofs.RISCV64.ssz_decode_value.SelfCall3

/-! **Group D** (`groupD`): label 30 for a container. The run 0x1668 → 0x1684 (`dPre`), the
self call at 0x1684 (`dCall`), then `bnez a0` at 0x1688: a refusal goes to 280 (`dErr`); on
acceptance `li s9, 1`, the `PartRef` store when `ctx.write` is 1, `j 288` (`dOk`). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem kL_ge (C : Call) (k : Nat) (hk : k ≤ 2 ^ 70) : stepsFor (rank C.m C.a - 1) + k ≤ kL C := by
  have := stepsFor_pred (rank_pos C.m C.a) k hk
  unfold kL bodyBudget stepBound; omega

theorem ofN_ne0 {c : Nat} (h0 : c ≠ 0) (h : c < 2 ^ 64) : ofN c ≠ 0 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [toNat_ofN_small h] at this
  exact h0 this

section
variable {C : Call} (g : Good C)
include g

theorem Good.dCall (hHR : HoldsOfResult) (d : DFacts C) :
    RunP C 0x1684 (VD C) (CallM C (tD C) (scope C.m C.a) (st0 C) (fun _ => True)) 0x1688
      (callView (VD C) (codeOf (childOf C (nodeIndex C.m C.a) (tD C) (scope C.m C.a) (st0 C))))
      (AfterM C (childOf C (nodeIndex C.m C.a) (tD C) (scope C.m C.a) (st0 C)) (fun _ => True))
      (1 + stepsFor (rank C.m C.a - 1)) :=
  g.selfCallAny hHR (N := 0x1684) at_144 (by have := span_ge; omega) (by decide) (by decide) d.call
    (fun hw => writeCallF_nil g.ent hw d.call rfl) ⟨d.nx, show formNested < 2 ^ 64 by unfold formNested; omega, d.sc⟩ d.ps
    (fun _ => ⟨d.nx, d.nx⟩) (fun _ _ _ h => h) rfl rfl (by rw [← g.node_eq.1]; rfl) rfl rfl

theorem Good.dErr (c : Nat) (hc : c ≠ 0 ∧ c < 2 ^ 64) :
    RunC C 0x1688 (callView (VD C) c) (AfterM C (.error c) (fun _ => True)) 0x1cbe (viewErr C c) (Frm C) 1 := by
  have hsp := span_ge
  have T := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (callView (VD C) c) 0 (some 0))
    (M := AfterM C (.error c) (fun _ => True)) (T := 0x1cbe) at_148 (by omega) (by decide) rfl rfl
    (by simp only [Branch.taken, bne_iff_ne, ne_eq]; exact ofN_ne0 hc.1 hc.2) (by decide)))
  exact T.mono (fun _ _ h => h) (fun _ h => h) (by unfold viewErr keep; wkr) (fun _ h => h.1)

theorem Good.dOk (hPB : PartBase) (d : DFacts C) (st1 : DState) :
    RunC C 0x1688 (callView (VD C) 0) (AfterM C (.ok st1) (fun _ => True)) 0x1c62 (viewOk C)
      (fun mem => Frm C mem ∧ Cur C (st1.store (partRefWrite (sl C).p (next C.m C.a) (sl C).b 1)) mem) 8 := by
  have hsp := span_ge
  have T1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (callView (VD C) 0) 0 (some 0))
    (M := AfterM C (.ok st1) (fun _ => True)) at_148 (by omega) (by decide) rfl rfl (by decide)))
  have T2 := RunC.snoc T1 (RunC.f1 (ssz_encode_value.E.li at_14c (by omega) (by decide) (by decide)))
  have hcw : C.e.cpu.mem.read64 (ofN C.a.ctx + 0x10) = ofN (ctxWrite C.m C.a.ctx) := g.ctxW
  have T3 := RunC.snoc T2 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (ctxWrite C.m C.a.ctx)) at_14e (by omega)
    (by decide) (by decide) rfl (g.ctxAl (k := 16) (by decide) (by decide)) (g.roR (g.ctxRO (k := 16) (by decide)))
    (fun mem h => (g.roKeep64 h.1 (g.ctxRO (k := 16) (by decide))).trans hcw)) (g.roQ (g.ctxRO (k := 16) (by decide))))
  rcases g.ctxW01 with h0 | h1
  · have hw : writes C.m C.a = false := by
      cases e : writes C.m C.a
      · rfl
      · rw [g.writes_iff, h0] at e; exact absurd e (by decide)
    have T4 := RunC.snoc T3 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x16a2) at_152 (by omega) (by decide)
      rfl rfl (by rw [h0]; decide) (by decide))))
    have T5 := RunC.snoc T4 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1c62) at_162 (by omega) (by decide) (by decide)))
    refine (T5.mono (fun _ _ h => h) (fun _ h => h) (by unfold viewOk keep; wkr) ?_).le (by omega)
    intro mem h
    have cu := h.2.1 st1 rfl
    exact ⟨h.1, cu.pos, cu.next, fun e => absurd e (by rw [hw]; decide), fun e => absurd e (by rw [hw]; decide), fun e => absurd e (by rw [hw]; decide)⟩
  · have hw : writes C.m C.a = true := g.writes_iff.mpr h1
    obtain ⟨p8, p16, hX, hC⟩ := g.partBytes d hw
    have hb : (sl C).b ≤ next C.m C.a :=
      hPB C.m C.a g.ent hw d.pl (by rw [g.nd_eq]; exact d.s0)
    have T4 := RunC.snoc T3 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF at_152 (by omega) (by decide)
      rfl rfl (by rw [h1]; decide))))
    have T5 := RunC.snoc T4 (RunC.f1 (ssz_encode_value.E.sub (val := ofN (next C.m C.a - (sl C).b)) at_156 (by omega)
      (by decide) (by decide) rfl rfl (sub_ofN hb d.nx)))
    have hX' : ∀ i < 8, writable C.m C.a (ofN (sl C).p + 0x0 + ofN i) := fun i hi => by
      rw [MerkleRec.addZ, ← BitVec.ofNat_add]; exact hX i (by omega)
    have hX8 : ∀ i < 8, writable C.m C.a (ofN (sl C).p + 0x8 + ofN i) := fun i hi => by
      rw [show (0x8 : Addr) = ofN 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact hX (8 + i) (by omega)
    have T6 := RunC.snoc T5 (RunC.f2 (ssz_encode_value.E.sd
      (M' := fun mem => ∃ m0, (Frm C m0 ∧ Cur C st1 m0) ∧ mem = m0.write64 (ofN (sl C).p) (ofN (next C.m C.a - (sl C).b)))
      at_15a (by omega) (by decide) rfl rfl
      (by rw [MerkleRec.addZ, toNat_ofN_small d.p64]; exact p8)
      (Ssz.RISCV64.Bytes.canWrite_of_bytes _ _ _ fun i hi => (g.adm.writePerm _ (hX' i hi)).2)
      (fun mem h => ⟨mem, ⟨h.1, h.2.1 st1 rfl⟩, by rw [MerkleRec.addZ]⟩))
      (Footprint.ok_write _ _ fun i hi _ _ => hX' i (by simpa [Width.bytes] using hi)))
    have T7 := RunC.snoc T6 (RunC.f2 (ssz_encode_value.E.sd
      (M' := fun mem => Frm C mem ∧ Cur C (st1.store (partRefWrite (sl C).p (next C.m C.a) (sl C).b 1)) mem)
      at_15e (by omega) (by decide) rfl rfl
      (by
        rw [show (0x8 : Addr) = ofN 8 from rfl, ← BitVec.ofNat_add, toNat_ofN_small (by omega)]
        omega)
      (Ssz.RISCV64.Bytes.canWrite_of_bytes _ _ _ fun i hi => (g.adm.writePerm _ (hX8 i hi)).2)
      (fun mem h => by
        obtain ⟨m0, ⟨F, cu⟩, e⟩ := h
        subst e
        exact g.partStore (p := (sl C).p) (v := next C.m C.a - (sl C).b) (c := 1) hw p16 (by have := d.nx; omega)
          (by decide) hX hC F cu))
      (Footprint.ok_write _ _ fun i hi _ _ => hX8 i (by simpa [Width.bytes] using hi)))
    have T8 := RunC.snoc T7 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1c62) at_162 (by omega) (by decide) (by decide)))
    exact T8.mono (fun _ _ h => h) (fun _ h => h) (by unfold viewOk keep; wkr) (fun _ h => h)

end

/-- **Group D** (with per-state runs), from the two hypotheses of the call. -/
theorem groupD (hHR : HoldsOfResult) (hEP : CallErrPos) : GroupDP := by
  intro C g h30 hk
  have d := g.dFacts h30 hk
  unfold Out30P
  rw [d.stA]
  have hv : decPart (D C.m C.a) C.m (childOf C) (nodeIndex C.m C.a) (nd C) (rA C) (bA C) (scope C.m C.a)
      (endAddr C.m C.a) (st0 C) =
      (match childOf C (nodeIndex C.m C.a) (tD C) (scope C.m C.a) (st0 C) with
        | .error code => .error code
        | .ok st1 => .ok (st1.store (partRefWrite (sl C).p (next C.m C.a) (sl C).b 1))) := by
    unfold decPart; rw [if_pos hk, d.rA, d.bA]; rfl
  rw [hv]
  have pre := RunP.ofC (g.dPre d hk)
  have cl := g.dCall hHR d
  have hkl := kL_ge C 30 (by norm_num)
  rcases hW : childOf C (nodeIndex C.m C.a) (tD C) (scope C.m C.a) (st0 C) with c | st1
  · rw [hW] at cl
    obtain ⟨c0, c64⟩ := hEP C.m C.a _ _ _ _ c g.ent d.call (by rw [← childOf_eq]; exact hW)
    refine ⟨fun st h => by simp at h, fun c' h => ?_⟩
    simp only [Except.error.injEq] at h
    subst h
    exact ⟨c64, ((pre.trans cl).trans (RunP.ofC (g.dErr c ⟨c0, c64⟩))).le (by omega)⟩
  · rw [hW] at cl
    refine ⟨fun st h => ?_, fun c' h => by simp at h⟩
    simp only [Except.ok.injEq] at h
    subst h
    exact ((pre.trans cl).trans (RunP.ofC (g.dOk partBase d st1))).le (by omega)

end Ssz.RISCV64.ssz_decode_value
