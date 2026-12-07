import SszProofs.RISCV64.ssz_decode_value.PathB10
import SszProofs.RISCV64.ssz_decode_value.PubA4
import SszProofs.RISCV64.ssz_decode_value.PubGBm

/-! Group B for two calls (public trace): the pieces of `COPY_IN` as single-call runs with explicit
access lists: the setup in measure mode (`cpPreM`) and in write mode (`cpPreW`), one turn of the
byte loop (`cpStep`), and its exit (`cpEnd`). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

attribute [local irreducible] Ssz.Layout.readLE Ssz.Layout.u64At nxA

section
variable {C : Call} (g : Good C) {N : Nat} {d l : Reg} (L : CopyIn N d l)
include g L

/-- `COPY_IN` in measure mode (`ctx.write = 0`): load, branch out. -/
theorem cpPreM {R : Regs} (h0 : R 0 = none) (h16 : R 16 = none) {c src n : Nat}
    (h9 : R 9 = some (ofN C.a.ctx)) {st : DState} (w0 : ctxWrite C.m C.a.ctx = 0)
    (hw : writes C.m C.a = false) :
    RunC C N R (fun mem => Frm C mem ∧ Cur C st mem) (N + 0x22) R (cpM C st c src n) 2 := by
  have sp := L.span
  have ev := L.even
  have sm := L.small
  have S1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := R) (M := fun mem => Frm C mem ∧ Cur C st mem)
    (vb := ofN C.a.ctx) (val := ofN (ctxWrite C.m C.a.ctx)) L.l0 (by omega) (by omega) (by decide) h9
    (g.ctxAl (k := 16) (by decide) (by decide)) (g.roR (g.ctxRO (k := 16) (by decide)))
    (fun mem h => g.wrRd h.1)) (g.roQ (g.ctxRO (k := 16) (by decide)))
  have keep16 : ∀ x v, R x = some v →
      Function.update (Function.update R 16 (some (ofN (ctxWrite C.m C.a.ctx)))) 0 (some 0) x = some v := by
    intro x v hx
    have e1 := upd_keep (w := ofN (ctxWrite C.m C.a.ctx)) h16 x v hx
    exact upd_keep (w := 0) (by rw [Function.update_of_ne (by decide)]; exact h0) x v e1
  have S2 := RunC.snoc S1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := N + 0x22)
    (vx := ofN (ctxWrite C.m C.a.ctx)) (vy := 0) L.l1 (by omega) (by omega)
    (by rw [Function.update_of_ne (by decide), Function.update_self])
    (by rw [Function.update_self]) (by rw [w0]; decide) (pcAdd (k := 0x1e) (by omega)))))
  refine S2.mono (fun _ _ h => h) (fun _ h => h) keep16 ?_
  intro mem ⟨F, cu⟩
  exact ⟨F, cu.measure hw rfl rfl⟩

/-- `COPY_IN` in write mode up to the byte loop. -/
theorem cpPreW {R : Regs} (h0 : R 0 = none) (h16 : R 16 = none) (h29 : R 29 = none) (h30 : R 30 = none)
    (h31 : R 31 = none) (d16 : d ≠ 16) (d0 : d ≠ 0) (l29 : l ≠ 29) (l30 : l ≠ 30) (l16 : l ≠ 16)
    {c src n : Nat} (h9 : R 9 = some (ofN C.a.ctx)) (h7 : R 7 = some (ofN src)) (hd : R d = some (ofN c))
    (hl : R l = some (ofN n)) {st : DState} (w1 : ctxWrite C.m C.a.ctx = 1) :
    RunC C N R (fun mem => Frm C mem ∧ Cur C st mem) (N + 14) (cpV R c src n 0) (cpM C st c src 0) 5 := by
  have sp := L.span
  have ev := L.even
  have sm := L.small
  have S1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := R) (M := fun mem => Frm C mem ∧ Cur C st mem)
    (vb := ofN C.a.ctx) (val := ofN (ctxWrite C.m C.a.ctx)) L.l0 (by omega) (by omega) (by decide) h9
    (g.ctxAl (k := 16) (by decide) (by decide)) (g.roR (g.ctxRO (k := 16) (by decide)))
    (fun mem h => g.wrRd h.1)) (g.roQ (g.ctxRO (k := 16) (by decide)))
  have keep16 : ∀ x v, R x = some v →
      Function.update (Function.update R 16 (some (ofN (ctxWrite C.m C.a.ctx)))) 0 (some 0) x = some v := by
    intro x v hx
    have e1 := upd_keep (w := ofN (ctxWrite C.m C.a.ctx)) h16 x v hx
    exact upd_keep (w := 0) (by rw [Function.update_of_ne (by decide)]; exact h0) x v e1
  have S2 := RunC.snoc S1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF
    (vx := ofN (ctxWrite C.m C.a.ctx)) (vy := 0) L.l1 (by omega) (by omega)
    (by rw [Function.update_of_ne (by decide), Function.update_self])
    (by rw [Function.update_self]) (by rw [w1]; decide))))
  have S2' : RunC C N R (fun mem => Frm C mem ∧ Cur C st mem) (N + 8) R
      (fun mem => Frm C mem ∧ Cur C st mem) 2 :=
    S2.mono (fun _ _ h => h) (fun _ h => h) keep16 (fun _ h => h)
  have S3 := RunC.snoc S2' (RunC.f1 (ssz_encode_value.E.mv (vy := ofN c) L.l2 (by omega) (by omega)
    (by decide) hd))
  have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.mv (vy := ofN src) L.l3 (by omega) (by omega)
    (by decide) (by rw [Function.update_of_ne (by decide)]; exact h7)))
  have S5 := RunC.snoc S4 (RunC.f1 (ssz_encode_value.E.mv (vy := ofN n) L.l4 (by omega) (by omega)
    (by decide) (by rw [Function.update_of_ne l30, Function.update_of_ne l29]; exact hl)))
  refine S5.mono (fun _ _ h => h) (fun _ h => h) (fun _ _ h => h) ?_
  intro mem ⟨F, cu⟩
  refine ⟨F, cu.ext rfl rfl fun x => ?_⟩
  show lastStore (st.writes ++ [(c, bytesAt C.m src 0)]) x = lastStore st.writes x
  rw [lastStore_copy, if_neg (by omega)]

/-- One turn of the byte loop. -/
theorem cpStep {R : Regs} (h0 : R 0 = none) (h16 : R 16 = none) (hw : writes C.m C.a = true)
    {st : DState} {c src n : Nat} (hn : n < 2 ^ 64) (j : Nat) (hjn : j < n) (hcj : c + j < 2 ^ 64)
    (hX : VR C (ofN (c + j))) (hs : pos C.m C.a ≤ src + j ∧ src + j < endAddr C.m C.a) :
    RunC C (N + 14) (cpV R c src n j) (cpM C st c src j) (N + 14) (cpV R c src n (j + 1))
      (cpM C st c src (j + 1)) 7 := by
  have sp := L.span
  have ev := L.even
  have sm := L.small
  obtain ⟨hs1, hs2⟩ := hs
  have B0 : RunC C (N + 14) (cpV R c src n j) (cpM C st c src j) (N + 18) (cpV R c src n j)
      (cpM C st c src j) 1 :=
    (RunC.zero (RunC.f1 (ssz_encode_value.E.brF (vx := ofN (n - j)) (vy := 0) L.l5 (by omega) (by omega)
      (by rw [Function.update_of_ne (by decide)]; exact cpV_31 R c src n j) (by rw [Function.update_self])
      (by
        rw [o0, tk_eq (by omega) (by decide)]
        simp only [decide_eq_false_iff_not]; omega)))).mono
    (fun _ _ h => h) (fun _ h => h) (upd_keep (cpV_0 h0 c src n j)) (fun _ h => h)
  have B1 := RunC.snoc B0 (RunC.f2 (ssz_encode_value.E.lbu (vb := ofN (src + j))
    (val := (C.m (ofN (src + j))).zeroExtend 64)
    L.l6 (by omega) (by omega) (by decide) (cpV_30 R c src n j)
    (by rw [add0]; exact g.encR1 hs1 hs2)
    (fun mem h => by rw [add0, g.encRd h.1 hs1 hs2])) (by rw [add0]; exact g.encQ hs1 hs2))
  have hW : writable C.m C.a (ofN (c + j)) := wOf hw hX
  have B2 := RunC.snoc B1 (RunC.f2 (ssz_encode_value.E.sb (M' := cpM C st c src (j + 1))
    (vb := ofN (c + j)) (vr := (C.m (ofN (src + j))).zeroExtend 64)
    L.l7 (by omega) (by omega) (by rw [Function.update_of_ne (by decide)]; exact cpV_29 R c src n j)
    (by rw [Function.update_self])
    (by rw [add0]; exact (g.adm.writePerm _ hW).2)
    (fun mem h => by rw [add0, ze8]; exact cpM_step g hw hcj hX h))
    (Footprint.ok_write _ _ fun i hi _ _ => by
      have : i = 0 := by simp [Width.bytes] at hi; omega
      subst this
      rw [BitVec.add_zero, add0]; exact hW))
  have B3 := RunC.snoc B2 (RunC.f1 (ssz_encode_value.E.addi (v := ofN (c + j)) (val := ofN (c + (j + 1)))
    L.l8 (by omega) (by omega) (by decide)
    (by rw [Function.update_of_ne (by decide)]; exact cpV_29 R c src n j)
    (by rw [← Nat.add_assoc]; exact addN _ 1)))
  have B4 := RunC.snoc B3 (RunC.f1 (ssz_encode_value.E.addi (v := ofN (src + j)) (val := ofN (src + (j + 1)))
    L.l9 (by omega) (by omega) (by decide)
    (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact cpV_30 R c src n j)
    (by rw [← Nat.add_assoc]; exact addN _ 1)))
  have B5 := RunC.snoc B4 (RunC.f1 (ssz_encode_value.E.addi (v := ofN (n - j)) (val := ofN (n - (j + 1)))
    L.l10 (by omega) (by omega) (by decide)
    (by
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      exact cpV_31 R c src n j)
    (by rw [decN (by omega) (by omega), Nat.sub_sub])))
  have B6 := RunC.snoc B5 (RunC.f1 (ssz_encode_value.E.jump (T := N + 14) L.l11 (by omega) (by omega)
    (by
      have := pcBack 0xffffffffffffffee (N := N + 32) (k := 18) (by decide) (by decide) (by omega) (by omega)
      rw [show N + 32 - 18 = N + 14 by omega] at this
      exact this)))
  exact B6.mono (fun _ _ h => h) (fun _ h => h) (cpV_step h16 c src n j _) (fun _ h => h)

/-- The exit of the byte loop. -/
theorem cpEnd {R : Regs} (h0 : R 0 = none) {st : DState} {c src n : Nat} :
    RunC C (N + 14) (cpV R c src n n) (cpM C st c src n) (N + 0x22) (cpV R c src n n) (cpM C st c src n) 1 := by
  have sp := L.span
  have ev := L.even
  have sm := L.small
  exact (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := N + 0x22) (vx := ofN (n - n)) (vy := 0) L.l5
    (by omega) (by omega)
    (by rw [Function.update_of_ne (by decide)]; exact cpV_31 R c src n n) (by rw [Function.update_self])
    (by rw [Nat.sub_self]; decide) (pcAdd (k := 0x14) (by omega))))).mono
    (fun _ _ h => h) (fun _ h => h) (upd_keep (cpV_0 h0 c src n n)) (fun _ h => h)

end

section
variable {C : Call} {N : Nat} {d l : Reg}

theorem cpPreM_u (g : Good C) (L : CopyIn N d l) {R : Regs} (h0 : R 0 = none) (h16 : R 16 = none) {c src n : Nat}
    (h9 : R 9 = some (ofN C.a.ctx)) {st : DState} (w0 : ctxWrite C.m C.a.ctx = 0)
    (hw : writes C.m C.a = false) :
    RunCU C N R (fun mem => Frm C mem ∧ Cur C st mem) (N + 0x22) R (cpM C st c src n) 2 :=
  cpPreM g L h0 h16 h9 w0 hw

theorem cpPreW_u (g : Good C) (L : CopyIn N d l) {R : Regs} (h0 : R 0 = none) (h16 : R 16 = none)
    (h29 : R 29 = none) (h30 : R 30 = none)
    (h31 : R 31 = none) (d16 : d ≠ 16) (d0 : d ≠ 0) (l29 : l ≠ 29) (l30 : l ≠ 30) (l16 : l ≠ 16)
    {c src n : Nat} (h9 : R 9 = some (ofN C.a.ctx)) (h7 : R 7 = some (ofN src)) (hd : R d = some (ofN c))
    (hl : R l = some (ofN n)) {st : DState} (w1 : ctxWrite C.m C.a.ctx = 1) :
    RunCU C N R (fun mem => Frm C mem ∧ Cur C st mem) (N + 14) (cpV R c src n 0) (cpM C st c src 0) 5 :=
  cpPreW g L h0 h16 h29 h30 h31 d16 d0 l29 l30 l16 h9 h7 hd hl w1

theorem cpStep_u (g : Good C) (L : CopyIn N d l) {R : Regs} (h0 : R 0 = none) (h16 : R 16 = none)
    (hw : writes C.m C.a = true)
    {st : DState} {c src n : Nat} (hn : n < 2 ^ 64) (j : Nat) (hjn : j < n) (hcj : c + j < 2 ^ 64)
    (hX : VR C (ofN (c + j))) (hs : pos C.m C.a ≤ src + j ∧ src + j < endAddr C.m C.a) :
    RunCU C (N + 14) (cpV R c src n j) (cpM C st c src j) (N + 14) (cpV R c src n (j + 1))
      (cpM C st c src (j + 1)) 7 := cpStep g L h0 h16 hw hn j hjn hcj hX hs

theorem cpEnd_u (g : Good C) (L : CopyIn N d l) {R : Regs} (h0 : R 0 = none) {st : DState} {c src n : Nat} :
    RunCU C (N + 14) (cpV R c src n n) (cpM C st c src n) (N + 0x22) (cpV R c src n n) (cpM C st c src n) 1 :=
  cpEnd g L h0

end

extract_lists cpPreM_u as cpPreM_acc
extract_lists cpPreW_u as cpPreW_acc
extract_lists cpStep_u as cpStep_acc
extract_lists cpEnd_u as cpEnd_acc

end Ssz.RISCV64.ssz_decode_value
