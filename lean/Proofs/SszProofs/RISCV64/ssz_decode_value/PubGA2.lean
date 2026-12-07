import SszProofs.RISCV64.ssz_decode_value.PubGA1

/-! Group A for two calls, part 2: the leaf blocks and the copy blocks with explicit access lists
(`extract_lists`). The copy loop is cut into its pieces: the prefix, one turn, the exit. -/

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

theorem copyL : CopyIn 0x123c 20 6 := ⟨at_bc, at_c0, at_c4, at_c6, at_c8, at_ca, at_ce, at_d2, at_d6, at_d8, at_da,
  at_dc, by have := span_ge; omega, by decide, by decide⟩

section
variable {C : Call} (g : Good C)
include g

/-- The store of `cursor.pos` (0x1238). -/
theorem copySd :
    RunC C 0x1238 (VC C) (M0 C) 0x123c (VC C)
      (fun mem => Frm C mem ∧ Cur C { st0 C with pos := (st0 C).pos + (nd C).sszSize } mem) 1 := by
  have hsp := span_ge
  have hS := g.bounds.1
  have hP0 : (st0 C).pos = pos C.m C.a := rfl
  obtain ⟨hPE, -, hE⟩ := g.encFacts
  exact RunC.f2 (C := C) (ssz_encode_value.E.sd (R := VC C) (M := M0 C)
    (M' := fun mem => Frm C mem ∧ Cur C { st0 C with pos := (st0 C).pos + (nd C).sszSize } mem)
    (vb := cur C) (vr := ofN ((st0 C).pos + (nd C).sszSize)) at_b8 (by omega) (by decide) rfl rfl
    (g.curAl (k := 0) (by decide) (by decide)) (g.curWr (k := 0) (by decide))
    (fun mem h => g.posStore h.1 h.2 (nows _ rfl) _))
    (by have := g.qCur (k := 0) (by decide) true; simpa using this)

/-- The jump `j 288` (0x125e). -/
theorem copyJump {R : Regs} {M : Memory → Prop} :
    RunC C 0x125e R M 0x18a2 R M 1 := by
  have hsp := span_ge
  exact RunC.f1 (C := C) (ssz_encode_value.E.jump (R := R) (M := M) (T := 0x18a2) at_de (by omega) (by decide)
    (pcAdd (k := 0x644) rfl))

variable {N : Nat} {d l : Reg} (L : CopyIn N d l)
include L

/-- The copy in measure mode: `ld`, `beqz` (taken). -/
theorem copyInM {R : Regs} (h0 : R 0 = none) (h16 : R 16 = none)
    (h9 : R 9 = some (ofN C.a.ctx)) {st : DState} {c src n : Nat} (w0 : ctxWrite C.m C.a.ctx = 0) :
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
  have hw : writes C.m C.a = false := by
    cases e : writes C.m C.a
    · rfl
    · rw [g.writes_iff, w0] at e; exact absurd e (by decide)
  have S2 := RunC.snoc S1 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := N + 0x22)
    (vx := ofN (ctxWrite C.m C.a.ctx)) (vy := 0) L.l1 (by omega) (by omega)
    (by rw [Function.update_of_ne (by decide), Function.update_self])
    (by rw [Function.update_self]) (by rw [w0]; decide) (pcAdd (k := 0x1e) (by omega)))))
  refine (S2.mono (fun _ _ h => h) (fun _ h => h) keep16 ?_)
  intro mem ⟨F, cu⟩
  exact ⟨F, cu.measure hw rfl rfl⟩

/-- The copy in write mode, up to the byte loop: `ld`, `beqz` (not taken), three `mv`. -/
theorem copyPre {R : Regs} (h0 : R 0 = none) (h16 : R 16 = none) (h29 : R 29 = none) (h30 : R 30 = none)
    (h31 : R 31 = none) (l29 : l ≠ 29) (l30 : l ≠ 30)
    {c src n : Nat} (h9 : R 9 = some (ofN C.a.ctx)) (h7 : R 7 = some (ofN src)) (hd : R d = some (ofN c))
    (hl : R l = some (ofN n)) {st : DState} (w1 : ctxWrite C.m C.a.ctx = 1) (d16 : d ≠ 16) (d0 : d ≠ 0) :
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
theorem copyIter {R : Regs} (h0 : R 0 = none) (h16 : R 16 = none) (hw : writes C.m C.a = true)
    {st : DState} {c src n j : Nat} (hn : n < 2 ^ 64) (hfit : c + n ≤ 2 ^ 64) (hjn : j < n)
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
    (fun mem h => by rw [add0, ze8]; exact cpM_step g hw (by omega) hX h))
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
theorem copyExit {R : Regs} (h0 : R 0 = none) {st : DState} {c src n : Nat} :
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

/-- The hypotheses of the copy loop, from the accepted leaf walk. -/
theorem copyHW {C : Call} (g : Good C) (hs : (nd C).sszSize ≠ 0) (hin : inner C = .ok (stL C))
    (hE : (st0 C).pos + (nd C).sszSize ≤ endAddr C.m C.a) (hw : writes C.m C.a = true) :
    (sl C).p + (nd C).sszSize ≤ 2 ^ 64 ∧ (∀ j < (nd C).sszSize, VR C (ofN ((sl C).p + j))) ∧
      ∀ j < (nd C).sszSize, pos C.m C.a ≤ (st0 C).pos + j ∧ (st0 C).pos + j < endAddr C.m C.a := by
  have hS := g.bounds.1
  have hst := g.okStores hin hw ((sl C).p, bytesAt C.m (st0 C).pos (nd C).sszSize)
    (by simp [stL, DState.store])
  simp only [bytesAt_size] at hst
  refine ⟨?_, fun j hj => (hst ((sl C).p + j) (by omega) (by omega)).2, fun j hj => ⟨by have : (st0 C).pos = pos C.m C.a := rfl; omega, by omega⟩⟩
  have := (hst ((sl C).p + ((nd C).sszSize - 1)) (by omega) (by omega)).1
  omega

section
variable {C : Call}

theorem leafScope_u (g : Good C) (h1 : scope C.m C.a ≠ (nd C).sszSize) :
    ∃ A t cs, t ≤ 3 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x11f0 (V3 C) (M0 C) 0x18fe (viewErr C 2) (Frm C) A t cs :=
  leafScope g h1

theorem leafPre_u (g : Good C) (h1 : scope C.m C.a = (nd C).sszSize) :
    ∃ A t cs, t ≤ 4 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x11f0 (V3 C) (M0 C) 0x1200 (W2 C) (M0 C) A t cs :=
  leafPre g h1

theorem leafTrunc_u (g : Good C) (h2 : endAddr C.m C.a < (st0 C).pos + (nd C).sszSize) :
    ∃ A t cs, t ≤ 3 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x1200 (W2 C) (M0 C) 0x18fe (viewErr C 5) (Frm C) A t cs :=
  leafTrunc g h2

theorem leafPre2_u (g : Good C) (h2 : ¬endAddr C.m C.a < (st0 C).pos + (nd C).sszSize) :
    ∃ A t cs, t ≤ 3 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x1200 (W2 C) (M0 C) 0x120a (W4 C) (M0 C) A t cs :=
  leafPre2 g h2

theorem boolBad_u (g : Good C) (hb : (nd C).kind = kindBoolean) (hs : (nd C).sszSize ≠ 0) (hPS : (st0 C).pos + (nd C).sszSize ≤ endAddr C.m C.a) (h3 : 1 < (byteAt C.m (st0 C).pos).toNat) :
    ∃ A t cs, t ≤ 6 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x120a (W4 C) (M0 C) 0x18fe (viewErr C 16) (Frm C) A t cs :=
  boolBad g hb hs hPS h3

theorem boolOk_u (g : Good C) (hb : (nd C).kind = kindBoolean) (hs : (nd C).sszSize ≠ 0) (hPS : (st0 C).pos + (nd C).sszSize ≤ endAddr C.m C.a) (h3 : ¬1 < (byteAt C.m (st0 C).pos).toNat) :
    ∃ A t cs, t ≤ 5 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x120a (W4 C) (M0 C) 0x1238 (VC C) (M0 C) A t cs :=
  boolOk g hb hs hPS h3

theorem notBool_u (g : Good C) (hb : (nd C).kind ≠ kindBoolean) :
    ∃ A t cs, t ≤ 2 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x120a (W4 C) (M0 C) 0x121c (W5 C) (M0 C) A t cs :=
  notBool g hb

theorem notBV_u (g : Good C) (hbv : (nd C).kind ≠ kindBitVector) :
    ∃ A t cs, t ≤ 1 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x121c (W5 C) (M0 C) 0x1238 (VC C) (M0 C) A t cs :=
  notBV g hbv

theorem bvPre_u (g : Good C) (hbv : (nd C).kind = kindBitVector) :
    ∃ A t cs, t ≤ 3 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x121c (W5 C) (M0 C) 0x1228 (W6 C) (M0 C) A t cs :=
  bvPre g hbv

theorem bvZero_u (g : Good C) (h4 : (nd C).length % 8 = 0) :
    ∃ A t cs, t ≤ 1 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x1228 (W6 C) (M0 C) 0x1238 (VC C) (M0 C) A t cs :=
  bvZero g h4

theorem bvTail_u (g : Good C) (hs : (nd C).sszSize ≠ 0) (hPS : (st0 C).pos + (nd C).sszSize ≤ endAddr C.m C.a) (h4 : (nd C).length % 8 ≠ 0) :
    ∃ A t cs, t ≤ 3 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x1228 (W6 C) (M0 C) 0x1234 (W7 C) (M0 C) A t cs :=
  bvTail g hs hPS h4

theorem bvBad_u (g : Good C) (h5 : padV C ≠ 0) :
    ∃ A t cs, t ≤ 3 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x1234 (W7 C) (M0 C) 0x18fe (viewErr C 15) (Frm C) A t cs :=
  bvBad g h5

theorem bvOk_u (g : Good C) (h5 : padV C = 0) :
    ∃ A t cs, t ≤ 1 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x1234 (W7 C) (M0 C) 0x1238 (VC C) (M0 C) A t cs :=
  bvOk g h5

theorem copySd_u (g : Good C) :
    ∃ A t cs, t ≤ 1 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x1238 (VC C) (M0 C) 0x123c (VC C) (fun mem => Frm C mem ∧ Cur C { st0 C with pos := (st0 C).pos + (nd C).sszSize } mem) A t cs :=
  copySd g

theorem copyJump_u (g : Good C) {R : Regs} {M : Memory → Prop} :
    ∃ A t cs, t ≤ 1 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x125e R M 0x18a2 R M A t cs :=
  copyJump g

theorem copyInM_u (g : Good C) {N : Nat} {d l : Reg} (L : CopyIn N d l) {R : Regs} (h0 : R 0 = none) (h16 : R 16 = none) (h9 : R 9 = some (ofN C.a.ctx)) {st : DState} {c src n : Nat} (w0 : ctxWrite C.m C.a.ctx = 0) :
    ∃ A t cs, t ≤ 2 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem N R (fun mem => Frm C mem ∧ Cur C st mem) (N + 0x22) R (cpM C st c src n) A t cs :=
  copyInM g L h0 h16 h9 (st := st) (c := c) (src := src) (n := n) w0

theorem copyPre_u (g : Good C) {N : Nat} {d l : Reg} (L : CopyIn N d l) {R : Regs} (h0 : R 0 = none) (h16 : R 16 = none) (h29 : R 29 = none) (h30 : R 30 = none) (h31 : R 31 = none) (l29 : l ≠ 29) (l30 : l ≠ 30) {c src n : Nat} (h9 : R 9 = some (ofN C.a.ctx)) (h7 : R 7 = some (ofN src)) (hd : R d = some (ofN c)) (hl : R l = some (ofN n)) {st : DState} (w1 : ctxWrite C.m C.a.ctx = 1) (d16 : d ≠ 16) (d0 : d ≠ 0) :
    ∃ A t cs, t ≤ 5 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem N R (fun mem => Frm C mem ∧ Cur C st mem) (N + 14) (cpV R c src n 0) (cpM C st c src 0) A t cs :=
  copyPre g L h0 h16 h29 h30 h31 l29 l30 (c := c) (src := src) (n := n) h9 h7 hd hl (st := st) w1 d16 d0

theorem copyIter_u (g : Good C) {N : Nat} {d l : Reg} (L : CopyIn N d l) {R : Regs} (h0 : R 0 = none) (h16 : R 16 = none) (hw : writes C.m C.a = true) {st : DState} {c src n j : Nat} (hn : n < 2 ^ 64) (hfit : c + n ≤ 2 ^ 64) (hjn : j < n) (hX : VR C (ofN (c + j))) (hs : pos C.m C.a ≤ src + j ∧ src + j < endAddr C.m C.a) :
    ∃ A t cs, t ≤ 7 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem (N + 14) (cpV R c src n j) (cpM C st c src j) (N + 14) (cpV R c src n (j + 1)) (cpM C st c src (j + 1)) A t cs :=
  copyIter g L h0 h16 hw (st := st) (c := c) (src := src) (n := n) (j := j) hn hfit hjn hX hs

theorem copyExit_u (g : Good C) {N : Nat} {d l : Reg} (L : CopyIn N d l) {R : Regs} (h0 : R 0 = none) {st : DState} {c src n : Nat} :
    ∃ A t cs, t ≤ 1 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem (N + 14) (cpV R c src n n) (cpM C st c src n) (N + 0x22) (cpV R c src n n) (cpM C st c src n) A t cs :=
  copyExit g L h0 (st := st) (c := c) (src := src) (n := n)

end

extract_lists leafScope_u as leafScope_acc
extract_lists leafPre_u as leafPre_acc
extract_lists leafTrunc_u as leafTrunc_acc
extract_lists leafPre2_u as leafPre2_acc
extract_lists boolBad_u as boolBad_acc
extract_lists boolOk_u as boolOk_acc
extract_lists notBool_u as notBool_acc
extract_lists notBV_u as notBV_acc
extract_lists bvPre_u as bvPre_acc
extract_lists bvZero_u as bvZero_acc
extract_lists bvTail_u as bvTail_acc
extract_lists bvBad_u as bvBad_acc
extract_lists bvOk_u as bvOk_acc
extract_lists copySd_u as copySd_acc
extract_lists copyJump_u as copyJump_acc
extract_lists copyInM_u as copyInM_acc
extract_lists copyPre_u as copyPre_acc
extract_lists copyIter_u as copyIter_acc
extract_lists copyExit_u as copyExit_acc

end Ssz.RISCV64.ssz_decode_value
