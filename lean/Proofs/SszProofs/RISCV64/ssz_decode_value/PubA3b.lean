import SszProofs.RISCV64.ssz_decode_value.PubA3

/-! `tail288` with the run unfolded, for `extract_lists` (P0). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

section
variable {C : Call} (g : Good C)
include g

/-! Label 288 in its three paths (`tail288` without a rewrite of the goal and without the case
split on the `Ctx` write word, so that `extract_lists` can take the access list of each path apart). -/

theorem tail288_nn (st : DState) (hs : SizeOk C st) (hn : ¬(slotRef C.m C.a).form = formNested) :
    ∃ A n cs, n ≤ 11 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
    Run C.e.base C.e.cpu.mem 0x1c62 (viewOk C) (fun mem => Frm C mem ∧ Cur C st mem) 0x1cca (viewEnd C 0)
      (fun mem => Frm C mem ∧ Cur C (finOf C st) mem) A n cs := by
  have hsp := span_ge
  have fl := g.form_lt
  have S1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := viewOk C) (M := fun mem => Frm C mem ∧ Cur C st mem)
    (val := vForm C) at_722 (by omega) (by decide) (by decide) rfl
    (g.slotAl (k := 56) (by decide) (by decide)) (g.slotR (k := 56) (by decide)) (fun mem h => h.1.form0))
    (g.qSlot (k := 56) (by decide) .double (by decide) false)
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.li at_724 (by omega) (by decide) (by decide)))
  have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1c80) at_726 (by omega) (by decide) rfl rfl
    (by
      rw [g.vFormEq]
      simp only [Branch.taken, bne_iff_ne, ne_eq]
      exact ofN_ne_of fl (by decide) hn) (by decide)))
  have S4 := RunC.snoc S3 (RunC.f1 (ssz_encode_value.E.li at_740 (by omega) (by decide) (by decide)))
  have S5 := RunC.snoc S4 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1cca) at_742 (by omega) (by decide) (by decide)))
  have ef : finOf C st = st := by unfold finOf; rw [if_neg hn]
  exact (S5.mono (fun _ _ h => h) (fun _ h => h) (by unfold viewEnd keep; wkr)
    (fun _ h => by rw [ef]; exact h)).le (by omega)


theorem tail288_nm (st : DState) (hs : SizeOk C st) (hn : (slotRef C.m C.a).form = formNested) (h0 : ctxWrite C.m C.a.ctx = 0) :
    ∃ A n cs, n ≤ 11 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
    Run C.e.base C.e.cpu.mem 0x1c62 (viewOk C) (fun mem => Frm C mem ∧ Cur C st mem) 0x1cca (viewEnd C 0)
      (fun mem => Frm C mem ∧ Cur C (finOf C st) mem) A n cs := by
  have hsp := span_ge
  have fl := g.form_lt
  have S1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := viewOk C) (M := fun mem => Frm C mem ∧ Cur C st mem)
    (val := vForm C) at_722 (by omega) (by decide) (by decide) rfl
    (g.slotAl (k := 56) (by decide) (by decide)) (g.slotR (k := 56) (by decide)) (fun mem h => h.1.form0))
    (g.qSlot (k := 56) (by decide) .double (by decide) false)
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.li at_724 (by omega) (by decide) (by decide)))
  have v1 : vForm C = 0x1 := by rw [g.vFormEq, hn]; rfl
  have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.brF at_726 (by omega) (by decide) rfl rfl
    (by rw [v1]; decide)))
  have hcw : C.e.cpu.mem.read64 (ofN C.a.ctx + 0x10) = ofN (ctxWrite C.m C.a.ctx) := g.ctxW
  have S4 := RunC.snoc S3 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (ctxWrite C.m C.a.ctx)) at_72a (by omega)
    (by decide) (by decide) rfl (g.ctxAl (k := 16) (by decide) (by decide)) (g.roR (g.ctxRO (k := 16) (by decide)))
    (fun mem h => (g.roKeep64 h.1 (g.ctxRO (k := 16) (by decide))).trans hcw)) (g.roQ (g.ctxRO (k := 16) (by decide))))
  have S5 := RunC.snoc S4 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1c80) at_72e (by omega) (by decide) rfl rfl
    (by rw [h0]; decide) (by decide))))
  have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.li at_740 (by omega) (by decide) (by decide)))
  have S7 := RunC.snoc S6 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1cca) at_742 (by omega) (by decide) (by decide)))
  refine (S7.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_).le (by omega)
  · unfold viewEnd keep; wkr
  · intro mem ⟨F, cu⟩
    have hw : writes C.m C.a = false := by
      cases e : writes C.m C.a
      · rfl
      · rw [g.writes_iff, h0] at e; exact absurd e (by decide)
    have ef : finOf C st = st.store ((slotRef C.m C.a).p, u64Bytes (st.next - (slotRef C.m C.a).p)) := by
      unfold finOf; rw [if_pos hn]
    rw [ef]
    exact ⟨F, cu.pos, cu.next, fun h => absurd h (by rw [hw]; decide), fun h => absurd h (by rw [hw]; decide), fun h => absurd h (by rw [hw]; decide)⟩

theorem tail288_nw (st : DState) (hs : SizeOk C st) (hn : (slotRef C.m C.a).form = formNested) (h1 : ctxWrite C.m C.a.ctx = 1) :
    ∃ A n cs, n ≤ 11 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
    Run C.e.base C.e.cpu.mem 0x1c62 (viewOk C) (fun mem => Frm C mem ∧ Cur C st mem) 0x1cca (viewEnd C 0)
      (fun mem => Frm C mem ∧ Cur C (finOf C st) mem) A n cs := by
  have hsp := span_ge
  have fl := g.form_lt
  have S1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := viewOk C) (M := fun mem => Frm C mem ∧ Cur C st mem)
    (val := vForm C) at_722 (by omega) (by decide) (by decide) rfl
    (g.slotAl (k := 56) (by decide) (by decide)) (g.slotR (k := 56) (by decide)) (fun mem h => h.1.form0))
    (g.qSlot (k := 56) (by decide) .double (by decide) false)
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.li at_724 (by omega) (by decide) (by decide)))
  have v1 : vForm C = 0x1 := by rw [g.vFormEq, hn]; rfl
  have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.brF at_726 (by omega) (by decide) rfl rfl
    (by rw [v1]; decide)))
  have hcw : C.e.cpu.mem.read64 (ofN C.a.ctx + 0x10) = ofN (ctxWrite C.m C.a.ctx) := g.ctxW
  have S4 := RunC.snoc S3 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (ctxWrite C.m C.a.ctx)) at_72a (by omega)
    (by decide) (by decide) rfl (g.ctxAl (k := 16) (by decide) (by decide)) (g.roR (g.ctxRO (k := 16) (by decide)))
    (fun mem h => (g.roKeep64 h.1 (g.ctxRO (k := 16) (by decide))).trans hcw)) (g.roQ (g.ctxRO (k := 16) (by decide))))
  have hw : writes C.m C.a = true := g.writes_iff.mpr h1
  obtain ⟨p8, hle, hlt, hreg⟩ := hs hn hw
  have p64 : (slotRef C.m C.a).p < 2 ^ 64 := by omega
  have S5 := RunC.snoc S4 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF at_72e (by omega) (by decide) rfl rfl
    (by rw [h1]; decide))))
  have S6 := RunC.snoc S5 (RunC.f2 (ssz_encode_value.E.ld (val := vP C) at_732 (by omega) (by decide) (by decide) rfl
    (g.slotAl (k := 48) (by decide) (by decide)) (g.slotR (k := 48) (by decide)) (fun mem h => h.1.p0))
    (g.qSlot (k := 48) (by decide) .double (by decide) false))
  have S7 := RunC.snoc S6 (RunC.f2 (ssz_encode_value.E.ld (val := ofN st.next) at_734 (by omega) (by decide)
    (by decide) rfl (g.curAl (k := 8) (by decide) (by decide)) (g.curR (k := 8) (by decide))
    (fun mem h => h.2.next)) (by have := g.qCur (k := 8) (by decide) false; simpa using this))
  have S8 := RunC.snoc S7 (RunC.f1 (ssz_encode_value.E.sub at_738 (by omega) (by decide) (by decide) rfl rfl rfl))
  have vp := g.vPEq
  have al : (vP C + 0x0).toNat % 8 = 0 := by
    rw [MerkleRec.addZ, vp, toNat_ofN_small p64]; exact p8
  have hX : ∀ i < 8, writable C.m C.a (vP C + 0x0 + ofN i) := fun i hi => by
    rw [MerkleRec.addZ, vp, ← BitVec.ofNat_add]; exact wOf (C := C) hw (hreg i hi)
  have cw : C.e.cpu.mem.canWrite (vP C + 0x0) 8 = true :=
    Ssz.RISCV64.Bytes.canWrite_of_bytes _ _ _ fun i hi => (g.adm.writePerm _ (hX i hi)).2
  have S9 := RunC.snoc S8 (RunC.f2 (ssz_encode_value.E.sd (M' := fun mem => Frm C mem ∧ Cur C (finOf C st) mem)
    at_73c (by omega) (by decide) rfl rfl al cw
    (fun mem h => by rw [vp]; exact size_store g h.1 h.2 hn hw hs))
    (Footprint.ok_write _ _ fun i hi _ _ => hX i (by simpa [Width.bytes] using hi)))
  have S10 := RunC.snoc S9 (RunC.f1 (ssz_encode_value.E.li at_740 (by omega) (by decide) (by decide)))
  have S11 := RunC.snoc S10 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1cca) at_742 (by omega) (by decide) (by decide)))
  exact S11.mono (fun _ _ h => h) (fun _ h => h) (by unfold viewEnd keep; wkr) (fun _ h => h)


end

extract_lists tail288_nn as tail288_nn_acc
extract_lists tail288_nm as tail288_nm_acc
extract_lists tail288_nw as tail288_nw_acc


end Ssz.RISCV64.ssz_decode_value
