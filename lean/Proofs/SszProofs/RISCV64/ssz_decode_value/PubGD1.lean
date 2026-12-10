import SszProofs.RISCV64.ssz_decode_value.PathD4
import SszProofs.RISCV64.ssz_decode_value.PubSelf4
import SszProofs.RISCV64.ssz_subtree_root.PubExtract

/-! Group D for two calls (pair version of `groupDP`), part 1: the straight blocks of group D with
explicit access lists (`extract_lists`): `dPre` (12 instructions before the call), `dErr`, and `dOk`
split by the `ctx.write` word into `dOk0` and `dOk1`. -/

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
set_option maxHeartbeats 4000000

section
variable {C : Call}

theorem dErr_u (g : Good C) (c : Nat) (hc : c ≠ 0 ∧ c < 2 ^ 64) :
    ∃ A n cs, n ≤ 1 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x1688 (callView (VD C) c) (AfterM C (.error c) (fun _ => True)) 0x1cbe (viewErr C c)
        (Frm C) A n cs :=
  g.dErr c hc

end

section
variable {C : Call} (g : Good C)
include g

theorem dPreR (d : DFacts C) (hk : (nd C).kind = kindContainer) :
    RunC C 0x1668 (V30 C) (fun mem => Frm C mem ∧ Cur C (st0 C) mem) 0x1684 (VD C)
      (CallM C (tD C) (scope C.m C.a) (st0 C) (fun _ => True)) 12 := by
  have hsp := span_ge
  have sw : StoresW C (st0 C) := fun _ x hx => absurd rfl hx
  have S1 := RunC.f1 (C := C) (ssz_encode_value.E.li (R := V30D C) (M := fun mem => Frm C mem ∧ Cur C (st0 C) mem)
    at_128 (by omega) (by decide) (by decide))
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.brF at_12a (by omega) (by decide) rfl rfl
    (by show Branch.ne.taken (ofN (nd C).kind) 0x9 = false; rw [hk]; decide)))
  have S3 := RunC.snoc S2 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (next C.m C.a)) at_12e (by omega)
    (by decide) (by decide) rfl (g.curAl (k := 8) (by decide) (by decide)) (g.curR (k := 8) (by decide))
    (fun mem h => h.2.next)) (by have := g.qCur (k := 8) (by decide) false; simpa using this))
  have S4 := RunC.snoc S3 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => (Frm C mem ∧ Cur C (st0 C) mem) ∧ mem.read64 (sp1 C + ofN 0) = ofN (next C.m C.a))
    at_132 (by omega) (by decide) rfl rfl (g.slotAl (k := 0) (by decide) (by decide)) (g.slotW (k := 0) (by decide))
    (fun mem h => ⟨g.slotStore (k := 0) (by decide) _ h.1 h.2 sw, Ssz.RISCV64.Bytes.read64_write64 _ _ _⟩))
    (g.qSlot (k := 0) (by decide) .double (by decide) true))
  have S5 := RunC.snoc S4 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => ((Frm C mem ∧ Cur C (st0 C) mem) ∧ mem.read64 (sp1 C + ofN 0) = ofN (next C.m C.a)) ∧
      mem.read64 (sp1 C + ofN 8) = ofN (next C.m C.a))
    at_134 (by omega) (by decide) rfl rfl (g.slotAl (k := 8) (by decide) (by decide)) (g.slotW (k := 8) (by decide))
    (fun mem h => ⟨⟨g.slotStore (k := 8) (by decide) _ h.1.1 h.1.2 sw,
      (g.slotKeep (k := 8) (j := 0) (by decide) (by decide) (by decide) _).trans h.2⟩,
      Ssz.RISCV64.Bytes.read64_write64 _ _ _⟩))
    (g.qSlot (k := 8) (by decide) .double (by decide) true))
  have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.li at_136 (by omega) (by decide) (by decide)))
  have S7 := RunC.snoc S6 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => (((Frm C mem ∧ Cur C (st0 C) mem) ∧ mem.read64 (sp1 C + ofN 0) = ofN (next C.m C.a)) ∧
      mem.read64 (sp1 C + ofN 8) = ofN (next C.m C.a)) ∧ mem.read64 (sp1 C + ofN 16) = ofN formNested)
    at_138 (by omega) (by decide) rfl rfl (g.slotAl (k := 16) (by decide) (by decide)) (g.slotW (k := 16) (by decide))
    (fun mem h => ⟨⟨⟨g.slotStore (k := 16) (by decide) _ h.1.1.1 h.1.1.2 sw,
      (g.slotKeep (k := 16) (j := 0) (by decide) (by decide) (by decide) _).trans h.1.2⟩,
      (g.slotKeep (k := 16) (j := 8) (by decide) (by decide) (by decide) _).trans h.2⟩,
      Ssz.RISCV64.Bytes.read64_write64 _ _ _⟩))
    (g.qSlot (k := 16) (by decide) .double (by decide) true))
  have S8 := RunC.snoc S7 (RunC.f2 (ssz_encode_value.E.sd (M' := CallM C (tD C) (scope C.m C.a) (st0 C) (fun _ => True))
    at_13a (by omega) (by decide) rfl rfl (g.slotAl (k := 24) (by decide) (by decide)) (g.slotW (k := 24) (by decide))
    (fun mem h => by
      obtain ⟨FC, CC⟩ := g.slotStore (k := 24) (by decide) (ofN (scope C.m C.a)) h.1.1.1.1 h.1.1.1.2 sw
      exact ⟨FC, CC, (g.slotKeep (k := 24) (j := 0) (by decide) (by decide) (by decide) _).trans h.1.1.2,
        (g.slotKeep (k := 24) (j := 8) (by decide) (by decide) (by decide) _).trans h.1.2,
        (g.slotKeep (k := 24) (j := 16) (by decide) (by decide) (by decide) _).trans h.2,
        Ssz.RISCV64.Bytes.read64_write64 _ _ _, trivial⟩))
    (g.qSlot (k := 24) (by decide) .double (by decide) true))
  have S9 := RunC.snoc S8 (RunC.f1 (ssz_encode_value.E.mv at_13c (by omega) (by decide) (by decide) rfl))
  have S10 := RunC.snoc S9 (RunC.f1 (ssz_encode_value.E.mv at_13e (by omega) (by decide) (by decide) rfl))
  have S11 := RunC.snoc S10 (RunC.f1 (ssz_encode_value.E.mv at_140 (by omega) (by decide) (by decide) rfl))
  have S12 := RunC.snoc S11 (RunC.f1 (ssz_encode_value.E.mv at_142 (by omega) (by decide) (by decide) rfl))
  exact S12.mono (fun x v h => by rw [V30_eq d.rA d.bA]; exact h) (fun _ h => h) (by unfold VD keep; wkr) (fun _ h => h)


theorem dOk0 (st1 : DState) (h0 : ctxWrite C.m C.a.ctx = 0) :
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
  have hw : writes C.m C.a = false := by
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

theorem dOk1 (hPB : PartBase) (d : DFacts C) (st1 : DState) (h1 : ctxWrite C.m C.a.ctx = 1) :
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
  have hw : writes C.m C.a = true := g.writes_iff.mpr h1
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

section
variable {C : Call}

theorem dPre_u (g : Good C) (d : DFacts C) (hk : (nd C).kind = kindContainer) :
    ∃ A n cs, n ≤ 12 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x1668 (V30 C) (fun mem => Frm C mem ∧ Cur C (st0 C) mem) 0x1684 (VD C)
        (CallM C (tD C) (scope C.m C.a) (st0 C) (fun _ => True)) A n cs :=
  dPreR g d hk

theorem dOk0_u (g : Good C) (st1 : DState) (h0 : ctxWrite C.m C.a.ctx = 0) :
    ∃ A n cs, n ≤ 8 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x1688 (callView (VD C) 0) (AfterM C (.ok st1) (fun _ => True)) 0x1c62 (viewOk C)
        (fun mem => Frm C mem ∧ Cur C (st1.store (partRefWrite (sl C).p (next C.m C.a) (sl C).b 1)) mem) A n cs :=
  dOk0 g st1 h0

theorem dOk1_u (g : Good C) (d : DFacts C) (st1 : DState) (h1 : ctxWrite C.m C.a.ctx = 1) :
    ∃ A n cs, n ≤ 8 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x1688 (callView (VD C) 0) (AfterM C (.ok st1) (fun _ => True)) 0x1c62 (viewOk C)
        (fun mem => Frm C mem ∧ Cur C (st1.store (partRefWrite (sl C).p (next C.m C.a) (sl C).b 1)) mem) A n cs :=
  dOk1 g partBase d st1 h1

end

extract_lists dPre_u as dPre_acc
extract_lists dErr_u as dErr_acc
extract_lists dOk0_u as dOk0_acc
extract_lists dOk1_u as dOk1_acc


end Ssz.RISCV64.ssz_decode_value
