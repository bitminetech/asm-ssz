import SszProofs.RISCV64.ssz_decode_value.PathD1

/-! Group D, the run before the call: 0x1668 → 0x1684 (12 instructions). `li t5, 9`,
`bne s6, t5` (not taken: a container), `ld s8, next`, the child slot
`(next, next, NESTED, scope)` at `sp`, the four arguments. -/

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

/-- The child slot of group D. -/
def tD (C : Call) : SlotRef := ⟨next C.m C.a, next C.m C.a, formNested⟩

/-- The view at the `jal` of group D (0x1684). -/
def VD (C : Call) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (sl C).p), (21, ofN (sl C).b), (24, ofN (next C.m C.a)),
    (23, ofN (scope C.m C.a)), (10, ofN C.a.ctx), (11, ofN C.a.node), (12, sp1 C), (13, cur C)])

/-- `V30` for group D (`rA = p`, `bA = b`). -/
def V30D (C : Call) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (sl C).p), (21, ofN (sl C).b), (22, ofN (nd C).kind), (23, ofN (scope C.m C.a))])

theorem V30_eq {C : Call} (hr : rA C = (sl C).p) (hb : bA C = (sl C).b) : V30 C = V30D C := by
  unfold V30 V30D; rw [hr, hb]

section
variable {C : Call} (g : Good C)
include g

theorem Good.dPre (d : DFacts C) (hk : (nd C).kind = kindContainer) :
    RunC C 0x1668 (V30 C) (fun mem => Frm C mem ∧ Cur C (st0 C) mem) 0x1684 (VD C)
      (CallM C (tD C) (scope C.m C.a) (st0 C) (fun _ => True)) 12 := by
  have hsp := span_ge
  have sw : StoresW C (st0 C) := fun _ x hx => absurd rfl hx
  rw [V30_eq d.rA d.bA]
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
  exact S12.mono (fun _ _ h => h) (fun _ h => h) (by unfold VD keep; wkr) (fun _ h => h)

end

end Ssz.RISCV64.ssz_decode_value
