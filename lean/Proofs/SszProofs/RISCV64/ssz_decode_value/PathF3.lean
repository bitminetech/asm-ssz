import SszProofs.RISCV64.ssz_decode_value.PathF2

/-! Group F, label 40 head (0x1428..0x144c) and the state of pass 1 at label 41 (0x144c).

- `V41 C k`, `loc41 C k`, `M41 C k st`: registers (s4 = v, s7 = scope, s10 = record `k`)
  and memory (frame, cursor of `st`, the locals at sp + 72, 80, 88) after `k` fields.
- `Good.small`: the end of the field records and the encoding end lie below 2^32 and 2^63.
- `head40C`: 0x1428 → 0x144c, 12 instructions, into the state after 0 fields.
-/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.MerkleRec (addZ)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- At 0x144c after `k` fields: s4 = v, s7 = scope, s10 = record `k`. -/
def V41 (C : Call) (k : Nat) : Regs := MerkleRec.regsOf (keep C ++
  [(20, ofN (sl C).p), (23, ofN (scope C.m C.a)), (26, ofN (fAddr C k))])

/-- The locals of pass 1: the first variable field, the encoding start, the end of the records. -/
def loc41 (C : Call) (k : Nat) : List (Nat × Addr) :=
  [(80, ofN (fv C k)), (72, ofN (stA C).pos), (88, ofN (fAddr C (nd C).length))]

def M41 (C : Call) (k : Nat) (st : DState) (mem : Memory) : Prop :=
  Frm C mem ∧ CurF C st mem ∧ LocW C (loc41 C k) mem

theorem Is40.kind {C : Call} (h : Is40 C) : (nd C).kind = kindContainer := by
  rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ <;> exact h

theorem stA_pos (C : Call) : (stA C).pos = pos C.m C.a := by unfold stA; split <;> rfl
theorem stA_writes (C : Call) : (stA C).writes = [] := by unfold stA; split <;> rfl

theorem ofN_shl5' {k : Nat} (hk : k < 2 ^ 59) : ofN k <<< (5 : BitVec 6).toNat = ofN (32 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : (5 : BitVec 6).toNat = 5 := rfl
  rw [this, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega

theorem perm_some' (mem : Memory) (p : Addr) (hc : mem.canRead p 1 = true) :
    (mem.perm p).isSome = true := by
  cases hp : mem.perm p with
  | none =>
    have : mem.allPerm (·.r) p 1 = true := (Bool.and_eq_true _ _).mp hc |>.1
    simp [Arm64.Memory.allPerm, hp] at this
  | some _ => rfl

section
variable {C : Call} (g : Good C)
include g

theorem Good.ramR {p : Addr} (h : readable C.m C.a p) : p.toNat < 0x100000000 :=
  (g.adm.placed.ram p (perm_some' _ _ (g.adm.readPerm p h))).2

/-- The sizes of a container call: below 2^59 records, the end of the records below 2^32. -/
theorem Good.small (hk : (nd C).kind = kindContainer) :
    (nd C).element + (nd C).length < 2 ^ 59 ∧ fAddr C (nd C).length ≤ 2 ^ 32 ∧ 1 ≤ (nd C).length ∧
      endAddr C.m C.a ≤ 2 ^ 63 := by
  obtain ⟨d8, hf, ho, hoa, hnf, hfa, hff⟩ := g.desc
  obtain ⟨hc, h1⟩ := fCount g.ent hk
  have ea := g.fAddr_eq ((nd C).length - 1)
  have eb := g.fAddr_eq (nd C).length
  have r := g.descRO (x := fAddr C ((nd C).length - 1) + 24) (by omega) (by omega) 7 (by decide)
  have hr := g.ramR r.1
  rw [← BitVec.ofNat_add, toNat_ofN_small (by omega)] at hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, he, -⟩ := g.ent
  refine ⟨by omega, by omega, h1, by omega⟩

/-- Word `k` of the call's node after any `Frm` memory. -/
theorem Good.nodeWord {k : Nat} (hk : k + 8 ≤ 72) {mem : Memory} (F : Frm C mem) :
    mem.read64 (ofN C.a.node + ofN k) = ofN (u64At C.m (C.a.node + k)) := by
  rw [g.roKeep64 F (g.argRO hk), ← BitVec.ofNat_add, g.word]

theorem Good.nd_words :
    (nd C).length = u64At C.m (C.a.node + 8) ∧ (nd C).element = u64At C.m (C.a.node + 16) := by
  obtain ⟨hn, -⟩ := g.node_eq
  unfold nd; rw [hn]; exact ⟨rfl, rfl⟩

/-- **Label 40 head**: 0x1428 → 0x144c into the state after 0 fields. -/
theorem head40C (h40 : Is40 C) :
    RunC C 0x1428 (V40 C) (fun mem => Frm C mem ∧ CurF C (stA C) mem ∧ LocW C [] mem) 0x144c (V41 C 0)
      (M41 C 0 (stA C)) 12 := by
  have hs := span_ge
  have hk := h40.kind
  obtain ⟨sEl, sEnd, -, -⟩ := g.small hk
  obtain ⟨d8, hf, ho, hoa, hnf, hfa, hff⟩ := g.desc
  obtain ⟨wl, we⟩ := g.nd_words
  have q0 := g.qCur (k := 0) (by decide) false
  simp only [Bool.false_eq_true, if_false] at q0
  have qn16 := g.roQ (g.argRO (k := 16) (by decide))
  have qn8 := g.roQ (g.argRO (k := 8) (by decide))
  have qc8 := g.roQ (g.ctxRO (k := 8) (by decide))
  let M0 : Memory → Prop := fun mem => Frm C mem ∧ CurF C (stA C) mem ∧ LocW C [] mem
  have vEl : ofN (u64At C.m (C.a.node + 16)) <<< (5 : BitVec 6).toNat = ofN (32 * (nd C).element) := by
    rw [← we]; exact ofN_shl5' (by omega)
  have vLen : ofN (u64At C.m (C.a.node + 8)) <<< (5 : BitVec 6).toNat = ofN (32 * (nd C).length) := by
    rw [← wl]; exact ofN_shl5' (by omega)
  have vF0 : ofN (ctxFields C.m C.a.ctx) + ofN (32 * (nd C).element) = ofN (fAddr C 0) := by
    rw [← BitVec.ofNat_add, g.ctxFieldsEq, g.fAddr_eq, Nat.add_zero]
  have vFn : ofN (32 * (nd C).length) + ofN (fAddr C 0) = ofN (fAddr C (nd C).length) := by
    rw [← BitVec.ofNat_add, fAddr_k C (nd C).length, Nat.add_comm]
  have rC8 : ∀ mem, M0 mem → mem.read64 (ofN C.a.ctx + ofN 8) = ofN (ctxFields C.m C.a.ctx) := fun mem H =>
    (g.roKeep64 H.1 (g.ctxRO (k := 8) (by decide))).trans (by rw [← BitVec.ofNat_add, g.word]; rfl)
  have R1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := V40 C) (M := M0) at_2a8 (by omega) (by decide) (by decide) rfl
    (g.argAl (k := 16) (by decide) (by decide)) (g.roR (g.argRO (k := 16) (by decide)))
    (fun mem H => g.nodeWord (k := 16) (by decide) H.1)) qn16
  have R2 := RunC.snoc R1 (RunC.f2 (ssz_encode_value.E.ld at_2ac (by omega) (by decide) (by decide) rfl
    (g.ctxAl (k := 8) (by decide) (by decide)) (g.roR (g.ctxRO (k := 8) (by decide))) rC8) qc8)
  have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.slli at_2b0 (by omega) (by decide) (by decide) rfl vEl))
  have R4 := RunC.snoc R3 (RunC.f1 (ssz_encode_value.E.add at_2b2 (by omega) (by decide) (by decide) rfl rfl vF0))
  have R5 := RunC.snoc R4 (RunC.f2 (ssz_encode_value.E.ld at_2b6 (by omega) (by decide) (by decide) rfl
    (g.argAl (k := 8) (by decide) (by decide)) (g.roR (g.argRO (k := 8) (by decide)))
    (fun mem H => g.nodeWord (k := 8) (by decide) H.1)) qn8)
  have R6 := RunC.snoc R5 (RunC.f1 (ssz_encode_value.E.slli at_2ba (by omega) (by decide) (by decide) rfl vLen))
  have R7 := RunC.snoc R6 (RunC.f1 (ssz_encode_value.E.add at_2be (by omega) (by decide) (by decide) rfl rfl vFn))
  have R8 := RunC.snoc R7 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C (stA C) mem ∧ LocW C [(88, ofN (fAddr C (nd C).length))] mem)
    at_2c0 (by omega) (by decide) rfl rfl (g.slotAl (k := 88) (by decide) (by decide)) (g.slotW (k := 88) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 88) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 88) (by decide) _,
      LocW.ofStore g H.2.2 (by simp) (j := 88) (by decide) (by simp) _⟩))
    (g.qSlot (k := 88) (by decide) .double (by decide) true))
  have R9 := RunC.snoc R8 (RunC.f2 (ssz_encode_value.E.ld at_2c2 (by omega) (by decide) (by decide) rfl
    (g.curAl (k := 0) (by decide) (by decide)) (g.curR (k := 0) (by decide))
    (fun mem H => by rw [addZ]; exact H.2.1.1.pos)) q0)
  have R10 := RunC.snoc R9 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C (stA C) mem ∧
      LocW C [(72, ofN (stA C).pos), (88, ofN (fAddr C (nd C).length))] mem)
    at_2c6 (by omega) (by decide) rfl rfl (g.slotAl (k := 72) (by decide) (by decide)) (g.slotW (k := 72) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 72) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 72) (by decide) _,
      LocW.ofStore g H.2.2 (by simp) (j := 72) (by decide) (by simp) _⟩))
    (g.qSlot (k := 72) (by decide) .double (by decide) true))
  have R11 := RunC.snoc R10 (RunC.f2 (ssz_encode_value.E.sdZ (M' := M41 C 0 (stA C))
    at_2c8 (by omega) (by decide) rfl (g.slotAl (k := 80) (by decide) (by decide)) (g.slotW (k := 80) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 80) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 80) (by decide) _,
      LocW.ofStore g H.2.2 (by simp) (j := 80) (by decide) (by simp) _⟩))
    (g.qSlot (k := 80) (by decide) .double (by decide) true))
  have R12 := RunC.snoc R11 (RunC.f1 (ssz_encode_value.E.mv at_2ca (by omega) (by decide) (by decide) rfl))
  refine R12.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  unfold V41 keep
  wkrF

end

end Ssz.RISCV64.ssz_decode_value
