import SszProofs.RISCV64.ssz_decode_value.PathE12

/-! Group E, **loop 52** (0x169a): the fixed-size entries of a part, one self call each
(`DE_CHILD` with the `jal` at 0x16b4).

State at 0x169a after `k` entries: s9 `count − k`, s10 `next + k·mem_size` (`W52`); memory
`Frm ∧ CurF st` (`M52`) with `st` the walk state after the first `k` calls (`f52`), its stores
in the value region (`WalkStoresIn`). Per entry: `beqz s9` (0x169a), `ld s6`, the child slot
at `sp` (`sd` × 4), the argument moves, the call (`Good.selfCall`), `bnez a0` to 280 on a
refusal, else `ld t1 mem_size`, `add s10`, `addi s9, -1`, `j 52b`. -/

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The slot of entry `k`. -/
def sl52 (C : Call) (k : Nat) : SlotRef := ⟨(stA C).next + k * (en C).memSize, bA C, formPlace⟩

/-- Entry `k` of loop 52: the call. -/
def f52 (C : Call) : DState → Nat → Except Nat DState := fun st k =>
  childOf C (nd C).element (sl52 C k) (en C).sszSize st

theorem fixV_eq (C : Call) : fixV C = (List.range (cnt C)).foldlM (f52 C) (st52 C) := rfl

/-- The view at 0x169a after `k` entries (s6 is not kept: it holds `ssz_size` after an entry). -/
def W52 (C : Call) (k : Nat) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (rA C)), (21, ofN (bA C)), (23, ofN (scope C.m C.a)),
    (24, ofN (eAddr C)), (25, ofN (cnt C - k)), (26, ofN ((stA C).next + k * (en C).memSize))])

/-- The view after the call (0x16b8), status `c`. -/
def A52 (C : Call) (k c : Nat) : Regs := MerkleRec.regsOf (keep C ++
  [(10, ofN c), (18, ofN C.a.node), (20, ofN (rA C)), (21, ofN (bA C)),
    (23, ofN (scope C.m C.a)), (24, ofN (eAddr C)), (25, ofN (cnt C - k)),
    (26, ofN ((stA C).next + k * (en C).memSize))])

/-- The memory at 0x169a. -/
def M52 (C : Call) (st : DState) (mem : Memory) : Prop := Frm C mem ∧ CurF C st mem

theorem st52_writes (C : Call) :
    (st52 C).writes = [(rA C, partRefBytes ((stA C).next - bA C) (cnt C))] := by
  unfold st52; simp only [DState.store, stA_writes, List.nil_append]; rfl

theorem budStep {j S a : Nat} (h : a ≤ 20 + S) : a + (j * (20 + S) + 10) ≤ (j + 1) * (20 + S) + 10 := by
  rw [Nat.add_mul, Nat.one_mul]; omega

section
variable {C : Call} (g : Good C)
include g

theorem kindsE (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) :
    (nd C).kind ≠ kindContainer ∧ (nd C).kind ≠ kindByteList ∧ (nd C).kind ≠ kindBitList := by
  rcases hs with h | h <;> rw [h] <;> exact ⟨by decide, by decide, by decide⟩

/-- 0x169a → 0x16b8 for entry `k`: the slot words, the arguments and the call. -/
theorem call52 (hHR : HoldsOfResult) (hCF : CallFit) (h30 : Is30 C)
    (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) (hes : (en C).sszSize ≠ 0)
    (h0 : scope C.m C.a ≠ 0) (hm : scope C.m C.a % (en C).sszSize = 0) (hl : cnt C ≤ (nd C).length)
    {k : Nat} (hk : k < cnt C) {st : DState} (hp : (List.range k).foldlM (f52 C) (st52 C) = .ok st)
    (hW : WalkStoresIn C.m C.a st) :
    TopCall C.m C.a (nd C).element (sl52 C k) (en C).sszSize st ∧
    RunP C 0x169a (W52 C k) (M52 C st) 0x16b8
      (A52 C k (codeOf (childOf C (nd C).element (sl52 C k) (en C).sszSize st)))
      (AfterM C (childOf C (nd C).element (sl52 C k) (en C).sszSize st) (fun _ => True))
      (12 + stepsFor (rank C.m C.a - 1)) := by
  have sp := span_ge
  have hel := Good.elemLtE g hs
  obtain ⟨hk1, hk2, hk3⟩ := kindsE g hs
  have cl : cnt C < 2 ^ 64 := by
    have := Good.scopeLtE g h30
    unfold cnt; have := Nat.div_le_self (scope C.m C.a) (en C).sszSize; omega
  have hcall : TopCall C.m C.a (nd C).element (sl52 C k) (en C).sszSize st :=
    DecCall.elemFixed (rA C) (bA C) (stA C) (Good.partAtE g h30) hk1 hk2 hk3 hes h0 hm hl k hk st hp
  obtain ⟨ht, hpos, hfp⟩ := hCF C.m C.a _ _ _ _ g.ent hcall
  refine ⟨hcall, ?_⟩
  have R1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (W52 C k) 0 (some 0))
    (M := M52 C st) (vy := ofN 0) at_51a (by omega) (by decide) rfl rfl
    (by rw [tk_eq (by omega) (by decide)]; simp only [decide_eq_false_iff_not]; omega)))
  have R2 := RunC.snoc R1 (ldNode g (j := (nd C).element) (k := 24) at_51e (by omega) (by decide) (by decide) hel
    rfl rfl (by decide) (by decide) (fun _ h => h.1))
  have R3 := RunC.snoc R2 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C [(0, ofN (sl52 C k).p)] mem)
    at_522 (by omega) (by decide) rfl rfl (g.slotAl (k := 0) (by decide) (by decide)) (g.slotW (k := 0) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 0) (by decide) (by decide) _, CurF.locStore g H.2 (j := 0) (by decide) _,
      LocW.ofStore g (l := []) (fun _ h => by simp at h) (fun _ h => by simp at h) (j := 0) (by decide)
        (fun _ h => by simp at h) _⟩))
    (g.qSlot (k := 0) (by decide) .double (by decide) true))
  have R4 := RunC.snoc R3 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C [(8, ofN (sl52 C k).b), (0, ofN (sl52 C k).p)] mem)
    at_524 (by omega) (by decide) rfl rfl (g.slotAl (k := 8) (by decide) (by decide)) (g.slotW (k := 8) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 8) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 8) (by decide) _,
      LocW.ofStore g H.2.2 (by simp) (j := 8) (by decide) (by simp) _⟩))
    (g.qSlot (k := 8) (by decide) .double (by decide) true))
  have R5 := RunC.snoc R4 (RunC.f1 (ssz_encode_value.E.li at_526 (by omega) (by decide) (by decide)))
  have R6 := RunC.snoc R5 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C [(16, ofN (sl52 C k).form), (8, ofN (sl52 C k).b), (0, ofN (sl52 C k).p)] mem)
    at_528 (by omega) (by decide) rfl rfl (g.slotAl (k := 16) (by decide) (by decide)) (g.slotW (k := 16) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 16) (by decide) (by decide) _,
      CurF.locStore g H.2.1 (j := 16) (by decide) _,
      LocW.ofStore g H.2.2 (by simp) (j := 16) (by decide) (by simp) _⟩))
    (g.qSlot (k := 16) (by decide) .double (by decide) true))
  have R7 := RunC.snoc R6 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C [(24, ofN (en C).sszSize), (16, ofN (sl52 C k).form), (8, ofN (sl52 C k).b),
        (0, ofN (sl52 C k).p)] mem)
    at_52a (by omega) (by decide) rfl rfl (g.slotAl (k := 24) (by decide) (by decide)) (g.slotW (k := 24) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 24) (by decide) (by decide) _,
      CurF.locStore g H.2.1 (j := 24) (by decide) _,
      LocW.ofStore g H.2.2 (by simp) (j := 24) (by decide) (by simp) _⟩))
    (g.qSlot (k := 24) (by decide) .double (by decide) true))
  have R8 := RunC.snoc R7 (RunC.f1 (ssz_encode_value.E.mv at_52c (by omega) (by decide) (by decide) rfl))
  have R9 := RunC.snoc R8 (RunC.f1 (ssz_encode_value.E.mv at_52e (by omega) (by decide) (by decide) rfl))
  have R10 := RunC.snoc R9 (RunC.f1 (ssz_encode_value.E.mv at_530 (by omega) (by decide) (by decide) rfl))
  have R11 := RunC.snoc R10 (RunC.f1 (ssz_encode_value.E.mv at_532 (by omega) (by decide) (by decide) rfl))
  have Rc := (RunP.ofC R11).mono (fun _ _ h => h) (fun _ h => h) (fun _ _ h => h)
    (M0 := CallM C (sl52 C k) (en C).sszSize st (fun _ => True))
    (fun mem H => ⟨H.1, H.2.1.1, H.2.2 (0, _) (.tail _ (.tail _ (.tail _ (.head _)))),
      H.2.2 (8, _) (.tail _ (.tail _ (.head _))), H.2.2 (16, _) (.tail _ (.head _)), H.2.2 (24, _) (.head _),
      trivial⟩)
  have S := Rc.trans (g.selfCallAny hHR at_534 (by omega) (by decide) (by decide) hcall
    (fun hw m' sl hs => Ssz.Proofs.Reference.DecodeRequests2.write_call_fresh g.ent hw hcall hW hs) ht hpos hfp (fun _ _ _ h => h) rfl rfl rfl rfl rfl)
  refine (S.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)).le (by omega)
  unfold A52 keep
  wkrF

end

end Ssz.RISCV64.ssz_decode_value.PathE
