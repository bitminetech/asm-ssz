import SszProofs.RISCV64.ssz_decode_value.PubGEb0

/-! Group E for two calls, loops part 1: the straight blocks before the two self calls (0x1a5a to the
`jal` at 0x1a74, and 0x1c3e to the `jal` at 0x1c58) as `RunC` lemmas that end in a `regsOf` list view
(`Rc52`, `Rc68`: a0 the context, a1 the element node, a2 `sp`, a3 the cursor), their unfolded forms and
the extracted access lists. -/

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
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall nestedStop varTable)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The view at the `jal` of loop 52 (0x1a74), entry `k`. -/
def Rc52 (C : Call) (k : Nat) : Regs := MerkleRec.regsOf (keep C ++
  [(10, ofN C.a.ctx), (11, ofN (eAddr C)), (12, sp1 C), (13, cur C), (18, ofN C.a.node), (20, ofN (rA C)),
    (21, ofN (bA C)), (22, ofN (en C).sszSize), (23, ofN (scope C.m C.a)), (24, ofN (eAddr C)),
    (25, ofN (cnt C - k)), (26, ofN ((stA C).next + k * (en C).memSize))])

/-- The view at the `jal` of loop 68 (0x1c58), entry `k`. -/
def Rc68 (C : Call) (count k : Nat) : Regs := MerkleRec.regsOf (keep C ++
  [(10, ofN C.a.ctx), (11, ofN (eAddr C)), (12, sp1 C), (13, cur C), (18, ofN C.a.node), (20, ofN (rA C)),
    (21, ofN (bA C)), (22, ofN k), (23, ofN (scope C.m C.a)), (24, ofN (eAddr C)), (25, ofN count)])

section
variable {C : Call} (g : Good C)
include g

/-- 0x1a5a → 0x1a74 (the `jal`) for entry `k`: the slot words and the arguments. -/
theorem pre52 (h30 : Is30 C) (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList)
    {k : Nat} (hk : k < cnt C) {st : DState} :
    RunC C 0x1a5a (W52 C k) (M52 C st) 0x1a74 (Rc52 C k)
      (CallM C (sl52 C k) (en C).sszSize st (fun _ => True)) 11 := by
  have sp := span_ge
  have hel := Good.elemLtE g hs
  have cl : cnt C < 2 ^ 64 := by
    have := Good.scopeLtE g h30
    unfold cnt; have := Nat.div_le_self (scope C.m C.a) (en C).sszSize; omega
  have R1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (W52 C k) 0 (some 0))
    (M := M52 C st) (vy := ofN 0) at_51a (by omega) (by decide) rfl rfl
    (by rw [tk_eq (by omega) (by decide)]; simp only [decide_eq_false_iff_not]; omega)))
  have R2 := RunC.snoc R1 (ldNodeX g (j := (nd C).element) (k := 24) at_51e (by omega) (by decide) (by decide) hel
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
  refine R11.mono (fun _ _ h => h) (fun _ h => h) ?_
    (fun mem H => ⟨H.1, H.2.1.1, H.2.2 (0, _) (.tail _ (.tail _ (.tail _ (.head _)))),
      H.2.2 (8, _) (.tail _ (.tail _ (.head _))), H.2.2 (16, _) (.tail _ (.head _)), H.2.2 (24, _) (.head _),
      trivial⟩)
  unfold Rc52 keep
  wkrF

/-- 0x1c3e → 0x1c58 (the `jal`) for entry `k`: the span, the slot words and the arguments. -/
theorem pre68 {count k : Nat} {st : DState} (hle : start68 C k ≤ stop68 C count k)
    (hst : stop68 C count k < 2 ^ 64) :
    RunC C 0x1c3e (X68 C count k) (M68 C st) 0x1c58 (Rc68 C count k)
      (CallM C (sl68 st) (stop68 C count k - start68 C k) st (LocW C (L68 C))) 11 := by
  have sp := span_ge
  have T1 := RunC.f1 (C := C) (ssz_encode_value.E.sub (R := X68 C count k) (M := M68 C st)
    (val := ofN (stop68 C count k - start68 C k)) at_6fe (by omega) (by decide) (by decide) rfl rfl (sub_ofN hle hst))
  have T2 := RunC.snoc T1 (ldCurX g (k := 8) (val := ofN st.next) at_702 (by omega) (by decide) (by decide) rfl rfl
    (by decide) (by decide) (fun mem H => H.2.1.1.next))
  have T3 := RunC.snoc T2 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C ((0, ofN (sl68 st).p) :: L68 C) mem)
    at_706 (by omega) (by decide) rfl rfl (g.slotAl (k := 0) (by decide) (by decide)) (g.slotW (k := 0) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 0) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 0) (by decide) _,
      LocW.ofStore g H.2.2 (by simp [L68]) (j := 0) (by decide) (by simp [L68]) _⟩))
    (g.qSlot (k := 0) (by decide) .double (by decide) true))
  have T4 := RunC.snoc T3 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C ((8, ofN (sl68 st).b) :: (0, ofN (sl68 st).p) :: L68 C) mem)
    at_708 (by omega) (by decide) rfl rfl (g.slotAl (k := 8) (by decide) (by decide)) (g.slotW (k := 8) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 8) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 8) (by decide) _,
      LocW.ofStore g H.2.2 (by simp [L68]) (j := 8) (by decide) (by simp [L68]) _⟩))
    (g.qSlot (k := 8) (by decide) .double (by decide) true))
  have T5 := RunC.snoc T4 (RunC.f1 (ssz_encode_value.E.li at_70a (by omega) (by decide) (by decide)))
  have T6 := RunC.snoc T5 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C ((16, ofN (sl68 st).form) :: (8, ofN (sl68 st).b) :: (0, ofN (sl68 st).p) :: L68 C) mem)
    at_70c (by omega) (by decide) rfl rfl (g.slotAl (k := 16) (by decide) (by decide)) (g.slotW (k := 16) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 16) (by decide) (by decide) _,
      CurF.locStore g H.2.1 (j := 16) (by decide) _,
      LocW.ofStore g H.2.2 (by simp [L68]) (j := 16) (by decide) (by simp [L68]) _⟩))
    (g.qSlot (k := 16) (by decide) .double (by decide) true))
  have T7 := RunC.snoc T6 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C ((24, ofN (stop68 C count k - start68 C k)) :: (16, ofN (sl68 st).form) :: (8, ofN (sl68 st).b) ::
        (0, ofN (sl68 st).p) :: L68 C) mem)
    at_70e (by omega) (by decide) rfl rfl (g.slotAl (k := 24) (by decide) (by decide)) (g.slotW (k := 24) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 24) (by decide) (by decide) _,
      CurF.locStore g H.2.1 (j := 24) (by decide) _,
      LocW.ofStore g H.2.2 (by simp [L68]) (j := 24) (by decide) (by simp [L68]) _⟩))
    (g.qSlot (k := 24) (by decide) .double (by decide) true))
  have T8 := RunC.snoc T7 (RunC.f1 (ssz_encode_value.E.mv at_710 (by omega) (by decide) (by decide) rfl))
  have T9 := RunC.snoc T8 (RunC.f1 (ssz_encode_value.E.mv at_712 (by omega) (by decide) (by decide) rfl))
  have T10 := RunC.snoc T9 (RunC.f1 (ssz_encode_value.E.mv at_714 (by omega) (by decide) (by decide) rfl))
  have T11 := RunC.snoc T10 (RunC.f1 (ssz_encode_value.E.mv at_716 (by omega) (by decide) (by decide) rfl))
  refine T11.mono (fun _ _ h => h) (fun _ h => h) ?_
    (fun mem H => ⟨H.1, H.2.1.1, H.2.2 (0, _) (.tail _ (.tail _ (.tail _ (.head _)))),
      H.2.2 (8, _) (.tail _ (.tail _ (.head _))), H.2.2 (16, _) (.tail _ (.head _)), H.2.2 (24, _) (.head _),
      fun jv hj => H.2.2 jv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))⟩)
  unfold Rc68 keep
  wkrF

end

section
variable {C : Call}

theorem pre52_u (g : Good C) (h30 : Is30 C) (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList)
    {k : Nat} (hk : k < cnt C) {st : DState} :
    RunCU C 0x1a5a (W52 C k) (M52 C st) 0x1a74 (Rc52 C k)
      (CallM C (sl52 C k) (en C).sszSize st (fun _ => True)) 11 := pre52 g h30 hs hk

theorem pre68_u (g : Good C) {count k : Nat} {st : DState} (hle : start68 C k ≤ stop68 C count k)
    (hst : stop68 C count k < 2 ^ 64) :
    RunCU C 0x1c3e (X68 C count k) (M68 C st) 0x1c58 (Rc68 C count k)
      (CallM C (sl68 st) (stop68 C count k - start68 C k) st (LocW C (L68 C))) 11 := pre68 g hle hst

end

extract_lists pre52_u as pre52_acc
extract_lists pre68_u as pre68_acc

end Ssz.RISCV64.ssz_decode_value.PathE
