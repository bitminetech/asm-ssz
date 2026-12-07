import SszProofs.RISCV64.ssz_decode_value.PathE16

/-! Group E, **loop 68, the call** (0x187e → 0x189c) for entry `k`: the span (`sub a5`),
`cursor.next` as the child slot (`sd` × 4, nested form), the arguments, the call
(`Good.selfCall`, `72(sp)` kept as `FrameProp`); then `bnez a0` to 280 (`err68`) or the next
entry (`ok68`). -/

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
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall nestedStop varTable)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The child slot of a nested entry: at `cursor.next`. -/
def sl68 (st : DState) : SlotRef := ⟨st.next, st.next, formNested⟩

/-- The view after the call (0x189c), status `c`. -/
def A68 (C : Call) (count k c : Nat) : Regs := MerkleRec.regsOf (keep C ++
  [(10, ofN c), (18, ofN C.a.node), (20, ofN (rA C)), (21, ofN (bA C)), (22, ofN k), (23, ofN (scope C.m C.a)),
    (24, ofN (eAddr C)), (25, ofN count)])

theorem locWF {C : Call} {l : List (Nat × Addr)} (hl : ∀ jv ∈ l, jv.1 + 8 ≤ 192) : FrameProp C (LocW C l) := by
  intro m1 m2 h H jv hj
  rw [← H jv hj]
  apply Ssz.RISCV64.Bytes.read64_eq
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by have := hl jv hj; omega)

theorem L68_fit (C : Call) : ∀ jv ∈ L68 C, jv.1 + 8 ≤ 192 := by
  intro jv hj; simp only [L68, List.mem_singleton] at hj; subst hj; show 72 + 8 ≤ 192; omega

/-- A variable-size part with a table has a vector kind or a scope that is not 0. -/
theorem hne_of {C : Call} {count : Nat}
    (vt : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .ok count) :
    ¬((nd C).kind ≠ kindVector ∧ scope C.m C.a = 0) := by
  rintro ⟨hk, hs0⟩
  unfold varTable at vt
  rw [if_neg hk, hs0] at vt
  simp at vt

section
variable {C : Call} (g : Good C)
include g

/-- The call of entry `k` of loop 68 is a child call of the step. -/
theorem call68T (h30 : Is30 C) (hs : (nd C).kind = kindVector ∨ (nd C).kind = kindList) (hes : (en C).sszSize = 0)
    {count : Nat} (vt : varTable C.m (nd C) (scope C.m C.a) (endAddr C.m C.a) (pos C.m C.a) = .ok count)
    (hc : checkOffsets C.m (pos C.m C.a) (scope C.m C.a) count = .ok ()) {k : Nat} (hk : k < count) {st : DState}
    (hp : (List.range k).foldlM (g68 C count) (nst C count) = .ok st) :
    TopCall C.m C.a (nd C).element (sl68 st) (stop68 C count k - start68 C k) st := by
  obtain ⟨hk1, hk2, hk3⟩ := kindsE g hs
  have h : TopCall C.m C.a (nd C).element ⟨st.next, st.next, formNested⟩
      (nestedStop C.m (stA C).pos (scope C.m C.a) count k - u32At C.m ((stA C).pos + 4 * k)) st :=
    DecCall.elemNested (rA C) (bA C) (stA C) (Good.partAtE g h30) hk1 hk2 hk3 hes (hne_of vt) count
    (by rw [stA_pos]; exact vt) (by rw [stA_pos]; exact hc) k hk st (by rw [stA_pos]; exact hp)
  rw [stA_pos] at h
  exact h

/-- 0x187e → 0x189c for entry `k`. -/
theorem call68 (hHR : HoldsOfResult) (hCF : CallFit) {count k : Nat} {st : DState}
    (hcall : TopCall C.m C.a (nd C).element (sl68 st) (stop68 C count k - start68 C k) st)
    (hle : start68 C k ≤ stop68 C count k) (hst : stop68 C count k < 2 ^ 64)
    (hW : Ssz.Proofs.Reference.DecodeRequests.WalkStoresIn C.m C.a st) :
    RunP C 0x187e (X68 C count k) (M68 C st) 0x189c
      (A68 C count k (codeOf (childOf C (nd C).element (sl68 st) (stop68 C count k - start68 C k) st)))
      (AfterM C (childOf C (nd C).element (sl68 st) (stop68 C count k - start68 C k) st) (LocW C (L68 C)))
      (12 + stepsFor (rank C.m C.a - 1)) := by
  have sp := span_ge
  obtain ⟨ht, hpos, hfp⟩ := hCF C.m C.a _ _ _ _ g.ent hcall
  have T1 := RunC.f1 (C := C) (ssz_encode_value.E.sub (R := X68 C count k) (M := M68 C st)
    (val := ofN (stop68 C count k - start68 C k)) at_6fe (by omega) (by decide) (by decide) rfl rfl (sub_ofN hle hst))
  have T2 := RunC.snoc T1 (ldCur g (k := 8) (val := ofN st.next) at_702 (by omega) (by decide) (by decide) rfl rfl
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
  have Rc := (RunP.ofC T11).mono (fun _ _ h => h) (fun _ h => h) (fun _ _ h => h)
    (M0 := CallM C (sl68 st) (stop68 C count k - start68 C k) st (LocW C (L68 C)))
    (fun mem H => ⟨H.1, H.2.1.1, H.2.2 (0, _) (.tail _ (.tail _ (.tail _ (.head _)))),
      H.2.2 (8, _) (.tail _ (.tail _ (.head _))), H.2.2 (16, _) (.tail _ (.head _)), H.2.2 (24, _) (.head _),
      fun jv hj => H.2.2 jv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))⟩)
  have S := Rc.trans (g.selfCallAny hHR at_718 (by omega) (by decide) (by decide) hcall
    (fun hw m' sl hs => Ssz.Proofs.Reference.DecodeRequests2.write_call_fresh g.ent hw hcall hW hs) ht hpos hfp (locWF (L68_fit C)) rfl rfl rfl rfl rfl)
  refine (S.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)).le (by omega)
  unfold A68 keep
  wkrF

/-- After the call of entry `k`: a refusal goes to 280 (0x189c → 0x18fe). -/
theorem err68 {count k x : Nat} (hx0 : x ≠ 0) (hx64 : x < 2 ^ 64) :
    RunC C 0x189c (A68 C count k x) (AfterM C (.error x) (LocW C (L68 C))) 0x18fe (viewErr C x) (Frm C) 1 := by
  have sp := span_ge
  have B1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (A68 C count k x) 0 (some 0))
    (M := AfterM C (.error x) (LocW C (L68 C))) (T := 0x18fe) (vx := ofN x) (vy := ofN 0) at_71c (by omega)
    (by decide) rfl rfl (by rw [tk_ne hx64 (by decide)]; simpa using hx0) (by decide)))
  exact B1.mono (fun _ _ h => h) (fun _ h => h) (by unfold viewErr keep; wkrF) (fun _ h => h.1)

/-- After the call of entry `k`: on acceptance the next entry (0x189c → 0x1824). -/
theorem ok68 {count k : Nat} {st2 : DState} :
    RunC C 0x189c (A68 C count k 0) (AfterM C (.ok st2) (LocW C (L68 C))) 0x1824 (W68 C count (k + 1))
      (AfterM C (.ok st2) (LocW C (L68 C))) 3 := by
  have sp := span_ge
  have B1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (A68 C count k 0) 0 (some 0))
    (M := AfterM C (.ok st2) (LocW C (L68 C))) (vx := ofN 0) (vy := ofN 0) at_71c (by omega) (by decide)
    rfl rfl (by decide)))
  have B2 := RunC.snoc B1 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (k + 1)) at_71e (by omega)
    (by decide) (by decide) rfl (offE (b := 1) rfl)))
  have B3 := RunC.snoc B2 (RunC.f1 (ssz_encode_value.E.jump (T := 0x1824) at_720 (by omega) (by decide)
    (by decide)))
  exact B3.mono (fun _ _ h => h) (fun _ h => h) (by unfold W68 keep; wkrF) (fun _ h => h)

end

end Ssz.RISCV64.ssz_decode_value.PathE
