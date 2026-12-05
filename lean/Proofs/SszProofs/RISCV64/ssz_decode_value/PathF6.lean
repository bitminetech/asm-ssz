import SszProofs.RISCV64.ssz_decode_value.PathF5
import SszProofs.RISCV64.ssz_decode_value.PathF10
import SszProofs.RISCV64.ssz_decode_value.SelfCall3

/-! Group F, pass 1, a fixed field `k` (0x144c → 0x147c → 0x14aa, `DE_CHILD`, 0x14b2 → 0x144c, or
the child's refusal at 0x18fe): the field decodes in place at `v + mem_offset`, offsets from
`v`, scope its `ssz_size`.

- `KidFit` (hypothesis, reference request RC4 = group E `CallFit`): the numbers of a child
  call lie below 2^64.
- `KidWriteW` (hypothesis, reference request RC2 in the form of
  `DecodeRequests2.write_call_fresh`): `WriteCallF` at a child call whose earlier stores meet
  `WalkStoresIn`.
- `WJ C s10 j`: the view at a `jal` of label 40 (s4, s7, s10, the arguments a0 to a3).
- `locW_frame`, `callView_keep`.
- `pre41F`: 0x144c → 0x14aa (22 instructions) into the call state.
- `iter41F`: the loop state after `k + 1` fields gives the one after `k`.
-/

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
open Ssz.RISCV64.MerkleRec (addZ)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt fields_err DecCall)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- **Hypothesis** (reference request RC4, group E `CallFit`): the numbers of a child call
lie below 2^64. -/
def KidFit : Prop := ∀ C, Good C → ∀ j t sc st, KidF C j t sc st →
  (t.b < 2 ^ 64 ∧ t.form < 2 ^ 64 ∧ sc < 2 ^ 64) ∧ st.pos < 2 ^ 64 ∧
    ((writes C.m C.a = true ∨ (nodeRec (D C.m C.a) j).sszSize = 0) → t.p < 2 ^ 64 ∧ st.next < 2 ^ 64)

/-- **Hypothesis** (reference request RC2, the form of `DecodeRequests2.write_call_fresh`):
`WriteCallF` at a child call whose earlier stores lie in the value region. -/
def KidWriteW : Prop := ∀ C, Good C → writes C.m C.a = true → ∀ j t sc st, KidF C j t sc st →
  WalkStoresIn C.m C.a st → WriteCallF C.m C.a j t sc st

/-- The budget of one fixed field of pass 1 (or one body of label 49). -/
def callBudF (C : Call) : Nat := 40 + stepsFor (rank C.m C.a - 1)

/-- The view at a `jal` of label 40: s4 = v, s7 = scope, s10, and the arguments a0 to a3. -/
def WJ (C : Call) (s10 : Addr) (j : Nat) : Regs := MerkleRec.regsOf (keep C ++
  [(20, ofN (sl C).p), (23, ofN (scope C.m C.a)), (26, s10), (10, ofN C.a.ctx),
    (11, ofN ((D C.m C.a).nodeAddr j)), (12, sp1 C), (13, cur C)])

theorem locW_frame {C : Call} {l : List (Nat × Addr)} (hl : ∀ jv ∈ l, jv.1 + 8 ≤ 192) : FrameProp C (LocW C l) := by
  intro m1 m2 h H jv hj
  rw [← H jv hj]
  apply Ssz.RISCV64.Bytes.read64_eq
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by have := hl jv hj; omega)

theorem callView_keep {R : Regs} {c : Nat} {x : Reg} (h : KeepR x) (h10 : x ≠ 10) : callView R c x = R x := by
  unfold callView; rw [if_neg h10, if_pos h]

section
variable {C : Call} (g : Good C)
include g

/-- Pass 1, a fixed field `k`: 0x144c → the `jal` at 0x14aa, the child slot at `sp`. -/
theorem pre41F (h40 : Is40 C) {k : Nat} (hk : k < (fRecs C).length)
    (hv : fieldVariable (fR C k hk) = false) (st : DState) :
    RunC C 0x144c (V41 C k) (M41 C k st) 0x14aa (WJ C (ofN (fAddr C k)) (fR C k hk).node)
      (CallM C ⟨(sl C).p + (fR C k hk).memOffset, (sl C).p, formPlace⟩
        (nodeRec (D C.m C.a) (fR C k hk).node).sszSize st (LocW C (loc41 C k))) 22 := by
  have hs := span_ge
  have hkd := h40.kind
  have hkn : k < (nd C).length := by rw [← fRecs_len]; exact hk
  obtain ⟨sEl, sEnd, -, he63⟩ := g.small hkd
  have hfa : fAddr C k < fAddr C (nd C).length := by
    rw [fAddr_k C k, fAddr_k C (nd C).length]; omega
  obtain ⟨wnd, wmo, -, wfl⟩ := fRecs_words g hk
  obtain ⟨roF, alF, vF⟩ := g.fieldW hkd hkn (c := 24) (by decide) (by decide)
  obtain ⟨roM, alM, vM⟩ := g.fieldW hkd hkn (c := 8) (by decide) (by decide)
  obtain ⟨roN, alN, vN⟩ := g.fieldW hkd hkn (c := 0) (by decide) (by decide)
  rw [Nat.add_zero] at vN
  have hfl : (fR C k hk).flags % 2 = 0 := by
    unfold fieldVariable at hv; simp at hv; omega
  have vFl : ofN (u64At C.m (fAddr C k + 24)) &&& 0x1 = ofN 0 := by
    rw [andi1F _ (u64F _ _), ← wfl, hfl]
  obtain ⟨hjn, -, -⟩ := fFacts g.ent hkd hk
  have hNC : (D C.m C.a).nodesCount < 2 ^ 64 := by
    obtain ⟨-, hf, -, -, hnf, -, hff⟩ := g.desc; omega
  have hj64 := Nat.lt_trans hjn hNC
  have R1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := V41 C k) (M := M41 C k st)
    (val := ofN (fAddr C (nd C).length)) at_2cc (by omega) (by decide) (by decide) rfl
    (g.slotAl (k := 88) (by decide) (by decide)) (g.slotR (k := 88) (by decide))
    (fun mem H => g.locR H.2.2 (j := 88) (v := ofN (fAddr C (nd C).length)) (by simp [loc41])))
    (g.qRd (j := 88) (by decide))
  have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.brF at_2ce (by omega) (by decide) rfl rfl
    (by rw [tkF_geu (by omega) (by omega)]; simp [hfa])))
  have R3 := RunC.snoc R2 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (u64At C.m (fAddr C k + 24))) at_2d2
    (by omega) (by decide) (by decide) rfl alF (g.roR roF) (fun mem H => (g.roKeep64 H.1 roF).trans vF)) (g.roQ roF))
  have R4 := RunC.snoc R3 (RunC.f1 (ssz_encode_value.E.andi at_2d6 (by omega) (by decide) (by decide) rfl vFl))
  have R5 := RunC.snoc R4 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x147c) at_2da (by omega) (by decide) rfl rfl
    (by decide) (by decide))))
  have R6 := RunC.snoc R5 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (fR C k hk).memOffset) at_2fc
    (by omega) (by decide) (by decide) rfl alM (g.roR roM)
    (fun mem H => (g.roKeep64 H.1 roM).trans (by rw [vM, wmo]))) (g.roQ roM))
  have R7 := RunC.snoc R6 (RunC.f1 (ssz_encode_value.E.add (val := ofN ((sl C).p + (fR C k hk).memOffset)) at_300
    (by omega) (by decide) (by decide) rfl rfl (by rw [← BitVec.ofNat_add, Nat.add_comm])))
  have R8 := RunC.snoc R7 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (fR C k hk).node) at_302
    (by omega) (by decide) (by decide) rfl alN (g.roR roN)
    (fun mem H => (g.roKeep64 H.1 roN).trans (by rw [vN, wnd]))) (g.roQ roN))
  have R9 := RunC.snoc R8 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (C.a.desc + (D C.m C.a).nodesOffset)) at_306
    (by omega) (by decide) (by decide) rfl (g.ctxAl (k := 0) (by decide) (by decide)) (g.roR (g.ctxRO (k := 0) (by decide)))
    (fun mem H => (g.roKeep64 H.1 (g.ctxRO (k := 0) (by decide))).trans (by
      rw [← BitVec.ofNat_add, g.word, Nat.add_zero]; exact congrArg (BitVec.ofNat 64) g.ctxNodesEq)))
    (g.roQ (g.ctxRO (k := 0) (by decide))))
  have R10 := RunC.snoc R9 (RunC.f1 (ssz_encode_value.E.li at_30a (by omega) (by decide) (by decide)))
  have R11 := RunC.snoc R10 (RunC.f1 (ssz_encode_value.E.mul (val := ofN ((fR C k hk).node * 72)) at_30e
    (by omega) (by decide) (by decide) rfl rfl (by rw [toNat_ofN_small hj64]; rfl)))
  have R12 := RunC.snoc R11 (RunC.f1 (ssz_encode_value.E.add (val := ofN ((D C.m C.a).nodeAddr (fR C k hk).node))
    at_312 (by omega) (by decide) (by decide) rfl rfl (by rw [← BitVec.ofNat_add, nodeAddr_eq]; exact congrArg (BitVec.ofNat 64) (by omega))))
  have R13 := RunC.snoc R12 (RunC.f2 (ssz_encode_value.E.ld
    (val := ofN (nodeRec (D C.m C.a) (fR C k hk).node).sszSize) at_314
    (by omega) (by decide) (by decide) rfl (g.nodeAl hjn (k := 24) (by decide) (by decide))
    (g.roR (g.nodeRO hjn (k := 24) (by decide)))
    (fun mem H => (g.roKeep64 H.1 (g.nodeRO hjn (k := 24) (by decide))).trans (by
      rw [← BitVec.ofNat_add, g.word]; rfl))) (g.roQ (g.nodeRO hjn (k := 24) (by decide))))
  have hl0 : ∀ jv ∈ loc41 C k, jv.1 + 8 ≤ 192 := by simp [loc41]
  have R14 := RunC.snoc R13 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C ((0, ofN ((sl C).p + (fR C k hk).memOffset)) :: loc41 C k) mem)
    at_318 (by omega) (by decide) rfl rfl (g.slotAl (k := 0) (by decide) (by decide)) (g.slotW (k := 0) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 0) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 0) (by decide) _,
      LocW.ofStore g H.2.2 hl0 (j := 0) (by decide) (by simp [loc41]) _⟩))
    (g.qSlot (k := 0) (by decide) .double (by decide) true))
  have R15 := RunC.snoc R14 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C ((8, ofN (sl C).p) :: (0, ofN ((sl C).p + (fR C k hk).memOffset)) :: loc41 C k) mem)
    at_31a (by omega) (by decide) rfl rfl (g.slotAl (k := 8) (by decide) (by decide)) (g.slotW (k := 8) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 8) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 8) (by decide) _,
      LocW.ofStore g H.2.2 (by simp [loc41]) (j := 8) (by decide) (by simp [loc41]) _⟩))
    (g.qSlot (k := 8) (by decide) .double (by decide) true))
  have R16 := RunC.snoc R15 (RunC.f1 (ssz_encode_value.E.li at_31c (by omega) (by decide) (by decide)))
  have R17 := RunC.snoc R16 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C ((16, 0x0) :: (8, ofN (sl C).p) :: (0, ofN ((sl C).p + (fR C k hk).memOffset)) :: loc41 C k) mem)
    at_31e (by omega) (by decide) rfl rfl (g.slotAl (k := 16) (by decide) (by decide)) (g.slotW (k := 16) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 16) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 16) (by decide) _,
      LocW.ofStore g H.2.2 (by simp [loc41]) (j := 16) (by decide) (by simp [loc41]) _⟩))
    (g.qSlot (k := 16) (by decide) .double (by decide) true))
  have R18 := RunC.snoc R17 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C ((24, ofN (nodeRec (D C.m C.a) (fR C k hk).node).sszSize) :: (16, 0x0) :: (8, ofN (sl C).p) ::
        (0, ofN ((sl C).p + (fR C k hk).memOffset)) :: loc41 C k) mem)
    at_320 (by omega) (by decide) rfl rfl (g.slotAl (k := 24) (by decide) (by decide)) (g.slotW (k := 24) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 24) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 24) (by decide) _,
      LocW.ofStore g H.2.2 (by simp [loc41]) (j := 24) (by decide) (by simp [loc41]) _⟩))
    (g.qSlot (k := 24) (by decide) .double (by decide) true))
  have R19 := RunC.snoc R18 (RunC.f1 (ssz_encode_value.E.mv at_322 (by omega) (by decide) (by decide) rfl))
  have R20 := RunC.snoc R19 (RunC.f1 (ssz_encode_value.E.mv at_324 (by omega) (by decide) (by decide) rfl))
  have R21 := RunC.snoc R20 (RunC.f1 (ssz_encode_value.E.mv at_326 (by omega) (by decide) (by decide) rfl))
  have R22 := RunC.snoc R21 (RunC.f1 (ssz_encode_value.E.mv at_328 (by omega) (by decide) (by decide) rfl))
  refine R22.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_
  · unfold WJ keep
    wkrF
  · intro mem H
    exact ⟨H.1, H.2.1.1,
      g.locR H.2.2 (j := 0) (v := ofN ((sl C).p + (fR C k hk).memOffset)) (.tail _ (.tail _ (.tail _ (.head _)))),
      g.locR H.2.2 (j := 8) (v := ofN (sl C).p) (.tail _ (.tail _ (.head _))),
      g.locR H.2.2 (j := 16) (v := 0x0) (.tail _ (.head _)),
      g.locR H.2.2 (j := 24) (v := ofN (nodeRec (D C.m C.a) (fR C k hk).node).sszSize) (.head _),
      fun jv hj => H.2.2 jv (.tail _ (.tail _ (.tail _ (.tail _ hj))))⟩

/-- One fixed field of pass 1: the self call at 0x14aa. -/
theorem iter41F (hHR : HoldsOfResult) (hEP : CallErrPos) (hKW : KidWriteW) (hKF : KidFit)
    (h40 : Is40 C) {k b : Nat} (hk : k < (fRecs C).length) (hv : fieldVariable (fR C k hk) = false)
    (hJ : J41 C (k + 1) b) : J41 C k (callBudF C + b) := by
  intro st hpre hSI
  have hs := span_ge
  have hfa1 := fAddr_succ C k
  have hcall : KidF C (fR C k hk).node ⟨(sl C).p + (fR C k hk).memOffset, (sl C).p, formPlace⟩
      (nodeRec (D C.m C.a) (fR C k hk).node).sszSize st :=
    DecCall.fixedField (sl C).p (stA C) (fieldsAt40 h40) k hk hv st hpre
  obtain ⟨ht, hpos, hfp⟩ := hKF C g _ _ _ _ hcall
  have hsucc := fPass_succ (c := childOf C) (v := (sl C).p) (e := endAddr C.m C.a) hk hpre
  rw [if_neg (by rw [hv]; decide)] at hsucc
  have hl0 : ∀ jv ∈ loc41 C k, jv.1 + 8 ≤ 192 := by simp [loc41]
  have S := (RunP.ofC (pre41F g h40 hk hv st)).trans (g.selfCallWAny hHR at_32a (by omega) (by decide) (by decide)
    hcall (fun hw => hKW C g hw _ _ _ _ hcall hSI) ht hpos hfp hSI (locW_frame hl0) rfl rfl rfl rfl rfl)
  have hfv1 : fv C (k + 1) = fv C k := by
    rw [fv_succ hk, if_neg (fun h => by rw [hv] at h; exact absurd h.2 (by decide))]
  have hloc : loc41 C (k + 1) = loc41 C k := by unfold loc41; rw [hfv1]
  rcases hres : childOf C (fR C k hk).node ⟨(sl C).p + (fR C k hk).memOffset, (sl C).p, formPlace⟩
      (nodeRec (D C.m C.a) (fR C k hk).node).sszSize st with x | st2
  · -- the child refuses
    rw [hres] at S
    obtain ⟨hx0, hx64⟩ := hEP C.m C.a _ _ _ st x g.ent hcall (by rw [← childOf_eq]; exact hres)
    have B1 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brT
      (R := Function.update (callView (WJ C (ofN (fAddr C k)) (fR C k hk).node) (codeOf (.error x))) 0 (some 0)) (vx := ofN x)
      (M := AfterMW C (.error x) (LocW C (loc41 C k)))
      (T := 0x18fe) at_32e (by omega) (by decide) rfl rfl
      (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_ne hx64 (by decide)]; simp [hx0]) (by decide)))
    have hv' : verdF C = .error x := by
      unfold verdF
      rw [fields_err (childOf C) (nd C) (sl C).p (stA C) x (fPass_err (k := k + 1) (by rw [hsucc, hres]))]
    refine OutcomeP.ofErr hv' hx64 (((S.trans (RunP.ofC B1)).mono (fun _ _ h => h) (fun _ h => h) ?_
      (fun mem H => H.1.1)).le (by unfold callBudF; omega))
    unfold viewErr keep
    wkrF
  · -- the child accepts
    rw [hres] at S
    have hSI2 := g.walkCall hcall hSI hres
    have B1 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brF
      (R := Function.update (callView (WJ C (ofN (fAddr C k)) (fR C k hk).node) (codeOf (.ok st2))) 0 (some 0)) (vx := 0)
      (M := AfterMW C (.ok st2) (LocW C (loc41 C k)))
      at_32e (by omega) (by decide) rfl rfl (by decide)))
    have B2 := RunC.snoc B1 (RunC.f1 (ssz_encode_value.E.addi (val := ofN (fAddr C (k + 1))) at_332 (by omega)
      (by decide) (by decide) rfl (by rw [hfa1, BitVec.ofNat_add]; rfl)))
    have B3 := RunC.snoc B2 (RunC.f1 (ssz_encode_value.E.jump (T := 0x144c) at_336 (by omega) (by decide) (by decide)))
    have hpre2 : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) ((fRecs C).take (k + 1)) (stA C) =
        .ok st2 := by rw [hsucc, hres]
    have O := hJ st2 hpre2 hSI2
    refine (OutcomeP.pre (S.trans (RunP.ofC B3)) (O.weak ?_ ?_)).le (by unfold callBudF; omega)
    · unfold V41 keep
      wkrF
    · intro mem H
      obtain ⟨⟨F, cu, P⟩, -⟩ := H
      exact ⟨F, ⟨cu st2 rfl, sIn_of_walkF hSI2⟩, by rw [hloc]; exact P⟩

end

end Ssz.RISCV64.ssz_decode_value
