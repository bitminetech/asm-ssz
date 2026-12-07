import SszProofs.RISCV64.ssz_decode_value.PathF14

/-! Group F, label 49 as a loop: one body (`NEXT_END`, the call at 0x162c, then `bne a0` to
280, `ld s10, 64(sp)` and `bnez s10` back to 0x1586 or `j 288`), the loop by induction and
the entry at 0x1584 (`ld s10, 80(sp)`).

- `J49 C st1 k i b`: at 0x1586 with s10 = record `i`, the variable field number `k`, the bodies
  of the first `k` accepted with a state whose stores lie in the value region.
- `U49`: the budget of one body.
- `Good.run49` (0x1586 → 0x1630 with the call), `Good.step49N`, `Good.step49J`, `loop49`,
  `Good.b49` (label 49 from 0x1584).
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
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Label 49 at 0x1586 with s10 = record `i`, the variable field number `k`. -/
def J49 (C : Call) (st1 : DState) (k i b : Nat) : Prop :=
  ∀ st, decBodies (childOf C) (sl C).p ((spF C).take k) st1 = .ok st → WalkStoresIn C.m C.a st →
    OutcomeP C 0x1586 (V41 C i) (M41 C (nd C).length st) (decBodies (childOf C) (sl C).p (spF C) st1) b

/-- The budget of one body. -/
def U49 (C : Call) : Nat := 6 * (nd C).length + 80 + stepsFor (rank C.m C.a - 1)

section
variable {C : Call} (g : Good C)
include g

/-- One body up to the status test: `NEXT_END` (given), 0x15d2 → 0x162c, the call. -/
theorem Good.run49 (hHR : HoldsOfResult) (hKW : KidWriteW) (h40 : Is40 C) {st1 st : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    (hSI : WalkStoresIn C.m C.a st)
    {i : Nat} (hi : i < (fRecs C).length) (hv : fieldVariable (fR C i hi) = true)
    {a : Addr} {stop : Nat} (hstop64 : stop < 2 ^ 64)
    (hle : u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) ≤ stop)
    (NE : RunC C 0x1586 (V41 C i) (M41 C (nd C).length st) 0x15d2 (neOut (V41 C i) a (ofN stop))
      (M41 C (nd C).length st) (6 * (nd C).length + 30))
    (hcall : KidF C (fR C i hi).node ⟨(sl C).p + (fR C i hi).memOffset, (sl C).p, formPlace⟩
      (stop - u32At C.m (pos C.m C.a + (fR C i hi).sszOffset)) st)
    (ht : (sl C).p < 2 ^ 64 ∧ formPlace < 2 ^ 64 ∧
      stop - u32At C.m (pos C.m C.a + (fR C i hi).sszOffset) < 2 ^ 64)
    (hpos : st.pos < 2 ^ 64)
    (hfp : (writes C.m C.a = true ∨ (nodeRec (D C.m C.a) (fR C i hi).node).sszSize = 0) →
      (sl C).p + (fR C i hi).memOffset < 2 ^ 64 ∧ st.next < 2 ^ 64) :
    RunP C 0x1586 (V41 C i) (M41 C (nd C).length st) 0x1630
      (callView (WJ C (ofN (fAddr C i)) (fR C i hi).node)
        (codeOf (childOf C (fR C i hi).node ⟨(sl C).p + (fR C i hi).memOffset, (sl C).p, formPlace⟩
          (stop - u32At C.m (pos C.m C.a + (fR C i hi).sszOffset)) st)))
      (AfterMW C (childOf C (fR C i hi).node ⟨(sl C).p + (fR C i hi).memOffset, (sl C).p, formPlace⟩
          (stop - u32At C.m (pos C.m C.a + (fR C i hi).sszOffset)) st)
        (LocW C ((64, a) :: loc41 C (nd C).length)))
      (6 * (nd C).length + 62 + stepsFor (rank C.m C.a - 1)) := by
  have hs := span_ge
  have hl : ∀ jv ∈ (64, a) :: loc41 C (nd C).length, jv.1 + 8 ≤ 192 := by simp [loc41]
  have P := NE.trans (g.pre49 h40 hpass hi hv hstop64 hle)
  have S := (RunP.ofC P).trans (g.selfCallWAny hHR at_4ac (by omega) (by decide) (by decide) hcall
    (fun hw => hKW C g hw _ _ _ _ hcall hSI) ht hpos hfp hSI (locW_frame hl) rfl rfl rfl rfl rfl)
  exact S.le (by omega)

/-- The verdict of label 49 after a refusal of body `k`. -/
theorem bod_errK {st1 st : DState} {k x : Nat} (hkS : k < (spF C).length)
    (hpre : decBodies (childOf C) (sl C).p ((spF C).take k) st1 = .ok st)
    (hres : childOf C (spF C)[k].1.node ⟨(sl C).p + (spF C)[k].1.memOffset, (sl C).p, formPlace⟩
      ((spF C)[k].2.2 - (spF C)[k].2.1) st = .error x) :
    decBodies (childOf C) (sl C).p (spF C) st1 = .error x :=
  bod_err (k := k + 1) (by rw [bod_succ hkS hpre]; exact hres)

/-- One body, the last variable field. -/
theorem Good.step49N (hHR : HoldsOfResult) (hEP : CallErrPos) (hKW : KidWriteW) (hKF : KidFit) (h40 : Is40 C)
    {st1 : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    {f0 : TypeField} {rest : List TypeField} (hfl : VL C = f0 :: rest)
    (hfirst : u32At C.m (pos C.m C.a + f0.sszOffset) = st1.pos - pos C.m C.a)
    (hchk : checkSpans (spF C) = .ok ()) {k i b : Nat} (hP : PosF C i k)
    (hf : ∀ (m : Nat) (hm : m < (fRecs C).length), i < m → fieldVariable (fRecs C)[m] = false) :
    J49 C st1 k i (U49 C + b) := by
  intro st hpre hSI
  have hs := span_ge
  have hkV := posF_lt hP
  obtain ⟨hi, hvi, -⟩ := id hP
  have hlast := posF_last hP hf
  have hlen := spF_len C
  have hkS : k < (spF C).length := by rw [hlen]; exact hkV
  have hstop := spF_last hi hP hf hkS
  have hok := chk_all (spF C) hchk k hkS
  rw [hstop] at hok
  simp only at hok
  have hcall0 := g.kidVar h40 hpass hfl hfirst hchk hkS hpre
  rw [hstop] at hcall0
  dsimp only at hcall0
  obtain ⟨ht, hpos, hfp⟩ := hKF C g _ _ _ _ hcall0
  have hsc64 : scope C.m C.a < 2 ^ 64 := MerkleRec.u64_lt _ _
  have NE := neNone g ne8fa (R := V41 C i) (by omega) (by decide) h40 (g.nm41 st) hi rfl rfl rfl hf
  have S := g.run49 hHR hKW h40 hpass hSI hi hvi (a := 0) hsc64 (by omega) NE hcall0 ht hpos hfp
  rcases hres : childOf C (fR C i hi).node ⟨(sl C).p + (fR C i hi).memOffset, (sl C).p, formPlace⟩
      (scope C.m C.a - u32At C.m (pos C.m C.a + (fR C i hi).sszOffset)) st with x | st2
  · -- the child refuses
    rw [hres] at S
    obtain ⟨hx0, hx64⟩ := hEP C.m C.a _ _ _ st x g.ent hcall0 (by rw [← childOf_eq]; exact hres)
    have B1 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brT
      (R := Function.update (callView (WJ C (ofN (fAddr C i)) (fR C i hi).node) (codeOf (.error x))) 0 (some 0)) (vx := ofN x)
      (M := AfterMW C (.error x) (LocW C ((64, 0) :: loc41 C (nd C).length)))
      (T := 0x18fe) at_4b0 (by omega) (by decide) rfl rfl
      (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_ne hx64 (by decide)]; simp [hx0]) (by decide)))
    have hv' : decBodies (childOf C) (sl C).p (spF C) st1 = .error x :=
      bod_errK g hkS hpre (by rw [hstop]; exact hres)
    refine OutcomeP.ofErr hv' hx64 (((S.trans (RunP.ofC B1)).mono (fun _ _ h => h) (fun _ h => h) ?_
      (fun mem H => H.1.1)).le (by unfold U49; omega))
    unfold viewErr keep
    wkrF
  · -- the child accepts: the last body
    rw [hres] at S
    have B1 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brF
      (R := Function.update (callView (WJ C (ofN (fAddr C i)) (fR C i hi).node) (codeOf (.ok st2))) 0 (some 0)) (vx := 0)
      (M := AfterMW C (.ok st2) (LocW C ((64, 0) :: loc41 C (nd C).length)))
      at_4b0 (by omega) (by decide) rfl rfl (by decide)))
    have B2 := RunC.snoc B1 (RunC.f2 (ssz_encode_value.E.ld (val := 0) at_4b4 (by omega) (by decide) (by decide) rfl
      (g.slotAl (k := 64) (by decide) (by decide)) (g.slotR (k := 64) (by decide))
      (fun mem H => g.locR H.1.2.2 (j := 64) (v := 0) (by simp))) (g.qRd (j := 64) (by decide)))
    have B3 := RunC.snoc B2 (RunC.zero (RunC.f1 (ssz_encode_value.E.brF at_4b6 (by omega) (by decide) rfl rfl
      (by decide))))
    have B4 := RunC.snoc B3 (RunC.f1 (ssz_encode_value.E.jump (T := 0x18a2) at_4ba (by omega) (by decide)
      (by decide)))
    have hv' : decBodies (childOf C) (sl C).p (spF C) st1 = .ok st2 := by
      rw [← bod_all, ← (show k + 1 = (spF C).length by omega), bod_succ hkS hpre, hstop]
      exact hres
    refine OutcomeP.ofOk hv' (((S.trans (RunP.ofC B4)).mono (fun _ _ h => h) (fun _ h => h) ?_
      (fun mem H => ⟨H.1.1, H.1.2.1 st2 rfl⟩)).le (by unfold U49; omega))
    unfold viewOk keep
    wkrF

/-- One body, followed by the variable field `j`. -/
theorem Good.step49J (hHR : HoldsOfResult) (hEP : CallErrPos) (hKW : KidWriteW) (hKF : KidFit) (h40 : Is40 C)
    {st1 : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    {f0 : TypeField} {rest : List TypeField} (hfl : VL C = f0 :: rest)
    (hfirst : u32At C.m (pos C.m C.a + f0.sszOffset) = st1.pos - pos C.m C.a)
    (hchk : checkSpans (spF C) = .ok ()) {k i j b : Nat} (hP : PosF C i k) (hj : j < (fRecs C).length)
    (hij : i < j) (hvj : fieldVariable (fR C j hj) = true)
    (hfj : ∀ (m : Nat) (hm : m < (fRecs C).length), i < m → m < j → fieldVariable (fRecs C)[m] = false)
    (hnext : J49 C st1 (k + 1) j b) : J49 C st1 k i (U49 C + b) := by
  intro st hpre hSI
  have hs := span_ge
  have hkd := h40.kind
  obtain ⟨sEl, sEnd, -, -⟩ := g.small hkd
  have hkV := posF_lt hP
  obtain ⟨hi, hvi, -⟩ := id hP
  have hPj := posF_next hP hj hij hvj hfj
  have hlen := spF_len C
  have hkS : k < (spF C).length := by rw [hlen]; exact hkV
  have hstop := spF_next hP hi hPj hj hkS
  have hok := chk_all (spF C) hchk k hkS
  rw [hstop] at hok
  simp only at hok
  have hqj := g.offFit h40 hpass hj hvj
  have hjn : j < (nd C).length := by rw [← fRecs_len]; exact hj
  have hga := fAddr_ge g.ent j
  have hfa64 : fAddr C j < 2 ^ 64 := by
    have : fAddr C j < fAddr C (nd C).length := by rw [fAddr_k C j, fAddr_k C (nd C).length]; omega
    omega
  have hstop64 : u32At C.m (pos C.m C.a + (fR C j hj).sszOffset) < 2 ^ 64 := by
    have := Ssz.Proofs.Reference.DecodeEntry2.u32_lt C.m (pos C.m C.a + (fR C j hj).sszOffset); omega
  have hcall0 := g.kidVar h40 hpass hfl hfirst hchk hkS hpre
  rw [hstop] at hcall0
  dsimp only at hcall0
  obtain ⟨ht, hpos, hfp⟩ := hKF C g _ _ _ _ hcall0
  have NE := neNext g ne8fa (R := V41 C i) (by omega) (by decide) h40 (g.nm41 st) hj hij rfl rfl hvj hfj (by omega)
  have S := g.run49 hHR hKW h40 hpass hSI hi hvi (a := ofN (fAddr C j)) hstop64 (by omega) NE hcall0 ht hpos hfp
  rcases hres : childOf C (fR C i hi).node ⟨(sl C).p + (fR C i hi).memOffset, (sl C).p, formPlace⟩
      (u32At C.m (pos C.m C.a + (fR C j hj).sszOffset) - u32At C.m (pos C.m C.a + (fR C i hi).sszOffset)) st
      with x | st2
  · -- the child refuses
    rw [hres] at S
    obtain ⟨hx0, hx64⟩ := hEP C.m C.a _ _ _ st x g.ent hcall0 (by rw [← childOf_eq]; exact hres)
    have B1 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brT
      (R := Function.update (callView (WJ C (ofN (fAddr C i)) (fR C i hi).node) (codeOf (.error x))) 0 (some 0)) (vx := ofN x)
      (M := AfterMW C (.error x) (LocW C ((64, ofN (fAddr C j)) :: loc41 C (nd C).length)))
      (T := 0x18fe) at_4b0 (by omega) (by decide) rfl rfl
      (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_ne hx64 (by decide)]; simp [hx0]) (by decide)))
    have hv' : decBodies (childOf C) (sl C).p (spF C) st1 = .error x :=
      bod_errK g hkS hpre (by rw [hstop]; exact hres)
    refine OutcomeP.ofErr hv' hx64 (((S.trans (RunP.ofC B1)).mono (fun _ _ h => h) (fun _ h => h) ?_
      (fun mem H => H.1.1)).le (by unfold U49; omega))
    unfold viewErr keep
    wkrF
  · -- the child accepts: on to the next body
    rw [hres] at S
    have hSI2 := g.walkCall hcall0 hSI hres
    have B1 := RunC.zero (C := C) (RunC.f1 (ssz_encode_value.E.brF
      (R := Function.update (callView (WJ C (ofN (fAddr C i)) (fR C i hi).node) (codeOf (.ok st2))) 0 (some 0)) (vx := 0)
      (M := AfterMW C (.ok st2) (LocW C ((64, ofN (fAddr C j)) :: loc41 C (nd C).length)))
      at_4b0 (by omega) (by decide) rfl rfl (by decide)))
    have B2 := RunC.snoc B1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (fAddr C j)) at_4b4 (by omega) (by decide)
      (by decide) rfl (g.slotAl (k := 64) (by decide) (by decide)) (g.slotR (k := 64) (by decide))
      (fun mem H => g.locR H.1.2.2 (j := 64) (v := ofN (fAddr C j)) (by simp))) (g.qRd (j := 64) (by decide)))
    have B3 := RunC.snoc B2 (RunC.zero (RunC.f1 (ssz_encode_value.E.brT (T := 0x1586) at_4b6 (by omega) (by decide)
      rfl rfl (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_ne hfa64 (by decide)]; simp; omega) (by decide))))
    have hpre2 : decBodies (childOf C) (sl C).p ((spF C).take (k + 1)) st1 = .ok st2 := by
      rw [bod_succ hkS hpre, hstop]; exact hres
    have O := hnext st2 hpre2 hSI2
    refine (OutcomeP.pre (S.trans (RunP.ofC B3)) (O.weak ?_ ?_)).le (by unfold U49; omega)
    · unfold V41 keep
      wkrF
    · intro mem H
      exact ⟨H.1.1, ⟨H.1.2.1 st2 rfl, sIn_of_walkF hSI2⟩, fun jv hj => H.1.2.2 jv (List.mem_cons_of_mem _ hj)⟩

end

/-- Label 49 by induction on the bodies left. -/
theorem loop49 {C : Call} (g : Good C) (hHR : HoldsOfResult) (hEP : CallErrPos) (hKW : KidWriteW) (hKF : KidFit)
    (h40 : Is40 C) {st1 : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    {f0 : TypeField} {rest : List TypeField} (hfl : VL C = f0 :: rest)
    (hfirst : u32At C.m (pos C.m C.a + f0.sszOffset) = st1.pos - pos C.m C.a)
    (hchk : checkSpans (spF C) = .ok ()) :
    ∀ d k i, k + d = (VL C).length → PosF C i k → J49 C st1 k i (d * U49 C) := by
  intro d
  induction d with
  | zero =>
    intro k i hk hP
    have := posF_lt hP
    omega
  | succ d ih =>
    intro k i hk hP
    have e : (d + 1) * U49 C = U49 C + d * U49 C := by rw [Nat.succ_mul]; omega
    rw [e]
    obtain ⟨hi, -, -⟩ := id hP
    rcases next_or (fRecs C) i with hf | ⟨j, hj, hij, hvj, hfj⟩
    · exact g.step49N hHR hEP hKW hKF h40 hpass hfl hfirst hchk hP hf
    · exact g.step49J hHR hEP hKW hKF h40 hpass hfl hfirst hchk hP hj hij hvj hfj
        (ih (k + 1) j (by omega) (posF_next hP hj hij hvj hfj))

/-- **Label 49** from 0x1584: `ld s10, 80(sp)`, then the bodies. -/
theorem Good.b49 {C : Call} (g : Good C) (hHR : HoldsOfResult) (hEP : CallErrPos) (hKW : KidWriteW)
    (hKF : KidFit) (h40 : Is40 C) {st1 : DState}
    (hpass : decFixedPass (D C.m C.a) (childOf C) (sl C).p (endAddr C.m C.a) (fRecs C) (stA C) = .ok st1)
    (hSI : WalkStoresIn C.m C.a st1) {i0 : Nat} (hi : i0 < (fRecs C).length)
    (hv : fieldVariable (fR C i0 hi) = true)
    (hb : ∀ (i : Nat) (h : i < (fRecs C).length), i < i0 → fieldVariable (fRecs C)[i] = false)
    (hfo : u32At C.m (pos C.m C.a + (fR C i0 hi).sszOffset) = st1.pos - pos C.m C.a)
    (hchk : checkSpans (spF C) = .ok ()) :
    OutcomeP C 0x1584 (V49 C) (M41 C (nd C).length st1) (decBodies (childOf C) (sl C).p (spF C) st1)
      (1 + (nd C).length * U49 C) := by
  have hs := span_ge
  have hP := posF_first hi hv hb
  have hfl : VL C = (fR C i0 hi) :: ((fRecs C).drop (i0 + 1)).filter fieldVariable := filter_first hi hv hb
  have hfv := g.fv_first hi hv hb
  have hlen : (VL C).length ≤ (nd C).length := by rw [← fRecs_len]; exact List.length_filter_le _ _
  have J := loop49 g hHR hEP hKW hKF h40 hpass hfl hfo hchk (VL C).length 0 i0 (by omega) hP st1
    (by rw [List.take_zero]; rfl) hSI
  have E1 := RunC.f2 (C := C) (ssz_encode_value.E.ld (R := V49 C) (M := M41 C (nd C).length st1)
    (val := ofN (fAddr C i0)) at_404 (by omega) (by decide) (by decide) rfl
    (g.slotAl (k := 80) (by decide) (by decide)) (g.slotR (k := 80) (by decide))
    (fun mem H => (g.locR H.2.2 (j := 80) (v := ofN (fv C (nd C).length)) (by simp [loc41])).trans
      (congrArg (BitVec.ofNat 64) hfv))) (g.qRd (j := 80) (by decide))
  refine (OutcomeP.pre (RunP.ofC E1) (J.weak ?_ (fun _ h => h))).le
    (by have := Nat.mul_le_mul_right (U49 C) hlen; omega)
  unfold V41 keep
  wkrF

end Ssz.RISCV64.ssz_decode_value
