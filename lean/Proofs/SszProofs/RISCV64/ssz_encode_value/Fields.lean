import SszProofs.RISCV64.ssz_encode_value.Fields2d

/-! Label 40 of `ssz_encode_value` as a whole (0x1178 to label 90): the setup, pass 1,
pass 2. The result is the walk's `encFields`, the call's whole result. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken)
open Ssz.Proofs.Reference.CallSite.EncodeChild
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)
open Ssz.RISCV64.ssz_encode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- At label 40: s4 = the container's value. -/
def view40 (C : Call) (v : Nat) : V := fun e _ => regsOf (coreL C e ++ [(20, ofN v)])

/-- The steps of the fields from `k` on in pass 1 and pass 2. -/
def stepsP1 (C : Call) (v k n : Nat) : Nat := ((List.range' k (n - k)).map fun j => step1 C v j).sum + 1
def stepsP2 (C : Call) (v k n : Nat) (w : Bool) : Nat := ((List.range' k (n - k)).map fun j => step2 C v j w).sum + 1

def steps40 (C : Call) (v : Nat) : Nat :=
  7 + stepsP1 C v 0 (fsOf C).length + 1 + stepsP2 C v 0 (fsOf C).length (writes C.m C.a)

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a) {v : Nat}
  (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields v)
include IH hBl hBb href hb

theorem loopP1 {n : Nat} (hn : (fsOf C).length = n) : ∀ d k, n - k = d → k ≤ n →
    RunG C 0x1190 (viewP1 C v n k) (fun e m' => Inv C e m' (P1 C v k) (holes1 C k))
      0x11e8 (viewP1 C v n n) (fun e m' => Inv C e m' (P1 C v n) (holes1 C n)) (stepsP1 C v k n) := by
  have sp := span_ge
  obtain ⟨hlen, hcount, h59⟩ := fields_facts IH hBl hBb href hb
  rw [hn] at hlen
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = n := by omega
    subst hk'
    refine (G.brT at_180 (by omega) (by decide) (T := 0x11e8) (vx := fun _ _ => ofN k)
      (vy := fun _ _ => ofN k) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => geu_true (le_refl _) (by omega)) (by decide)).le ?_
    unfold stepsP1; rw [Nat.sub_self]; rfl
  | succ d ih =>
    intro k hd hk
    have hkc : k < (fsOf C).length := by omega
    refine ((iterP1 IH hBl hBb href hb hn hkc).trans (ih (k + 1) (by omega) (by omega))).le ?_
    unfold stepsP1
    rw [show n - k = (n - (k + 1)) + 1 by omega, List.range'_succ]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem loopP2 {n : Nat} (hn : (fsOf C).length = n) : ∀ d k, n - k = d → k ≤ n →
    RunO C (AccP2 C v k) 0x11ea (viewP1 C v n k) (fun e m' => Inv C e m' (P2 C v k) (holes2 C k))
      0x1340 (viewP1 C v n n) (fun e m' => Inv C e m' (P2 C v n) (holes2 C n))
      (stepsP2 C v k n (writes C.m C.a)) := by
  have sp := span_ge
  obtain ⟨hlen, hcount, h59⟩ := fields_facts IH hBl hBb href hb
  rw [hn] at hlen
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = n := by omega
    subst hk'
    refine ⟨fun _ => ?_, fun h => absurd (hn ▸ accP2_end C v) h⟩
    refine (G.brT at_1da (by omega) (by decide) (T := 0x1340) (vx := fun _ _ => ofN k)
      (vy := fun _ _ => ofN k) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => geu_true (le_refl _) (by omega)) (by decide)).le ?_
    unfold stepsP2; rw [Nat.sub_self]; rfl
  | succ d ih =>
    intro k hd hk
    have hkc : k < (fsOf C).length := by omega
    have S : RunO C (∃ r, varStepC C v (P2 C v k) (fld C k) = .ok r) 0x11ea (viewP1 C v n k)
        (fun e m' => Inv C e m' (P2 C v k) (holes2 C k))
        0x11ea (viewP1 C v n (k + 1))
        (fun e m' => Inv C e m' (P2 C v (k + 1)) (holes2 C (k + 1))) (step2 C v k (writes C.m C.a)) := by
      by_cases hv : fieldVariable (fld C k) = true
      · exact (iterP2var IH hBl hBb href hb hn hkc hv).iff (varStepC_iff IH hBl hBb href hb hkc hv)
      · exact RunO.ofOk ⟨P2 C v k, by unfold varStepC; rw [if_neg hv]⟩ (iterP2fix IH hBl hBb href hb hn hkc hv)
    refine ((S.trans (fun _ => ih (k + 1) (by omega) (by omega))).iff (accP2_succ C v hkc)).le ?_
    unfold stepsP2
    rw [show n - k = (n - (k + 1)) + 1 by omega, List.range'_succ]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Label 40 from its setup to label 90. -/
theorem body40 :
    RunO C (AccP2 C v 0) 0x1178 (view40 C v) (fun e m' => Inv C e m' .empty (fun _ => False))
      0x1340 (viewEnd C) (fun e m' => Inv C e m' (Wfin C) (fun _ => False)) (steps40 C v) := by
  have sp := span_ge
  obtain ⟨hlen, hcount, h59⟩ := fields_facts IH hBl hBb href hb
  obtain ⟨n, hN⟩ : ∃ n, (fsOf C).length = n := ⟨_, rfl⟩
  obtain ⟨hn, hi⟩ := node_eq href
  obtain ⟨na8, naF⟩ := nodeAddr_al href hi
  have hpub16 := node_nc href hi (k := 16) (by omega)
  have hpub8 := node_nc href hi (k := 8) (by omega)
  rw [← hn] at hpub16 hpub8 na8 naF
  have hel : u64At C.m (C.a.node + 16) = (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element := by rw [hn]; rfl
  have hln : u64At C.m (C.a.node + 8) = n := by rw [← hN, hn, hlen]; rfl
  have hel64 : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element < 2 ^ 59 := by
    obtain ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩ := desc_layout href
    unfold D at *; omega
  have hcf : u64At C.m (C.a.ctx + 8) = C.a.desc + (D C.m C.a).fieldsOffset := (ctx_tables href).2
  have hfa0 : ofN (C.a.desc + (D C.m C.a).fieldsOffset) + ofN (32 * (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element)
      = ofN (fa0 C) := by
    rw [← BitVec.ofNat_add]; congr 1
  have S1 := (((G.ldp at_168 (by omega) (by decide) (by decide) (C := C) (R := view40 C v)
      (M := fun e m' => Inv C e m' .empty (fun _ => False)) (vb := ofN C.a.node) (x := C.a.node + 16)
      (fun _ _ _ => rfl) (by addrEq) (by omega) (by omega) hpub16 Inv.any).trans
    (G.ldp at_16c (by omega) (by decide) (by decide) (vb := ofN C.a.ctx) (x := C.a.ctx + 8)
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl) (by addrEq)
      (by have := ctx_facts href; omega) (by have := ctx_facts href; omega) (ctx_pub href (k := 8) (by omega))
      Inv.any)).trans
    (G.slli at_170 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (u64At C.m (C.a.node + 16)))
      (val := fun _ _ => ofN (32 * (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element))
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply])
      (fun _ _ _ => by rw [hel]; exact ofN_shl5 (by omega)))).trans
    (G.add at_172 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (u64At C.m (C.a.ctx + 8)))
      (vy := fun _ _ => ofN (32 * (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element)) (val := fun _ _ => ofN (fa0 C))
      (N' := 0x1186) (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply])
      (fun _ _ _ => by simp [upd]) (fun _ _ _ => by rw [hcf]; exact hfa0))
  have S2 := ((S1.trans (G.ldp at_176 (by omega) (by decide) (by decide) (vb := ofN C.a.node) (x := C.a.node + 8)
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl) (by addrEq)
      (by omega) (by omega) hpub8 Inv.any)).trans
    (G.ld at_17a (by omega) (by decide) (by decide) (vb := ofN C.a.cursor) (val := fun _ _ => ofN (out C.m C.a))
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => cur_al href) (fun e m' g => by rw [add0]; exact g.canRCur)
      (fun e m' g mem I => by rw [add0, I.cur64 g]; simp) (fun e m' g => by rw [add0]; exact g.qCurR))).trans
    (G.li at_17e (by omega) (by decide) (by decide) (N' := 0x1190))
  have L1 := loopP1 IH hBl hBb href hb hN _ 0 rfl (by omega)
  have L2 := loopP2 IH hBl hBb href hb hN _ 0 rfl (by omega)
  have hP0 : P1 C v 0 = .empty := rfl
  have hP12 : P1 C v n = P2 C v 0 := by
    rw [← hN]
    show fixedPre _ _ _ _ _ = varBefore _ _ _ _ _
    unfold fixedPre varBefore encFixedPass; rw [List.take_length]; rfl
  have hfin : P2 C v n = Wfin C := by
    rw [← hN, Wfin, (step_fields hb .empty).1, Ssz.Proofs.Reference.EncodeWalk.fields_passes]
    show varBefore _ _ _ _ _ = _
    unfold varBefore; rw [List.take_length]; rfl
  have T := (RunG.mono S2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (R0 := viewP1 C v n 0) (M0 := fun e m' => Inv C e m' (P1 C v 0) (holes1 C 0))
    (fun e m' _ => by
      apply regsOf_weaken
      simp only [coreL, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true]
      and_intros <;> first | decide |
        (simp (config := {decide := true}) [upd, Function.update_apply] <;> first | rfl | rw [hln]))
    (fun e m' g mem I => by rw [hP0]; exact I.holes fun i h => h.elim)).trans L1
  have T2 := RunO.cons (RunG.mono (T.trans (G.li at_1d8 (by omega) (by decide) (by decide) (N' := 0x11ea)))
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun e m' _ => by unfold viewP1 coreL; wk)
    (fun e m' g mem I => by
      rw [hP12] at I
      exact I.holes fun i h => by
        obtain ⟨j, hj, h1, h2, h3⟩ := h
        exact ⟨j, Nat.zero_le _, by rw [hN]; exact hj, h1, h2, h3⟩)) L2
  refine (RunO.mono T2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun e m' _ => by unfold viewEnd coreL; wk)
    (fun e m' g mem I => by
      rw [hfin] at I
      exact I.holes fun i h => by obtain ⟨j, hj, hjn, -⟩ := h; omega)).le ?_
  unfold steps40; rw [hN]; try omega

end

end Ssz.RISCV64.ssz_encode_value
