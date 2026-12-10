import SszProofs.RISCV64.ssz_decode_value.PathC5
import SszProofs.RISCV64.ssz_decode_value.PubSelf4
import SszProofs.RISCV64.ssz_decode_value.PubGA3
import SszProofs.RISCV64.ssz_decode_value.PubGC1

/-! Group C for two calls (public trace), part 2: the walk of label 20 for two agreeing calls.

- `agr_en`, `agr_nodeAddr`, `agr_eAddr`, `agr_tC`, `agr_fC`: the element node, its record
  address, the entry slot and the child call of entry `k` are the same for two agreeing calls.
- `preC_agree`: the walk of the entries before `k` is the same.
- `OutcomePair.weak`: the outcome of a pair from the outcome at a stronger view and memory.
- `pair_c20Scope`, `pair_c20Pre`, `pair_c20Exit`, `pair_c20Pre1`, `pair_c20Bnez`, `pair_c20Next`: the
  blocks of label 20 for two calls (`RunPair.ofRun` of the two single-call runs, whose extracted access
  lists are equal). -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.RISCV64.ssz_decode_value.PathE (en eAddr nodeWords)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall)
open Ssz.Proofs.Reference.Frame

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

section
variable {C₁ C₂ : Call}

theorem OutcomePair.weak {N : Nat} {R₁ R₂ R₁1 R₂1 : Regs} {M₁ M₂ M₁1 M₂1 : Memory → Prop}
    {v₁ v₂ : Except Nat DState} (h : OutcomePair C₁ C₂ N R₁1 R₂1 M₁1 M₂1 v₁ v₂)
    (hR₁ : ∀ x w, R₁1 x = some w → R₁ x = some w) (hR₂ : ∀ x w, R₂1 x = some w → R₂ x = some w)
    (hM₁ : ∀ mem, M₁ mem → M₁1 mem) (hM₂ : ∀ mem, M₂ mem → M₂1 mem) :
    OutcomePair C₁ C₂ N R₁ R₂ M₁ M₂ v₁ v₂ :=
  ⟨h.1, fun st e => (h.2.1 st e).mono hR₁ hR₂ hM₁ hM₂ (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h)
      (fun _ h => h),
    fun c e => (h.2.2 c e).mono hR₁ hR₂ hM₁ hM₂ (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h)
      (fun _ h => h)⟩

/-- The element node of two agreeing calls. -/
theorem agr_en (g : Good C₁) (h : Agree2 C₁ C₂) (hj : (nd C₁).element < (D C₁.m C₁.a).nodesCount) :
    en C₂ = en C₁ := by
  obtain ⟨hS, -⟩ := Agree2.nums g h
  have e : D C₂.m C₂.a = D C₂.m C₁.a := by unfold D; rw [h.desc]
  show nodeRec (D C₂.m C₂.a) (nd C₂).element = nodeRec (D C₁.m C₁.a) (nd C₁).element
  rw [Agree2.nd g h, e]
  exact nodeRec_same hS hj

/-- The record address of a node of two agreeing calls. -/
theorem agr_nodeAddr (g : Good C₁) (h : Agree2 C₁ C₂) (j : Nat) :
    (D C₂.m C₂.a).nodeAddr j = (D C₁.m C₁.a).nodeAddr j := by
  obtain ⟨hSA, -⟩ := Agree2.nums g h
  have e : D C₂.m C₂.a = D C₂.m C₁.a := by unfold D; rw [h.desc]
  rw [e]
  unfold Descriptor.nodeAddr
  have b : (descriptorAt C₂.m C₁.a.desc).base = (descriptorAt C₁.m C₁.a.desc).base := hSA.base
  have o : (descriptorAt C₂.m C₁.a.desc).nodesOffset = (descriptorAt C₁.m C₁.a.desc).nodesOffset :=
    hSA.nodesOffset
  change (descriptorAt C₂.m C₁.a.desc).base + (descriptorAt C₂.m C₁.a.desc).nodesOffset + nodeStride * j =
    (descriptorAt C₁.m C₁.a.desc).base + (descriptorAt C₁.m C₁.a.desc).nodesOffset + nodeStride * j
  rw [b, o]

theorem agr_eAddr (g : Good C₁) (h : Agree2 C₁ C₂) : eAddr C₂ = eAddr C₁ := by
  unfold PathE.eAddr
  rw [Agree2.nd g h]
  exact agr_nodeAddr g h _

theorem agr_tC (g : Good C₁) (h : Agree2 C₁ C₂) (hj : (nd C₁).element < (D C₁.m C₁.a).nodesCount) (k : Nat) :
    tC C₂ k = tC C₁ k := by
  unfold tC
  rw [Agree2.sl g h, agr_en g h hj]

/-- The child call of entry `k` is the same for two agreeing calls. -/
theorem agr_fC (g : Good C₁) (h : Agree2 C₁ C₂) (hj : (nd C₁).element < (D C₁.m C₁.a).nodesCount)
    {k : Nat} {st : DState} (hcall : KidF C₁ (nd C₁).element (tC C₁ k) (en C₁).sszSize st) :
    fC C₂ st k = fC C₁ st k := by
  unfold fC
  rw [Agree2.nd g h, agr_tC g h hj, agr_en g h hj]
  exact childOfAgree g h hcall

/-- The walk of the entries before `k` is the same for two agreeing calls. -/
theorem preC_agree (g : Good C₁) (h : Agree2 C₁ C₂) (cf : CF C₁) (hsc : scope C₁.m C₁.a = (nd C₁).sszSize) :
    ∀ k, k ≤ (nd C₁).length → preC C₂ k = preC C₁ k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [preC_zero, preC_zero, Agree2.st0 g h cf.pl]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    cases hp : preC C₁ k with
    | error x =>
      have e1 : preC C₁ (k + 1) = .error x := by
        rw [preC_eq, List.range_succ, List.foldlM_append, ← preC_eq, hp]; rfl
      have e2 : preC C₂ (k + 1) = .error x := by
        rw [preC_eq, List.range_succ, List.foldlM_append, ← preC_eq, ih', hp]; rfl
      rw [e1, e2]
    | ok st =>
      have hcall : KidF C₁ (nd C₁).element (tC C₁ k) (en C₁).sszSize st :=
        DecCall.vec cf.pl cf.ss cf.kc cf.kv hsc k (show k < (nd C₁).length by omega) st hp
      rw [preC_succ C₁ k hp, preC_succ C₂ k (by rw [ih']; exact hp)]
      exact agr_fC g h cf.eLt hcall

/-! ## The blocks of label 20 for two calls -/

theorem pair_c20Scope (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (cf₁ : CF C₁) (cf₂ : CF C₂)
    (h₁ : scope C₁.m C₁.a ≠ (nd C₁).sszSize) (h₂ : scope C₂.m C₂.a ≠ (nd C₂).sszSize) :
    RunPair C₁ C₂ 0x1620 (V20 C₁) (V20 C₂) (MLc C₁ (st0 C₁)) (MLc C₂ (st0 C₂)) 0x1cbe (viewErr C₁ 2)
      (viewErr C₂ 2) (Frm C₁) (Frm C₂) := by
  have r₁ := c20Scope_acc g₁ cf₁ h₁
  have r₂ := c20Scope_acc g₂ cf₂ h₂
  have hA : c20Scope_acc_A (C := C₂) = c20Scope_acc_A (C := C₁) := by
    unfold c20Scope_acc_A; simp only [h.base]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_c20Pre (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (cf₁ : CF C₁) (cf₂ : CF C₂)
    (h₁ : scope C₁.m C₁.a = (nd C₁).sszSize) (h₂ : scope C₂.m C₂.a = (nd C₂).sszSize) :
    RunPair C₁ C₂ 0x1620 (V20 C₁) (V20 C₂) (MLc C₁ (st0 C₁)) (MLc C₂ (st0 C₂)) 0x163c (VLc C₁ 0) (VLc C₂ 0)
      (MLc C₁ (st0 C₁)) (MLc C₂ (st0 C₂)) := by
  have r₁ := c20Pre_acc g₁ cf₁ h₁
  have r₂ := c20Pre_acc g₂ cf₂ h₂
  have hA : c20Pre_acc_A (C := C₂) = c20Pre_acc_A (C := C₁) := by
    unfold c20Pre_acc_A; simp only [h.base, agr_ctx h, Agree2.nodeIndex g₁ h, agr_nodeAddr g₁ h]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_c20Exit (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (st : DState) :
    RunPair C₁ C₂ 0x163c (VLc C₁ (nd C₁).length) (VLc C₂ (nd C₁).length) (MLc C₁ st) (MLc C₂ st) 0x1c62
      (viewOk C₁) (viewOk C₂) (MLc C₁ st) (MLc C₂ st) := by
  have r₁ := c20Exit_acc g₁ st
  have r₂ := c20Exit_acc g₂ st
  have hn : (nd C₂).length = (nd C₁).length := by rw [Agree2.nd g₁ h]
  rw [hn] at r₂
  have hA : c20Exit_acc_A (C := C₂) = c20Exit_acc_A (C := C₁) := by
    unfold c20Exit_acc_A; simp only [h.base]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_c20Pre1 (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (cf₁ : CF C₁) (cf₂ : CF C₂) {k : Nat}
    (hk₁ : k < (nd C₁).length) (hk₂ : k < (nd C₂).length) (st : DState) :
    RunPair C₁ C₂ 0x163c (VLc C₁ k) (VLc C₂ k) (fun mem => Frm C₁ mem ∧ CurF C₁ st mem ∧ LocW C₁ [] mem)
      (fun mem => Frm C₂ mem ∧ CurF C₂ st mem ∧ LocW C₂ [] mem) 0x1656 (vCall C₁ k) (vCall C₂ k)
      (mCall C₁ st k) (mCall C₂ st k) := by
  have r₁ := c20Pre1_acc g₁ cf₁ hk₁ st
  have r₂ := c20Pre1_acc g₂ cf₂ hk₂ st
  have hA : c20Pre1_acc_A (C := C₂) = c20Pre1_acc_A (C := C₁) := by
    unfold c20Pre1_acc_A; simp only [h.base, Agree2.nd g₁ h, agr_nodeAddr g₁ h, Agree2.sp1 h]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_c20Bnez (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop}
    {x : Nat} (hx0 : x ≠ 0) (hx64 : x < 2 ^ 64) (h10₁ : R₁ 10 = some (ofN x)) (h10₂ : R₂ 10 = some (ofN x)) :
    RunPair C₁ C₂ 0x165a R₁ R₂ M₁ M₂ 0x1cbe (Function.update R₁ 0 (some 0)) (Function.update R₂ 0 (some 0)) M₁ M₂ := by
  have r₁ := c20Bnez_acc g₁ hx0 hx64 h10₁ (M := M₁)
  have r₂ := c20Bnez_acc g₂ hx0 hx64 h10₂ (M := M₂)
  have hA : c20Bnez_acc_A (C := C₂) = c20Bnez_acc_A (C := C₁) := by
    unfold c20Bnez_acc_A; simp only [h.base]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_c20Next (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (cf₁ : CF C₁) (cf₂ : CF C₂) {k : Nat}
    (hk₁ : k < (nd C₁).length) (hk₂ : k < (nd C₂).length) {R₁ R₂ : Regs} {M₁ M₂ : Memory → Prop}
    (h10₁ : R₁ 10 = some (ofN 0)) (h24₁ : R₁ 24 = some (ofN (eAddr C₁)))
    (h25₁ : R₁ 25 = some (ofN ((nd C₁).length - k)))
    (h26₁ : R₁ 26 = some (ofN ((sl C₁).p + k * (en C₁).memSize))) (hM₁ : ∀ mem, M₁ mem → Frm C₁ mem)
    (h10₂ : R₂ 10 = some (ofN 0)) (h24₂ : R₂ 24 = some (ofN (eAddr C₂)))
    (h25₂ : R₂ 25 = some (ofN ((nd C₂).length - k)))
    (h26₂ : R₂ 26 = some (ofN ((sl C₂).p + k * (en C₂).memSize))) (hM₂ : ∀ mem, M₂ mem → Frm C₂ mem) :
    RunPair C₁ C₂ 0x165a R₁ R₂ M₁ M₂ 0x163c
      (Function.update (Function.update (Function.update (Function.update R₁ 0 (some 0)) 6
        (some (ofN (en C₁).memSize))) 26 (some (ofN ((sl C₁).p + (k + 1) * (en C₁).memSize))))
        25 (some (ofN ((nd C₁).length - (k + 1)))))
      (Function.update (Function.update (Function.update (Function.update R₂ 0 (some 0)) 6
        (some (ofN (en C₂).memSize))) 26 (some (ofN ((sl C₂).p + (k + 1) * (en C₂).memSize))))
        25 (some (ofN ((nd C₂).length - (k + 1)))))
      M₁ M₂ := by
  have r₁ := c20Next_acc g₁ cf₁ hk₁ h10₁ h24₁ h25₁ h26₁ hM₁
  have r₂ := c20Next_acc g₂ cf₂ hk₂ h10₂ h24₂ h25₂ h26₂ hM₂
  have hA : c20Next_acc_A (C := C₂) = c20Next_acc_A (C := C₁) := by
    unfold c20Next_acc_A; simp only [h.base, Agree2.nd g₁ h, agr_nodeAddr g₁ h]
  rw [hA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

end

end Ssz.RISCV64.ssz_decode_value.Pub
