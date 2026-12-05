import SszProofs.RISCV64.ssz_decode_value.PubGEb1

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.ssz_decode_value.PathE
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.Proofs.Reference.CallSite.DecodeRel (nestedStop nestedStep)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

section
variable {C₁ C₂ : Call}

theorem offsets68_same (gp : GoodPair C₁ C₂) {count k : Nat} (hk : k < count)
    (tf : pos C₁.m C₁.a + 4 * count ≤ endAddr C₁.m C₁.a) :
    start68 C₂ k = start68 C₁ k ∧ stop68 C₂ count k = stop68 C₁ count k := by
  have g := gp.g₁
  have h := gp.agree
  unfold start68 stop68 nestedStop
  rw [Agree2.pos g h, Agree2.scope g h]
  refine ⟨agr_u32 g h (by omega) (by omega), ?_⟩
  split
  · exact agr_u32 g h (by omega) (by omega)
  · rfl

theorem pair_head68 (gp : GoodPair C₁ C₂) {count k : Nat} (cl : count < 2 ^ 62) (hk : k < count)
    (tf : pos C₁.m C₁.a + 4 * count ≤ endAddr C₁.m C₁.a) (st : DState) :
    RunPair C₁ C₂ 0x1824 (W68 C₁ count k) (W68 C₂ count k) (M68 C₁ st) (M68 C₂ st)
      0x187e (X68 C₁ count k) (X68 C₂ count k) (M68 C₁ st) (M68 C₂ st) := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  have tf₂ : pos C₂.m C₂.a + 4 * count ≤ endAddr C₂.m C₂.a := by
    rw [Agree2.pos g₁ h, Agree2.endAddr g₁ h]
    exact tf
  have r₁ := head68_acc g₁ cl hk tf (st := st)
  have r₂ := head68_acc g₂ cl hk tf₂ (st := st)
  have eqA : head68_acc_A (C := C₂) (k := k) (count := count) = head68_acc_A (C := C₁) (k := k) (count := count) := by
    unfold head68_acc_A
    simp only [h.base, Agree2.sp1 h, Agree2.pos g₁ h]
  rw [eqA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem callView_A68 (C : Call) (count k c : Nat) :
    ∀ x w, A68 C count k c x = some w → callView (Rc68 C count k) c x = some w := by
  unfold A68 keep
  wkrF

theorem g68_child (C : Call) (count k : Nat) (st : DState) :
    g68 C count st k = childOf C (nd C).element (sl68 st) (stop68 C count k - start68 C k) st := by
  simp only [g68, nestedStep, sl68, stop68, start68]

theorem pair_call68 (gp : GoodPair C₁ C₂) {count k : Nat} (cl : count < 2 ^ 62) (hk : k < count)
    (tf : pos C₁.m C₁.a + 4 * count ≤ endAddr C₁.m C₁.a) {st : DState}
    (hcall₁ : TopCall C₁.m C₁.a (nd C₁).element (sl68 st) (stop68 C₁ count k - start68 C₁ k) st)
    (hcall₂ : TopCall C₂.m C₂.a (nd C₁).element (sl68 st) (stop68 C₁ count k - start68 C₁ k) st)
    (hle : start68 C₁ k ≤ stop68 C₁ count k) (hst : stop68 C₁ count k < 2 ^ 64)
    (hw₁ : WalkStoresIn C₁.m C₁.a st) (hw₂ : WalkStoresIn C₂.m C₂.a st) :
    let v := g68 C₁ count st k
    RunPair C₁ C₂ 0x1824 (W68 C₁ count k) (W68 C₂ count k) (M68 C₁ st) (M68 C₂ st) 0x189c
      (A68 C₁ count k (codeOf v)) (A68 C₂ count k (codeOf v))
      (AfterM C₁ v (LocW C₁ (L68 C₁))) (AfterM C₂ v (LocW C₂ (L68 C₂))) := by
  have g₁ := gp.g₁
  have g₂ := gp.g₂
  have h := gp.agree
  obtain ⟨ht, hpos, hfp⟩ := callFit C₁.m C₁.a _ _ _ _ g₁.ent hcall₁
  obtain ⟨hsame, hstop⟩ := offsets68_same gp hk tf
  have r₁ := pre68_acc g₁ hle hst (st := st)
  have r₂ := pre68_acc g₂ (count := count) (k := k) (by rw [hsame, hstop]; exact hle)
    (by rw [hstop]; exact hst) (st := st)
  have eqA : pre68_acc_A (C := C₂) = pre68_acc_A (C := C₁) := by
    unfold pre68_acc_A
    simp only [h.base, Agree2.sp1 h, Agree2.cur h]
  rw [eqA] at r₂
  have R := RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2
  have r11₂ : Rc68 C₂ count k 11 = some (ofN ((D C₂.m C₂.a).nodeAddr (nd C₁).element)) := by
    unfold Rc68 PathE.eAddr
    rw [Agree2.nd g₁ h]
    rfl
  have S := selfCallAnyPair holdsOfResult gp at_718 (by have := span_ge; omega) (by decide) (by decide)
    hcall₁ hcall₂
    (fun hw m' sl hs => Ssz.Proofs.Reference.DecodeRequests2.write_call_fresh g₁.ent hw hcall₁ hw₁ hs)
    (fun hw m' sl hs => Ssz.Proofs.Reference.DecodeRequests2.write_call_fresh g₂.ent hw hcall₂ hw₂ hs)
    ht hpos hfp (locWF (L68_fit C₁)) (locWF (L68_fit C₂))
    (R₁ := Rc68 C₁ count k) (R₂ := Rc68 C₂ count k) rfl rfl rfl rfl rfl rfl rfl r11₂ rfl rfl
  rw [childOfAgree g₁ h hcall₁] at S
  have R' : RunPair C₁ C₂ 0x187e (X68 C₁ count k) (X68 C₂ count k) (M68 C₁ st) (M68 C₂ st)
      0x1898 (Rc68 C₁ count k) (Rc68 C₂ count k)
      (CallM C₁ (sl68 st) (stop68 C₁ count k - start68 C₁ k) st (LocW C₁ (L68 C₁)))
      (CallM C₂ (sl68 st) (stop68 C₁ count k - start68 C₁ k) st (LocW C₂ (L68 C₂))) :=
    R.mono (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun mem h => by rw [hsame, hstop] at h; exact h)
  dsimp only
  rw [g68_child]
  have Mid := (pair_head68 gp cl hk tf st).trans (R'.trans S)
  intro p₁ p₂ s₁ s₂ st₁ st₂
  obtain ⟨t₁, t₂, A, n₁, n₂, cs₁, cs₂, hc₁, hc₂, r₁, r₂, u₁, u₂⟩ := Mid p₁ p₂ s₁ s₂ st₁ st₂
  refine ⟨t₁, t₂, A, n₁, n₂, cs₁, cs₂, hc₁, hc₂, r₁, r₂,
    ⟨u₁.pc, u₁.auth, ?_, u₁.mem⟩, ⟨u₂.pc, u₂.auth, ?_, u₂.mem⟩⟩
  · intro x w hw
    exact u₁.known x w (callView_A68 C₁ count k _ x w hw)
  · intro x w hw
    exact u₂.known x w (callView_A68 C₂ count k _ x w hw)

theorem pair_err68 (gp : GoodPair C₁ C₂) {count k x : Nat} (hx0 : x ≠ 0) (hx64 : x < 2 ^ 64) :
    RunPair C₁ C₂ 0x189c (A68 C₁ count k x) (A68 C₂ count k x) (AfterM C₁ (.error x) (LocW C₁ (L68 C₁)))
      (AfterM C₂ (.error x) (LocW C₂ (L68 C₂))) 0x18fe (viewErr C₁ x) (viewErr C₂ x) (Frm C₁) (Frm C₂) := by
  have r₁ := err68_acc gp.g₁ (count := count) (k := k) hx0 hx64
  have r₂ := err68_acc gp.g₂ (count := count) (k := k) hx0 hx64
  have eqA : err68_acc_A (C := C₂) = err68_acc_A (C := C₁) := by unfold err68_acc_A; rw [gp.agree.base]
  rw [eqA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

theorem pair_ok68 (gp : GoodPair C₁ C₂) {count k : Nat} (st : DState) :
    RunPair C₁ C₂ 0x189c (A68 C₁ count k 0) (A68 C₂ count k 0) (AfterM C₁ (.ok st) (LocW C₁ (L68 C₁)))
      (AfterM C₂ (.ok st) (LocW C₂ (L68 C₂))) 0x1824 (W68 C₁ count (k + 1)) (W68 C₂ count (k + 1))
      (AfterM C₁ (.ok st) (LocW C₁ (L68 C₁))) (AfterM C₂ (.ok st) (LocW C₂ (L68 C₂))) := by
  have r₁ := ok68_acc gp.g₁ (count := count) (k := k) (st2 := st)
  have r₂ := ok68_acc gp.g₂ (count := count) (k := k) (st2 := st)
  have eqA : ok68_acc_A (C := C₂) = ok68_acc_A (C := C₁) := by unfold ok68_acc_A; rw [gp.agree.base]
  rw [eqA] at r₂
  exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2

end

end Ssz.RISCV64.ssz_decode_value.Pub
