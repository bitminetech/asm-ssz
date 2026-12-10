import SszProofs.RISCV64.ssz_decode_value.PubGB5
import SszProofs.RISCV64.ssz_decode_value.PubGB6

/-! Group B for two calls (public trace): the loops by induction with the pair invariant: the
`BitList` scan (`scanPair`), the log2 loop (`logPair`), and `COPY_IN` (`cpInPair`). -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

section
variable {C₁ C₂ : Call}

/-- A byte of the encoding as the memory sees it, for two calls. -/
theorem gbMem (g : Good C₁) (h : Agree2 C₁ C₂) {x : Nat} (h1 : pos C₁.m C₁.a ≤ x)
    (h2 : x < endAddr C₁.m C₁.a) : C₂.m (BitVec.ofNat 64 x) = C₁.m (BitVec.ofNat 64 x) := by
  have := gbByte g h h1 h2
  unfold Ssz.Layout.byteAt at this
  exact congrArg UInt8.toBitVec this

/-- The `BitList` scan from byte `j`, for two calls. -/
theorem scanPair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂)
    (hPS : (sB C₁).pos + scope C₁.m C₁.a ≤ endAddr C₁.m C₁.a) :
    ∀ k j, scope C₁.m C₁.a - j = k → j ≤ scope C₁.m C₁.a →
      (∀ i < j, (byteAt C₁.m ((sB C₁).pos + i)).toNat = 0) →
      RunPair C₁ C₂ 0x173c (bY C₁ j) (bY C₂ j) (MA C₁) (MA C₂) 0x1cbe (viewErr C₁ (scanCode C₁))
        (viewErr C₂ (scanCode C₂)) (Frm C₁) (Frm C₂) := by
  have hS := Agree2.scope g₁ h
  have hB := gbSB g₁ h
  have hE := Agree2.endAddr g₁ h
  have hP := sB_pos C₁
  have hPS₂ : (sB C₂).pos + scope C₂.m C₂.a ≤ endAddr C₂.m C₂.a := by rw [hB, hS, hE]; exact hPS
  have hsc : scanCode C₂ = scanCode C₁ := gbScan g₁ h (by omega)
  intro k
  induction k with
  | zero =>
    intro j hd hj hz
    have hjS : j = scope C₁.m C₁.a := by omega
    subst hjS
    have hc : scanCode C₁ = 13 := by
      unfold scanCode
      rw [if_pos (List.all_eq_true.mpr fun k hk => by
        have := hz k (List.mem_range.mp hk); simp [this])]
    have e := scanEnd_pair g₁ g₂ h hPS hPS₂
    rw [hS] at e
    rw [hsc, hc]
    exact e
  | succ k ih =>
    intro j hd hj hz
    have hjS : j < scope C₁.m C₁.a := by omega
    have hjS₂ : j < scope C₂.m C₂.a := by rw [hS]; exact hjS
    have hbm : C₂.m (BitVec.ofNat 64 ((sB C₁).pos + j)) = C₁.m (BitVec.ofNat 64 ((sB C₁).pos + j)) :=
      gbMem g₁ h (by omega) (by omega)
    by_cases hb : (C₁.m (ofN ((sB C₁).pos + j))).toNat = 0
    · have hb₂ : (C₂.m (ofN ((sB C₂).pos + j))).toNat = 0 := by rw [hB, hbm]; exact hb
      have st := scanZ_pair g₁ g₂ h j hPS hjS hb hPS₂ hjS₂ hb₂
      exact st.trans (ih (j + 1) (by omega) (by omega) (fun i hi => by
        by_cases e : i = j
        · subst e; exact hb
        · exact hz i (by omega)))
    · have hb₂ : ¬(C₂.m (ofN ((sB C₂).pos + j))).toNat = 0 := by rw [hB, hbm]; exact hb
      have hc : scanCode C₁ = 14 := by
        unfold scanCode
        rw [if_neg (fun h => hb (by
          have := List.all_eq_true.mp h j (List.mem_range.mpr hjS)
          simp only [decide_eq_true_eq] at this; exact this))]
      have st := scanNZ_pair g₁ g₂ h j hPS hjS hb hPS₂ hjS₂ hb₂
      rw [hsc, hc]
      exact st

/-- The log2 loop from shift `i`, for two calls. -/
theorem logPair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) (hl : (lastB C₁).toNat ≠ 0)
    (h0 : scope C₁.m C₁.a ≠ 0) (h2 : ¬endAddr C₁.m C₁.a < (sB C₁).pos + scope C₁.m C₁.a) :
    ∀ k i, dB C₁ - i = k → i ≤ dB C₁ →
      RunPair C₁ C₂ 0x174e (bZ C₁ i) (bZ C₂ i) (MA C₁) (MA C₂) 0x175a (bZE C₁) (bZE C₂) (MA C₁) (MA C₂) := by
  have hl₂ : (lastB C₂).toNat ≠ 0 := by rw [gbLast g₁ h h0 h2]; exact hl
  have hd := gbD g₁ h h0 h2
  intro k
  induction k with
  | zero =>
    intro i hdd hi
    have hid : i = dB C₁ := by omega
    subst hid
    have e := logEnd_pair g₁ g₂ h hl hl₂
    rw [hd] at e
    exact e
  | succ k ih =>
    intro i hdd hi
    have hid : i < dB C₁ := by omega
    have hid₂ : i < dB C₂ := by rw [hd]; exact hid
    exact (logStep_pair g₁ g₂ h i hl hid hl₂ hid₂).trans (ih (i + 1) (by omega) (by omega))

/-- The view of the byte loop keeps the registers it does not set. -/
theorem gbcpV_keep {R : Regs} (h29 : R 29 = none) (h30 : R 30 = none) (h31 : R 31 = none) (c src n j : Nat) :
    ∀ x v, R x = some v → cpV R c src n j x = some v := by
  intro x v hx
  unfold cpV
  by_cases e31 : x = 31
  · subst e31; rw [h31] at hx; cases hx
  rw [Function.update_of_ne e31]
  by_cases e30 : x = 30
  · subst e30; rw [h30] at hx; cases hx
  rw [Function.update_of_ne e30]
  by_cases e29 : x = 29
  · subst e29; rw [h29] at hx; cases hx
  rw [Function.update_of_ne e29]
  exact hx

/-- The byte loop of `COPY_IN` from byte `j`, for two calls. -/
theorem cpLoopPair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) {N : Nat} {d l : Reg} (L : CopyIn N d l)
    {R₁ R₂ : Regs} (h0₁ : R₁ 0 = none) (h16₁ : R₁ 16 = none) (h0₂ : R₂ 0 = none) (h16₂ : R₂ 16 = none)
    (hw₁ : writes C₁.m C₁.a = true) (hw₂ : writes C₂.m C₂.a = true) {st₁ st₂ : DState} {c src n : Nat}
    (hn : n < 2 ^ 64) (hfit : c + n ≤ 2 ^ 64)
    (hdst₁ : ∀ j < n, VR C₁ (ofN (c + j))) (hdst₂ : ∀ j < n, VR C₂ (ofN (c + j)))
    (hsrc₁ : ∀ j < n, pos C₁.m C₁.a ≤ src + j ∧ src + j < endAddr C₁.m C₁.a)
    (hsrc₂ : ∀ j < n, pos C₂.m C₂.a ≤ src + j ∧ src + j < endAddr C₂.m C₂.a) :
    ∀ k j, n - j = k → j ≤ n →
      RunPair C₁ C₂ (N + 14) (cpV R₁ c src n j) (cpV R₂ c src n j) (cpM C₁ st₁ c src j) (cpM C₂ st₂ c src j)
        (N + 0x22) (cpV R₁ c src n n) (cpV R₂ c src n n) (cpM C₁ st₁ c src n) (cpM C₂ st₂ c src n) := by
  intro k
  induction k with
  | zero =>
    intro j hd hj
    have hj' : j = n := by omega
    rw [hj']
    have r₁ := cpEnd_acc g₁ L h0₁ (st := st₁) (c := c) (src := src) (n := n)
    have r₂ := cpEnd_acc g₂ L h0₂ (st := st₂) (c := c) (src := src) (n := n)
    have hA : cpEnd_acc_A (C := C₂) (N := N) = cpEnd_acc_A (C := C₁) (N := N) := by
      unfold cpEnd_acc_A; simp only [h.base]
    rw [hA] at r₂
    exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2
  | succ k ih =>
    intro j hd hj
    have hjn : j < n := by omega
    have r₁ := cpStep_acc g₁ L h0₁ h16₁ hw₁ (st := st₁) (c := c) (src := src) (n := n) hn j hjn (by omega)
      (hdst₁ j hjn) (hsrc₁ j hjn)
    have r₂ := cpStep_acc g₂ L h0₂ h16₂ hw₂ (st := st₂) (c := c) (src := src) (n := n) hn j hjn (by omega)
      (hdst₂ j hjn) (hsrc₂ j hjn)
    have hA : cpStep_acc_A (C := C₂) (N := N) (c := c) (src := src) (j := j) =
        cpStep_acc_A (C := C₁) (N := N) (c := c) (src := src) (j := j) := by
      unfold cpStep_acc_A; simp only [h.base]
    rw [hA] at r₂
    exact (RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2).trans (ih (j + 1) (by omega) (by omega))

/-- `COPY_IN` at `N`, for two calls (the pair form of `copyIn`). -/
theorem cpInPair (g₁ : Good C₁) (g₂ : Good C₂) (h : Agree2 C₁ C₂) {N : Nat} {d l : Reg} (L : CopyIn N d l)
    {R₁ R₂ : Regs} (h0₁ : R₁ 0 = none) (h16₁ : R₁ 16 = none) (h29₁ : R₁ 29 = none) (h30₁ : R₁ 30 = none)
    (h31₁ : R₁ 31 = none) (h0₂ : R₂ 0 = none) (h16₂ : R₂ 16 = none) (h29₂ : R₂ 29 = none)
    (h30₂ : R₂ 30 = none) (h31₂ : R₂ 31 = none)
    (d16 : d ≠ 16) (d0 : d ≠ 0) (l29 : l ≠ 29) (l30 : l ≠ 30) (l16 : l ≠ 16)
    {c src n : Nat} (h9₁ : R₁ 9 = some (ofN C₁.a.ctx)) (h9₂ : R₂ 9 = some (ofN C₂.a.ctx))
    (h7₁ : R₁ 7 = some (ofN src)) (h7₂ : R₂ 7 = some (ofN src)) (hd₁ : R₁ d = some (ofN c))
    (hd₂ : R₂ d = some (ofN c)) (hl₁ : R₁ l = some (ofN n)) (hl₂ : R₂ l = some (ofN n)) (hn : n < 2 ^ 64)
    {st₁ st₂ : DState}
    (hW₁ : writes C₁.m C₁.a = true → c + n ≤ 2 ^ 64 ∧ (∀ j < n, VR C₁ (ofN (c + j))) ∧
      ∀ j < n, pos C₁.m C₁.a ≤ src + j ∧ src + j < endAddr C₁.m C₁.a)
    (hW₂ : writes C₂.m C₂.a = true → c + n ≤ 2 ^ 64 ∧ (∀ j < n, VR C₂ (ofN (c + j))) ∧
      ∀ j < n, pos C₂.m C₂.a ≤ src + j ∧ src + j < endAddr C₂.m C₂.a) :
    RunPair C₁ C₂ N R₁ R₂ (fun mem => Frm C₁ mem ∧ Cur C₁ st₁ mem) (fun mem => Frm C₂ mem ∧ Cur C₂ st₂ mem)
      (N + 0x22) R₁ R₂ (cpM C₁ st₁ c src n) (cpM C₂ st₂ c src n) := by
  rcases g₁.ctxW01 with w0 | w1
  · have hw₁ : writes C₁.m C₁.a = false := by
      cases e : writes C₁.m C₁.a
      · rfl
      · rw [g₁.writes_iff, w0] at e; exact absurd e (by decide)
    have w0₂ : ctxWrite C₂.m C₂.a.ctx = 0 := by rw [Agree2.ctxWrite g₁ h]; exact w0
    have hw₂ : writes C₂.m C₂.a = false := by
      cases e : writes C₂.m C₂.a
      · rfl
      · rw [g₂.writes_iff, w0₂] at e; exact absurd e (by decide)
    have r₁ := cpPreM_acc g₁ L h0₁ h16₁ (c := c) (src := src) (n := n) h9₁ (st := st₁) w0 hw₁
    have r₂ := cpPreM_acc g₂ L h0₂ h16₂ (c := c) (src := src) (n := n) h9₂ (st := st₂) w0₂ hw₂
    have hA : cpPreM_acc_A (C := C₂) (N := N) = cpPreM_acc_A (C := C₁) (N := N) := by
      unfold cpPreM_acc_A; simp only [h.base, h.ctx]
    rw [hA] at r₂
    exact RunPair.ofRun r₁.2.1 r₂.2.1 r₁.2.2.2 r₂.2.2.2
  · have w1₂ : ctxWrite C₂.m C₂.a.ctx = 1 := by rw [Agree2.ctxWrite g₁ h]; exact w1
    have hw₁ : writes C₁.m C₁.a = true := g₁.writes_iff.mpr w1
    have hw₂ : writes C₂.m C₂.a = true := g₂.writes_iff.mpr w1₂
    obtain ⟨hfit, hdst₁, hsrc₁⟩ := hW₁ hw₁
    obtain ⟨-, hdst₂, hsrc₂⟩ := hW₂ hw₂
    have p₁ := cpPreW_acc g₁ L h0₁ h16₁ h29₁ h30₁ h31₁ d16 d0 l29 l30 l16 (c := c) (src := src) (n := n)
      h9₁ h7₁ hd₁ hl₁ (st := st₁) w1
    have p₂ := cpPreW_acc g₂ L h0₂ h16₂ h29₂ h30₂ h31₂ d16 d0 l29 l30 l16 (c := c) (src := src) (n := n)
      h9₂ h7₂ hd₂ hl₂ (st := st₂) w1₂
    have hA : cpPreW_acc_A (C := C₂) (N := N) = cpPreW_acc_A (C := C₁) (N := N) := by
      unfold cpPreW_acc_A; simp only [h.base, h.ctx]
    rw [hA] at p₂
    have pre := RunPair.ofRun p₁.2.1 p₂.2.1 p₁.2.2.2 p₂.2.2.2
    have Lp := cpLoopPair g₁ g₂ h L h0₁ h16₁ h0₂ h16₂ hw₁ hw₂ (st₁ := st₁) (st₂ := st₂) hn hfit hdst₁ hdst₂
      hsrc₁ hsrc₂ n 0 (by omega) (by omega)
    exact (pre.trans Lp).mono (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
      (gbcpV_keep h29₁ h30₁ h31₁ c src n n) (gbcpV_keep h29₂ h30₂ h31₂ c src n n) (fun _ h => h) (fun _ h => h)

end

end Ssz.RISCV64.ssz_decode_value.Pub
