import SszProofs.ARM64.ssz_child_level.PubVals
import SszProofs.ARM64.ssz_value_level.Public

/-!
`Ssz.ARM64.ssz_child_level.public_trace`: two calls from entries with the same
public machine state and the same readable bytes have the same events (`trC`),
so the same reads, writes, calls and step count.

The events up to the BL depend on the loads of `ssz_child_level` (`preTr_same`);
the callee's events on its loads (`trOf_eq`, `okR24`), which read readable bytes
or the 24 slot bytes, whose values (`vals_same`) are the same in both calls.
-/

namespace Ssz.ARM64.ssz_child_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ChildLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits modeVariable descriptorAt descriptorBytes)
open Ssz.Reference (walkFrom valueLevel childLevel childGap)
open Ssz.Proofs.Reference
open Ssz.ARM64.ssz_value_level (Rd8)
open Ssz.Proofs.Reference.ChildSlot (childSlot)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-! ## Congruence of the event lists -/

theorem loopTr_congr (base S : BitVec 64) (m1 m2 : Memory) :
    ∀ n v, (∀ k, k < n → m1.read64 (vAt m1 k v + 0#64) = m2.read64 (vAt m1 k v + 0#64)) →
      loopTr base S m1 n v = loopTr base S m2 n v ∧ vAt m1 n v = vAt m2 n v
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, v, h => by
    have h0 : m1.read64 (v + 0#64) = m2.read64 (v + 0#64) := h 0 (by omega)
    obtain ⟨ih1, ih2⟩ := loopTr_congr base S m1 m2 n (v + m1.read64 (v + 0#64))
      (fun k hk => by have := h (k + 1) (by omega); simpa [vAt] using this)
    refine ⟨?_, ?_⟩
    · unfold loopTr; rw [ih1, h0]
    · show vAt m1 n (v + m1.read64 (v + 0#64)) = vAt m2 n (v + m2.read64 (v + 0#64))
      rw [ih2, h0]

theorem varTr_congr (base S L I : BitVec 64) (m1 m2 : Memory) (h64 : m1.read64 (L + 64#64) = m2.read64 (L + 64#64))
    (h72 : m1.read64 (L + 72#64) = m2.read64 (L + 72#64)) (h24 : m1.read64 (L + 24#64) = m2.read64 (L + 24#64))
    (hl : ∀ k, k < nOf m1 L I → m1.read64 (vAt m1 k (v0Of m1 L I) + 0#64) = m2.read64 (vAt m1 k (v0Of m1 L I) + 0#64)) :
    varTr base S L I m1 = varTr base S L I m2 ∧ varV m1 L I = varV m2 L I := by
  have er : restartOf m1 L I ↔ restartOf m2 L I := by simp only [restartOf, wiOf, h64]
  have ei : i0Of m1 L I = i0Of m2 L I := by simp only [i0Of, restartOf, wiOf, h64]
  have en : nOf m1 L I = nOf m2 L I := by simp only [nOf, ei]
  have ev : v0Of m1 L I = v0Of m2 L I := by simp only [v0Of, restartOf, wiOf, bbOf, wvOf, h64, h72, h24]
  obtain ⟨c1, c2⟩ := loopTr_congr base S m1 m2 _ _ hl
  refine ⟨?_, ?_⟩
  · unfold varTr; rw [c1]; simp only [er, en, ev]
  · unfold varV; rw [c2]; simp only [en, ev]

theorem contTr_congr (base S L C I : BitVec 64) (m1 m2 : Memory) (h16 : m1.read64 (L + 16#64) = m2.read64 (L + 16#64))
    (hE : m1.read64 (cN m1 L + 16#64) = m2.read64 (cN m1 L + 16#64))
    (hF : m1.read64 (C + 8#64) = m2.read64 (C + 8#64)) :
    contTr base S L C I m1 = contTr base S L C I m2 ∧ cR m1 L C I = cR m2 L C I := by
  have eN : cN m1 L = cN m2 L := h16
  have eR : cR m1 L C I = cR m2 L C I := by
    show m1.read64 (C + 8#64) + ((m1.read64 (cN m1 L + 16#64) + I) <<< 5) =
      m2.read64 (C + 8#64) + ((m2.read64 (cN m2 L + 16#64) + I) <<< 5)
    rw [hF, hE, eN]
  refine ⟨?_, eR⟩
  unfold contTr contHead; rw [eN, eR]

/-- The events of POSITIONS mode depend on the loads of the scan. -/
theorem scan_congr (S : BitVec 64) (base : BitVec 64) (m1 m2 : Memory) (I : BitVec 64) :
    ∀ n P, (∀ j, j < n → m1.read64 (P + BitVec.ofNat 64 (32 * j) + 24#64) = m2.read64 (P + BitVec.ofNat 64 (32 * j) + 24#64)) →
      scanTr base S m1 I n P = scanTr base S m2 I n P ∧ scanK m1 I n P = scanK m2 I n P
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, P, h => by
    have h0 : m1.read64 (P + 24#64) = m2.read64 (P + 24#64) := by
      have := h 0 (by omega); simpa using this
    obtain ⟨ih1, ih2⟩ := scan_congr S base m1 m2 I n (P + 32#64) (fun j hj => by
      have := h (j + 1) (by omega)
      have e : P + BitVec.ofNat 64 (32 * (j + 1)) = P + 32#64 + BitVec.ofNat 64 (32 * j) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rw [e] at this; exact this)
    refine ⟨?_, ?_⟩
    · unfold scanTr; rw [ih1, h0]
    · unfold scanK; rw [ih2, h0]

theorem posTr_congr (base S L C I : BitVec 64) (m1 m2 : Memory) (h16 : m1.read64 (L + 16#64) = m2.read64 (L + 16#64))
    (hE : m1.read64 (cN m1 L + 16#64) = m2.read64 (cN m1 L + 16#64))
    (hF : m1.read64 (C + 8#64) = m2.read64 (C + 8#64))
    (hn : m1.read64 (cN m1 L + 8#64) = m2.read64 (cN m1 L + 8#64))
    (hs : ∀ j, j < (m1.read64 (cN m1 L + 8#64)).toNat → m1.read64 (r0Of m1 L C + BitVec.ofNat 64 (32 * j) + 24#64) =
      m2.read64 (r0Of m1 L C + BitVec.ofNat 64 (32 * j) + 24#64)) :
    posTr base S L C I m1 = posTr base S L C I m2 ∧ posIdxOf m1 L C I = posIdxOf m2 L C I := by
  have eN : cN m1 L = cN m2 L := h16
  have eR : r0Of m1 L C = r0Of m2 L C := by
    show m1.read64 (C + 8#64) + (m1.read64 (cN m1 L + 16#64) <<< 5) =
      m2.read64 (C + 8#64) + (m2.read64 (cN m2 L + 16#64) <<< 5)
    rw [hF, hE, eN]
  have en : m1.read64 (cN m2 L + 8#64) = m2.read64 (cN m2 L + 8#64) := by rw [← eN]; exact hn
  obtain ⟨c1, c2⟩ := scan_congr S base m1 m2 I (m1.read64 (cN m1 L + 8#64)).toNat (r0Of m1 L C) hs
  refine ⟨?_, ?_⟩
  · unfold posTr posPre contHead
    rw [c1, c2, eN, eR, en]
  · unfold posIdxOf; rw [c2, eN, eR, en]

theorem scanSh_get (m : Crypto.Baseline.Memory) (a : Args) :
    ∀ n P, ScanSh m a n P → ∀ j, j < n → ∀ p, Within (P + BitVec.ofNat 64 (32 * j) + 24#64) 8 p →
      DescCtx m a p
  | 0, _, _, j, hj => absurd hj (by omega)
  | n + 1, P, h, j, hj => by
    rcases j with _ | j
    · intro p hp
      have : P + BitVec.ofNat 64 (32 * 0) + 24#64 = P + 24#64 := by simp
      rw [this] at hp
      exact h.1 p hp
    · intro p hp
      have e : P + BitVec.ofNat 64 (32 * (j + 1)) = P + 32#64 + BitVec.ofNat 64 (32 * j) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rw [e] at hp
      exact scanSh_get m a n (P + 32#64) h.2 j (by omega) p hp

/-- The callee's events depend on its argument registers, SP and the bytes it loads. -/
theorem trOf_eq {base : BitVec 64} {s1 s2 : State} {P : BitVec 64 → Prop}
    (ok : Ssz.ARM64.ssz_value_level.OkR P s1) (hsp : s1.sp = s2.sp)
    (r0 : s1.readReg64 (.gpr 0#5) = s2.readReg64 (.gpr 0#5)) (r1 : s1.readReg64 (.gpr 1#5) = s2.readReg64 (.gpr 1#5))
    (r2 : s1.readReg64 (.gpr 2#5) = s2.readReg64 (.gpr 2#5)) (r3 : s1.readReg64 (.gpr 3#5) = s2.readReg64 (.gpr 3#5))
    (rs : ∀ A, Ssz.ARM64.ssz_value_level.Rd8 P A → s1.mem.read64 A = s2.mem.read64 A) :
    Ssz.ARM64.ssz_value_level.trOf base s1 = Ssz.ARM64.ssz_value_level.trOf base s2 := by
  open Ssz.ARM64.ssz_value_level in
  have vp : vP s1 = vP s2 := by unfold vP; rw [rs _ ok.sl0, show aS s1 = aS s2 from r2]
  open Ssz.ARM64.ssz_value_level in
  have vf : vForm s1 = vForm s2 := by unfold vForm; rw [rs _ ok.sl16, show aS s1 = aS s2 from r2]
  open Ssz.ARM64.ssz_value_level in
  have vk : vKind s1 = vKind s2 := by unfold vKind; rw [rs _ ok.n0, show aN s1 = aN s2 from r1]
  open Ssz.ARM64.ssz_value_level in
  have vs : vSsz s1 = vSsz s2 := by unfold vSsz; rw [rs _ ok.n24, show aN s1 = aN s2 from r1]
  open Ssz.ARM64.ssz_value_level in
  have ea : EA s1 = EA s2 := by unfold EA; rw [rs _ ok.c0, rs _ ok.n16, show aC s1 = aC s2 from r0, show aN s1 = aN s2 from r1]
  open Ssz.ARM64.ssz_value_level in
  have q : ∀ R : R30 P (EA s1) (vEsz s1) (vEkd s1), Q30 (vEsz s1) (vEkd s1) (vEsz s2) (vEkd s2) := by
    intro R
    refine ⟨?_, fun hz => ?_⟩
    · unfold vEsz; rw [rs _ R.sz, ea]
    · unfold vEkd; rw [rs _ (R.kd hz), ea]
  open Ssz.ARM64.ssz_value_level in
  have vch : vCh s1 = vCh s2 := by unfold vCh; rw [rs _ ok.n56, show aN s1 = aN s2 from r1]
  open Ssz.ARM64.ssz_value_level in
  have vfa : vKind s1 = 9#64 → vCh s1 = spineCh → vFA s1 = vFA s2 := by
    intro k9 hs
    obtain ⟨h16, h8, -⟩ := (ok.c40 k9).spine hs
    unfold vFA
    rw [rs _ h8, rs _ h16, rs _ ok.n8, show aC s1 = aC s2 from r0, show aN s1 = aN s2 from r1]
  open Ssz.ARM64.ssz_value_level in
  unfold trOf
  open Ssz.ARM64.ssz_value_level in
  rw [trV_congr (fun hf k9 k4 k6 => q (ok.elem.2 (fun h => absurd h hf) k9 k4 k6))
    (fun hf hz k9 k4 k6 => q (ok.elem.2 (fun _ => hz) k9 k4 k6)) (fun hf hz k7 => q (ok.elem.1 hf hz k7)) vfa]
  open Ssz.ARM64.ssz_value_level in
  rw [hsp, show Lv s1 = Lv s2 from r3, show aN s1 = aN s2 from r1, show aC s1 = aC s2 from r0,
    show aS s1 = aS s2 from r2, vp, vf, vk, vs, ea, vch]

/-! ## Two calls -/

section

variable {e₁ e₂ : Env} {m₁ m₂ : Crypto.Baseline.Memory} {a : Args}

theorem stack_iff (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂) (p : BitVec 64) :
    stack e₁ p ↔ stack e₂ p := by
  unfold stack; rw [adm₁.stackBytes, adm₂.stackBytes, pub.2.2.2.2.1]

theorem m0_same (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (same : ∀ p, readable m₁ a p → m₁ p = m₂ p) {p : BitVec 64} (hr : readable m₁ a p) :
    (m0 e₁.state).read8 p = (m0 e₂.state).read8 p := by
  have hs := notStack adm₁ (Or.inl hr)
  rw [m0_byte adm₁ hs, m0_byte adm₂ (fun h => hs ((stack_iff adm₁ adm₂ pub p).mpr h)), same p hr]

theorem rdEq (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (same : ∀ p, readable m₁ a p → m₁ p = m₂ p) {A : BitVec 64} (h : Rd8 (readable m₁ a) A) :
    (m0 e₁.state).read64 A = (m0 e₂.state).read64 A :=
  (read64_congr fun i hi => (m0_same adm₁ adm₂ pub same (h _ (within_offset A i 8 hi (by omega)))).symm).symm

theorem rdR (he : entry m₁ a) (adm : Adm e₁ m₁ a) (j : Nat) (hj : j + 8 ≤ 96) :
    Rd8 (readable m₁ a) (cL e₁.state + BitVec.ofNat 64 j) := by
  have hf := lvl_fit he
  rw [cL_eq adm]
  exact nat8 (by omega) fun p hp => Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at *; unfold Ssz.Layout.levelSize; omega))

/-- The values of the two calls that do not depend on the child slot. -/
structure ValsBase (s₁ s₂ : State) : Prop where
  sp : s₂.sp = s₁.sp
  S : S0 s₂ = S0 s₁
  C : cC s₂ = cC s₁
  L : cL s₂ = cL s₁
  X : cX s₂ = cX s₁
  H : cH s₂ = cH s₁
  M : cM s₂ = cM s₁
  I : cI s₂ = cI s₁
  V : cM s₁ = 2#64 → varV (m0 s₂) (cL s₂) (cI s₂) = varV (m0 s₁) (cL s₁) (cI s₁)

/-- The values of the two calls. -/
structure ValsSame (s₁ s₂ : State) extends ValsBase s₁ s₂ : Prop where
  P : slotP s₂ = slotP s₁
  B : slotB s₂ = slotB s₁
  F : slotF s₂ = slotF s₁
  A : argA s₂ = argA s₁

theorem vals_base (he₁ : entry m₁ a) (he₂ : entry m₂ a) (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a)
    (pub : SamePublic e₁ e₂) (same : ∀ p, readable m₁ a p → m₁ p = m₂ p) : ValsBase e₁.state e₂.state := by
  have ag : Frame.AgreeOn (readable m₁ a) m₁ m₂ := fun p h => (same p h).symm
  obtain ⟨hD, hL, hk⟩ := Frame.ChildLevelFrame.args_frame he₁ ag
  have hA := Frame.ChildLevelFrame.slotAgree he₁ ag
  have hsp : e₂.state.sp = e₁.state.sp := pub.2.2.2.2.1.symm
  refine ⟨hsp, by rw [S0_eq, S0_eq, hsp], by rw [cC_eq adm₂, cC_eq adm₁], by rw [cL_eq adm₂, cL_eq adm₁],
    by rw [cX_eq adm₂, cX_eq adm₁], by rw [cH_eq adm₂, cH_eq adm₁], by rw [cM_eq he₂ adm₂, cM_eq he₁ adm₁, hL],
    by rw [cI_eq he₂ adm₂, cI_eq he₁ adm₁, hk], fun h2 => ?_⟩
  have hm := (var_iff he₁ adm₁).mp h2
  have hm2 : (L m₂ a).mode = modeVariable := by rw [hL]; exact hm
  rw [varV_eq he₂ adm₂ hm2, varV_eq he₁ adm₁ hm, hL, hk,
    Frame.walk_frame_level hA he₁.2.1 hm _ (Nat.le_of_lt he₁.2.2.2.2.2.2.2.1)]

theorem vals_same (he₁ : entry m₁ a) (he₂ : entry m₂ a) (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a)
    (hg : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = false) (pub : SamePublic e₁ e₂) (same : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    ValsSame e₁.state e₂.state := by
  have ag : Frame.AgreeOn (readable m₁ a) m₁ m₂ := fun p h => (same p h).symm
  obtain ⟨hD, hL, hk⟩ := Frame.ChildLevelFrame.args_frame he₁ ag
  have hA := Frame.ChildLevelFrame.slotAgree he₁ ag
  have hg₂ : childGap (D m₂ a) (L m₂ a) (idx m₂ a) = false := by
    rw [hL, hk, Frame.childGap_same hD]; exact hg
  have hcs : Ref.cs m₂ a = Ref.cs m₁ a := by
    show childSlot (D m₂ a) m₂ (L m₂ a) (idx m₂ a) = childSlot (D m₁ a) m₁ (L m₁ a) (idx m₁ a)
    rw [hL, hk]
    by_cases hp : (L m₁ a).mode = Ssz.Layout.modePositions
    · obtain ⟨f, hf⟩ := ChildSlot.positionField_of_not_gap _ _ _ hp hg
      have hf2 : (D m₂ a).positionField (((D m₂ a).node? ((D m₂ a).nodeIndex (L m₁ a).a)).getD default)
          (idx m₁ a) = some f := by
        simp only [Frame.positionField_same hD, hD.node, Frame.nodeIndex_same hD]
        exact hf
      rw [ChildSlot.childSlot_pos _ m₁ _ _ hp f hf, ChildSlot.childSlot_pos _ m₂ _ _ hp f hf2]
    · exact Frame.childSlot_frame hA he₁.2.1 he₁.2.2.2.2.2.2.2.1
  obtain ⟨p1, b1, f1, a1⟩ := slot_vals he₁ adm₁ hg
  obtain ⟨p2, b2, f2, a2⟩ := slot_vals he₂ adm₂ hg₂
  exact ⟨vals_base he₁ he₂ adm₁ adm₂ pub same, by rw [p2, p1, hcs], by rw [b2, b1, hcs], by rw [f2, f1, hcs],
    by rw [a2, a1, hcs, Frame.nodeAddr_same hD]⟩

end

section

variable {e₁ e₂ : Env} {m₁ m₂ : Crypto.Baseline.Memory} {a : Args}

theorem modeTr_same {base : BitVec 64} (he₁ : entry m₁ a) (he₂ : entry m₂ a) (adm₁ : Adm e₁ m₁ a)
    (adm₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂) (same : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    modeTr base e₁.state = modeTr base e₂.state := by
  have V := vals_base he₁ he₂ adm₁ adm₂ pub same
  have rq := fun {A : BitVec 64} (h : Rd8 (readable m₁ a) A) => rdEq adm₁ adm₂ pub same h
  unfold modeTr
  rw [V.M, V.S, V.L, V.I, V.C]
  by_cases h1 : cM e₁.state = 1#64
  · rw [if_pos h1, if_pos h1]; unfold fieldsTrace; rfl
  rw [if_neg h1, if_neg h1]
  by_cases h2 : cM e₁.state = 2#64
  · rw [if_pos h2, if_pos h2]
    have hm := (var_iff he₁ adm₁).mp h2
    rw [(varTr_congr base (S0 e₁.state) (cL e₁.state) (cI e₁.state) (m0 e₁.state) (m0 e₂.state)
      (rq (rdR he₁ adm₁ 64 (by omega))) (rq (rdR he₁ adm₁ 72 (by omega)))
      (rq (rdR he₁ adm₁ 24 (by omega))) ?_).1]
    intro k hk
    obtain ⟨i0, hi0, hn, hv⟩ := var_start he₁ adm₁ hm
    rw [hn] at hk
    apply rq
    rw [hv, var_scan he₁ adm₁ hm i0 hi0 k (by omega), show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
    have hc := he₁.2.2.2.2.2.2.2.1
    obtain ⟨hf, hs⟩ := Ref.var_header he₁ hm (i0 + k) (by omega)
    exact nat8 (A := walkFrom m₁ (i0 + k) (L m₁ a).b) (c := 0) (by omega)
      fun p hp => Or.inr (Or.inr (Or.inr (hs p hp)))
  · rw [if_neg h2, if_neg h2]
    by_cases h4 : cM e₁.state = 4#64
    · rw [if_pos h4, if_pos h4]
      have pv := pos_vals he₁ adm₁ ((pos_iff he₁ adm₁).mp h4)
      rw [(posTr_congr base (S0 e₁.state) (cL e₁.state) (cC e₁.state) (cI e₁.state) (m0 e₁.state) (m0 e₂.state)
        (rq (rdR he₁ adm₁ 16 (by omega)))
        (rq fun p hp => Or.inl (pv.sEl p hp).shared) (rq fun p hp => Or.inl (pv.sFb p hp).shared)
        (rq fun p hp => Or.inl (pv.sLn p hp).shared)
        (fun j hj => rq fun p hp => Or.inl (scanSh_get m₁ a _ _ pv.sScan j hj p hp).shared)).1]
    · rw [if_neg h4, if_neg h4]
      have cv := cont_vals he₁ adm₁ (fun h => h1 ((fixed_iff he₁ adm₁).mpr h))
        (fun h => h2 ((var_iff he₁ adm₁).mpr h)) (fun h => h4 ((pos_iff he₁ adm₁).mpr h))
      rw [(contTr_congr base (S0 e₁.state) (cL e₁.state) (cC e₁.state) (cI e₁.state) (m0 e₁.state) (m0 e₂.state)
        (rq (rdR he₁ adm₁ 16 (by omega)))
        (rq fun p hp => Or.inl (cv.sE p hp)) (rq fun p hp => Or.inl (cv.sF p hp))).1]

theorem preTr_same {base : BitVec 64} (he₁ : entry m₁ a) (he₂ : entry m₂ a) (adm₁ : Adm e₁ m₁ a)
    (adm₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂) (same : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    preTr base e₁.state = preTr base e₂.state := by
  have V := vals_base he₁ he₂ adm₁ adm₂ pub same
  have mt := modeTr_same (base := base) he₁ he₂ adm₁ adm₂ pub same
  unfold preTr
  rw [mt, V.S, V.L, V.X, V.sp]

theorem memW_same (he₁ : entry m₁ a) (he₂ : entry m₂ a) (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a)
    (pub : SamePublic e₁ e₂) (same : ∀ p, readable m₁ a p → m₁ p = m₂ p) {q : BitVec 64}
    (hr : readable m₁ a q) : (memW e₁.state).read8 q = (memW e₂.state).read8 q := by
  have V := vals_base he₁ he₂ adm₁ adm₂ pub same
  have h0 := m0_same adm₁ adm₂ pub same hr
  unfold memW
  rw [V.M]
  by_cases h1 : cM e₁.state = 1#64
  · rw [if_pos h1, if_pos h1]; exact h0
  rw [if_neg h1, if_neg h1]
  by_cases h2 : cM e₁.state = 2#64
  · rw [if_pos h2, if_pos h2, V.V h2, V.L, V.I]
    exact write_congr _ _ _ _ _ (Or.inr (write_congr _ _ _ _ _ (Or.inr h0)))
  · rw [if_neg h2, if_neg h2]; exact h0

theorem memBl_same (he₁ : entry m₁ a) (he₂ : entry m₂ a) (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a)
    (hg : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = false) (pub : SamePublic e₁ e₂) (same : ∀ p, readable m₁ a p → m₁ p = m₂ p) {q : BitVec 64}
    (h : (readable m₁ a q ∧ ¬stack e₁ q) ∨ Within (S0 e₁.state + 96#64) 24 q) :
    (memBl e₁.state).read8 q = (memBl e₂.state).read8 q := by
  have V := vals_same he₁ he₂ adm₁ adm₂ hg pub same
  unfold memBl
  rw [V.S, V.P, V.B, V.F]
  rcases h with ⟨hr, _⟩ | hs
  · exact write_congr _ _ _ _ _ (Or.inr (write_congr _ _ _ _ _ (Or.inr (write_congr _ _ _ _ _
      (Or.inr (memW_same he₁ he₂ adm₁ adm₂ pub same hr))))))
  · exact slot3_congr _ _ _ _ _ _ _ hs

theorem callee_same {base : BitVec 64} {u₁ u₂ : State} (he₁ : entry m₁ a) (he₂ : entry m₂ a)
    (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (hg : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = false)
    (pub : SamePublic e₁ e₂)
    (same : ∀ p, readable m₁ a p → m₁ p = m₂ p) (at₁ : AtCall e₁ u₁) (at₂ : AtCall e₂ u₂) :
    Ssz.ARM64.ssz_value_level.trOf base (callState u₁ blOff) =
      Ssz.ARM64.ssz_value_level.trOf base (callState u₂ blOff) := by
  have V := vals_same he₁ he₂ adm₁ adm₂ hg pub same
  have ok := Ssz.ARM64.ssz_value_level.okR24 (callee_frame he₁ adm₁ hg).1 (callee_adm he₁ adm₁ hg at₁)
  have sp : ∀ {u : State}, (callState u blOff).sp = u.sp := by
    intro u; simp only [callState, setPC_sp]; rw [sp_writeReg64_gpr]
  refine trOf_eq ok ?_ ?_ ?_ ?_ ?_ ?_
  · show (callState u₁ blOff).sp = (callState u₂ blOff).sp
    rw [sp, sp, at₁.ctx.sp, at₂.ctx.sp]; exact V.S.symm
  · show (callState u₁ blOff).readReg64 _ = (callState u₂ blOff).readReg64 _
    rw [callState_reg _ _ _ (by decide), callState_reg _ _ _ (by decide), at₁.x0, at₂.x0, V.C]
  · show (callState u₁ blOff).readReg64 _ = (callState u₂ blOff).readReg64 _
    rw [callState_reg _ _ _ (by decide), callState_reg _ _ _ (by decide), at₁.x1, at₂.x1, V.A]
  · show (callState u₁ blOff).readReg64 _ = (callState u₂ blOff).readReg64 _
    rw [callState_reg _ _ _ (by decide), callState_reg _ _ _ (by decide), at₁.x2, at₂.x2]; exact congrArg (· + 96#64) V.S.symm
  · show (callState u₁ blOff).readReg64 _ = (callState u₂ blOff).readReg64 _
    rw [callState_reg _ _ _ (by decide), callState_reg _ _ _ (by decide), at₁.x3, at₂.x3, V.H]
  · intro A hA
    show (callState u₁ blOff).mem.read64 A = (callState u₂ blOff).mem.read64 A
    rw [cs_mem, cs_mem, at₁.mem, at₂.mem]
    refine (read64_congr fun i hi => ?_).symm
    exact (memBl_same he₁ he₂ adm₁ adm₂ hg pub same (p24_class he₁ adm₁ hg (hA _ (within_offset A i 8 hi (by omega))))).symm

end

theorem public_trace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁' adm₂' pub same h₁ h₂
  have adm₁ := adm_of adm₁'
  have adm₂ := adm_of adm₂'
  have same' : ∀ p, readable m₁ a p → m₁ p = m₂ p := fun p hp => same p hp (fun h => h)
  have hb : e₁.base = e₂.base := pub.1
  by_cases hg : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = true
  · have hm := childGap_mode hg
    have h4₁ : cM e₁.state = 4#64 := (pos_iff he₁ adm₁).mpr hm
    have hn₁ := (pos_vals he₁ adm₁ hm).gap.mpr hg
    have ag : Frame.AgreeOn (readable m₁ a) m₁ m₂ := fun p h => (same' p h).symm
    obtain ⟨hD, hL, hk⟩ := Frame.ChildLevelFrame.args_frame he₁ ag
    have hg₂ : childGap (D m₂ a) (L m₂ a) (idx m₂ a) = true := by
      rw [hL, hk, Frame.childGap_same hD]; exact hg
    have hm₂ := childGap_mode hg₂
    have h4₂ : cM e₂.state = 4#64 := (pos_iff he₂ adm₂).mpr hm₂
    have hn₂ := (pos_vals he₂ adm₂ hm₂).gap.mpr hg₂
    obtain ⟨g₁, w₁, -⟩ := run_gap he₁ adm₁ h4₁ hn₁
    obtain ⟨g₂, w₂, -⟩ := run_gap he₂ adm₂ h4₂ hn₂
    obtain ⟨rfl, rfl⟩ := exec_unique h₁ w₁
    obtain ⟨rfl, rfl⟩ := exec_unique h₂ w₂
    have V := vals_base he₁ he₂ adm₁ adm₂ pub same'
    have mt := modeTr_same (base := e₁.base) he₁ he₂ adm₁ adm₂ pub same'
    have ht : gapTr e₁.base e₁.state ++ leaveTrace e₁.base 940 (S0 e₁.state) 128 =
        gapTr e₂.base e₂.state ++ leaveTrace e₂.base 940 (S0 e₂.state) 128 := by
      unfold gapTr
      rw [mt, V.S, V.L, V.X, V.sp, hb]
    exact ⟨(dataBytes_congr pub false _).trans (congrArg (dataBytes e₂ false) ht),
      (dataBytes_congr pub true _).trans (congrArg (dataBytes e₂ true) ht),
      (calls_congr pub _).trans (congrArg (calls e₂) ht), congrArg List.length ht⟩
  · have hg' : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = false := by simpa using hg
    have ag : Frame.AgreeOn (readable m₁ a) m₁ m₂ := fun p h => (same' p h).symm
    obtain ⟨hD, hL, hk⟩ := Frame.ChildLevelFrame.args_frame he₁ ag
    have hg₂ : childGap (D m₂ a) (L m₂ a) (idx m₂ a) = false := by
      rw [hL, hk, Frame.childGap_same hD]; exact hg'
    obtain ⟨u₁, -, g₁, at₁, w₁, -⟩ := run_of he₁ adm₁ hg' (found_of he₁ adm₁ hg')
    obtain ⟨u₂, -, g₂, at₂, w₂, -⟩ := run_of he₂ adm₂ hg₂ (found_of he₂ adm₂ hg₂)
    obtain ⟨rfl, rfl⟩ := exec_unique h₁ w₁
    obtain ⟨rfl, rfl⟩ := exec_unique h₂ w₂
    have V := vals_same he₁ he₂ adm₁ adm₂ hg' pub same'
    have ht : trC e₁.base e₁.state u₁ = trC e₂.base e₂.state u₂ := by
      unfold trC
      rw [preTr_same (base := e₁.base) he₁ he₂ adm₁ adm₂ pub same',
        callee_same (base := e₁.base) he₁ he₂ adm₁ adm₂ hg' pub same' at₁ at₂, V.S, hb]
    exact ⟨(dataBytes_congr pub false _).trans (congrArg (dataBytes e₂ false) ht),
      (dataBytes_congr pub true _).trans (congrArg (dataBytes e₂ true) ht),
      (calls_congr pub _).trans (congrArg (calls e₂) ht), congrArg List.length ht⟩

end Ssz.ARM64.ssz_child_level
