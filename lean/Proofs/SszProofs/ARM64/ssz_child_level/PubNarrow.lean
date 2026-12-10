import SszProofs.ARM64.ssz_child_level.Public
import SszProofs.ARM64.ssz_level_leaf.PubOkN
import SszProofs.ARM64.MerkleRecPub

/-!
A narrow public trace of `ssz_child_level` (`public_narrow`), for the two-run proof of
`ssz_level_leaf`: two calls from entries whose memories agree only on `RdC` (the
descriptor, the `Ctx`, the `sha` ByteList header, the zero roots, the first 80 bytes
of `level`, `index` and the slot's value) have equal event lists.

`public_trace` asks agreement on the whole readable set, whose `sha` input bytes a
calling `ssz_subtree_root` rewrites between leaves. The proof is `public_trace`'s with
each read placed in `RdC`: the node record and `Ctx` loads of the fields path
(`cont_rdC`) and the callee's loads (`okRN`, `p24_classN`).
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

/-- The bytes both calls must agree on. -/
def RdC (m : Crypto.Baseline.Memory) (a : Args) (p : Crypto.Baseline.Address) : Prop :=
  Ssz.ARM64.MerkleRec.pubShared m a.ctx a.desc p ∨ Ssz.Layout.Within a.level 80 p ∨
    Ssz.Layout.Within a.index 8 p ∨ slotSpan (D m a) m a.node a.slot p

theorem rdC_readable {m : Crypto.Baseline.Memory} {a : Args} {p : Crypto.Baseline.Address} (h : RdC m a p) :
    readable m a p := by
  rcases h with h | h | h | h
  · exact Or.inl (Ssz.ARM64.MerkleRec.pubShared_shared h)
  · exact Or.inr (Or.inl (Ssz.ARM64.MerkleRec.within80 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem descCtx_rdC {m : Crypto.Baseline.Memory} {a : Args} {p : BitVec 64} (h : DescCtx m a p) : RdC m a p :=
  h.elim (fun d => Or.inl (Or.inl d)) fun c => Or.inl (Or.inr (Or.inl c))

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem p24_classN (he : entry m a) (adm : Adm e m a) (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = false) {p : BitVec 64}
    (hp : Ssz.ARM64.ssz_value_level.PN (mcOf e.state) (bArgs m a e.state) p) :
    (RdC m a p ∧ ¬stack e p) ∨ Within (S0 e.state + 96#64) 24 p := by
  have hun : ∀ q, readable m a q → ¬walkBytes a.level q → mcOf e.state q = m q := fun q hq hw =>
    memBl_byte he adm (notStack adm (Or.inl hq)) hw
  have hsh : Frame.AgreeOn (sharedReads m a.ctx a.desc) m (mcOf e.state) := fun q hq =>
    hun q (Or.inl hq) (fun hw => shared_notWalk he hq (by
      simp only [Ssz.Contract.L0.walkBytes, Ssz.Layout.Within] at hw ⊢; omega))
  rcases hp with h | h | h
  · have hda : Frame.AgreeOn (descriptorBytes m a.desc) m (mcOf e.state) := hsh.mono fun q hq => Or.inl hq
    rcases h with h | h
    · have h0 : descriptorBytes (mcOf e.state) a.desc p := h
      rw [Frame.descriptorBytes_frame he.1.1 hda] at h0
      exact Or.inl ⟨Or.inl (Or.inl h0), notStack adm (Or.inl (Or.inl (Or.inl h0)))⟩
    · have h0 : Ssz.ARM64.MerkleRec.ctxRd a.ctx p := h
      have h64 : Ssz.Layout.Within a.ctx 64 p := by
        have := h0.1; unfold Ssz.Layout.Within at *; omega
      exact Or.inl ⟨Or.inl (Or.inr (Or.inl h0)), notStack adm (Or.inl (Or.inl (Or.inr (Or.inl h64))))⟩
  · right
    have hsf := slot_fit adm
    have hS := S0_toNat adm
    rw [← slotOf_eq adm, within_nat_iff (by omega)]
    exact h
  · -- the child's value bytes
    left
    obtain ⟨_, hcv, hcs⟩ := Ref.slot he hg
    have hda : Frame.AgreeOn (descriptorBytes m a.desc) m (mcOf e.state) := hsh.mono fun q hq => Or.inl hq
    have hS := Frame.descSame_of_agree he.1.1 hda
    have hspan : Frame.AgreeOn (slotSpan (D m a) m (Ref.cs m a).1 (Ref.cs m a).2) m (mcOf e.state) := by
      intro q hq
      have hpar := hcs q hq
      refine hun q (Or.inr (Or.inr (Or.inr hpar))) (fun hw => he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 q hpar ?_)
      simp only [Ssz.Contract.L0.walkBytes, Ssz.Layout.Within, Ssz.Layout.levelSize] at hw ⊢; omega
    have hsame := Frame.slot_frame_at he.1.1 hda hcv hspan
    have hni : Ssz.Contract.ValueLevel.nodeIndex (mcOf e.state) (bArgs m a e.state) = (Ref.cs m a).1 := by
      show (descriptorAt (mcOf e.state) a.desc).nodeIndex ((D m a).nodeAddr (Ref.cs m a).1) = _
      rw [Frame.nodeIndex_same hS]; exact MerkleLevels.nodeIndex_nodeAddr _ _
    have hsr : Ssz.Contract.ValueLevel.slotRef (mcOf e.state) (bArgs m a e.state) = (Ref.cs m a).2 :=
      slot_at he adm hg
    have e2 : Ssz.Contract.ValueLevel.D (mcOf e.state) (bArgs m a e.state) = descriptorAt (mcOf e.state) a.desc :=
      rfl
    generalize bArgs m a e.state = bb at h hni hsr e2
    generalize mcOf e.state = mc at h hni hsr e2 hsame
    rw [hni, hsr, e2, hsame.span] at h
    have h1 := h
    have hpar := hcs p h1
    exact ⟨Or.inr (Or.inr (Or.inr hpar)), notStack adm (Or.inl (Or.inr (Or.inr (Or.inr hpar))))⟩


/-- The node record and `Ctx` words the fields path loads are `RdC` bytes. -/
theorem cont_rdC (he : entry m a) (adm : Adm e m a) (hf : (L m a).mode ≠ Ssz.Layout.modeFixed)
    (hv : (L m a).mode ≠ modeVariable) (hp : (L m a).mode ≠ Ssz.Layout.modePositions) :
    (∀ p, Within (cN (m0 e.state) (cL e.state) + 16#64) 8 p → RdC m a p) ∧
      (∀ p, Within (cC e.state + 8#64) 8 p → RdC m a p) := by
  obtain ⟨n, f, hn, hLa, hlt, hfd, hcs, _⟩ := Ref.fields_facts he hf hv hp
  have hnl := MerkleReaders.node_lt hn
  have rN : cN (m0 e.state) (cL e.state) = BitVec.ofNat 64 ((D m a).nodeAddr a.node) := by
    show (m0 e.state).read64 (cL e.state + BitVec.ofNat 64 16) = _
    rw [rdL he adm 16 (by omega)]; rw [← hLa]; rfl
  have hrec := Ssz.ARM64.ssz_value_level.node_rec he.1.1 a.node hnl
  have hdf := desc_fit he
  have hcf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  refine ⟨?_, ?_⟩
  · rw [rN, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl]
    have hdf' : a.desc + (descriptorAt m a.desc).size ≤ 2 ^ 64 := hdf
    show ∀ p, Within (BitVec.ofNat 64 ((descriptorAt m a.desc).nodeAddr a.node) + BitVec.ofNat 64 16) 8 p → RdC m a p
    refine nat8 (by omega) fun p hp => Or.inl (Or.inl ?_)
    unfold Ssz.Layout.descriptorBytes Ssz.Layout.Within at *; exact ⟨by omega, by omega⟩
  · rw [cC_eq adm, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
    refine nat8 (by omega) fun p hp => Or.inl (Or.inr (Or.inl ⟨?_, ?_⟩)) <;>
      unfold Ssz.Layout.Within at * <;> omega

theorem slotAgreeN (he : entry m a) {m' : Crypto.Baseline.Memory} (ha : Frame.AgreeOn (RdC m a) m m') :
    Frame.SlotAgree m m' a.desc a.node a.slot :=
  ⟨he.1.1, he.2.1.1, ha.mono fun p hp => Or.inl (Or.inl hp), ha.mono fun p hp => Or.inr (Or.inr (Or.inr hp))⟩

theorem argsN (he : entry m a) {m' : Crypto.Baseline.Memory} (ha : Frame.AgreeOn (RdC m a) m m') :
    Frame.DescSame (D m a) (D m' a) ∧ L m' a = L m a ∧ idx m' a = idx m a := by
  have hS := (slotAgreeN he ha).same
  obtain ⟨_, _, _, hlf, _, hif, _⟩ := id he
  refine ⟨hS, Frame.levelAt_same ?_, Frame.u64At_same ?_⟩
  · exact Frame.sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl hp))
      (by have := hlf; unfold Fits Ssz.Layout.levelSize at this; omega)
  · exact Frame.sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inl hp))) hif

theorem rdRN (he : entry m a) (adm : Adm e m a) (j : Nat) (hj : j + 8 ≤ 80) :
    Rd8 (RdC m a) (cL e.state + BitVec.ofNat 64 j) := by
  have hf := lvl_fit he
  rw [cL_eq adm]
  exact nat8 (by omega) fun p hp => Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at *; omega))

end

section

variable {e₁ e₂ : Env} {m₁ m₂ : Crypto.Baseline.Memory} {a : Args}

theorem stack_iffN (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (hsp : e₁.state.sp = e₂.state.sp) (p : BitVec 64) :
    stack e₁ p ↔ stack e₂ p := by
  unfold stack; rw [adm₁.stackBytes, adm₂.stackBytes, hsp]

theorem m0_sameN (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (hsp : e₁.state.sp = e₂.state.sp)
    (same : ∀ p, RdC m₁ a p → m₁ p = m₂ p) {p : BitVec 64} (hr : RdC m₁ a p) :
    (m0 e₁.state).read8 p = (m0 e₂.state).read8 p := by
  have hs := notStack adm₁ (Or.inl (rdC_readable hr))
  rw [m0_byte adm₁ hs, m0_byte adm₂ (fun h => hs ((stack_iffN adm₁ adm₂ hsp p).mpr h)), same p hr]

theorem rdEqN (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (hsp : e₁.state.sp = e₂.state.sp)
    (same : ∀ p, RdC m₁ a p → m₁ p = m₂ p) {A : BitVec 64} (h : Rd8 (RdC m₁ a) A) :
    (m0 e₁.state).read64 A = (m0 e₂.state).read64 A :=
  (read64_congr fun i hi => (m0_sameN adm₁ adm₂ hsp same (h _ (within_offset A i 8 hi (by omega)))).symm).symm

theorem vals_baseN (he₁ : entry m₁ a) (he₂ : entry m₂ a) (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a)
    (hsp' : e₁.state.sp = e₂.state.sp) (same : ∀ p, RdC m₁ a p → m₁ p = m₂ p) : ValsBase e₁.state e₂.state := by
  have ag : Frame.AgreeOn (RdC m₁ a) m₁ m₂ := fun p h => (same p h).symm
  obtain ⟨hD, hL, hk⟩ := argsN he₁ ag
  have hA := slotAgreeN he₁ ag
  have hsp : e₂.state.sp = e₁.state.sp := hsp'.symm
  refine ⟨hsp, by rw [S0_eq, S0_eq, hsp], by rw [cC_eq adm₂, cC_eq adm₁], by rw [cL_eq adm₂, cL_eq adm₁],
    by rw [cX_eq adm₂, cX_eq adm₁], by rw [cH_eq adm₂, cH_eq adm₁], by rw [cM_eq he₂ adm₂, cM_eq he₁ adm₁, hL],
    by rw [cI_eq he₂ adm₂, cI_eq he₁ adm₁, hk], fun h2 => ?_⟩
  have hm := (var_iff he₁ adm₁).mp h2
  have hm2 : (L m₂ a).mode = modeVariable := by rw [hL]; exact hm
  rw [varV_eq he₂ adm₂ hm2, varV_eq he₁ adm₁ hm, hL, hk,
    Frame.walk_frame_level hA he₁.2.1 hm _ (Nat.le_of_lt he₁.2.2.2.2.2.2.2.1)]

theorem vals_sameN (he₁ : entry m₁ a) (he₂ : entry m₂ a) (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a)
    (hg : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = false)
    (hsp' : e₁.state.sp = e₂.state.sp) (same : ∀ p, RdC m₁ a p → m₁ p = m₂ p) : ValsSame e₁.state e₂.state := by
  have ag : Frame.AgreeOn (RdC m₁ a) m₁ m₂ := fun p h => (same p h).symm
  obtain ⟨hD, hL, hk⟩ := argsN he₁ ag
  have hA := slotAgreeN he₁ ag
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
  exact ⟨vals_baseN he₁ he₂ adm₁ adm₂ hsp' same, by rw [p2, p1, hcs], by rw [b2, b1, hcs], by rw [f2, f1, hcs],
    by rw [a2, a1, hcs, Frame.nodeAddr_same hD]⟩

theorem modeTr_sameN {base : BitVec 64} (he₁ : entry m₁ a) (he₂ : entry m₂ a) (adm₁ : Adm e₁ m₁ a)
    (adm₂ : Adm e₂ m₂ a) (hsp : e₁.state.sp = e₂.state.sp) (same : ∀ p, RdC m₁ a p → m₁ p = m₂ p) :
    modeTr base e₁.state = modeTr base e₂.state := by
  have V := vals_baseN he₁ he₂ adm₁ adm₂ hsp same
  have rq := fun {A : BitVec 64} (h : Rd8 (RdC m₁ a) A) => rdEqN adm₁ adm₂ hsp same h
  unfold modeTr
  rw [V.M, V.S, V.L, V.I, V.C]
  by_cases h1 : cM e₁.state = 1#64
  · rw [if_pos h1, if_pos h1]; unfold fieldsTrace; rfl
  rw [if_neg h1, if_neg h1]
  by_cases h2 : cM e₁.state = 2#64
  · rw [if_pos h2, if_pos h2]
    have hm := (var_iff he₁ adm₁).mp h2
    rw [(varTr_congr base (S0 e₁.state) (cL e₁.state) (cI e₁.state) (m0 e₁.state) (m0 e₂.state)
      (rq (rdRN he₁ adm₁ 64 (by omega))) (rq (rdRN he₁ adm₁ 72 (by omega)))
      (rq (rdRN he₁ adm₁ 24 (by omega))) ?_).1]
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
        (rq (rdRN he₁ adm₁ 16 (by omega)))
        (rq fun p hp => descCtx_rdC (pv.sEl p hp)) (rq fun p hp => descCtx_rdC (pv.sFb p hp))
        (rq fun p hp => descCtx_rdC (pv.sLn p hp))
        (fun j hj => rq fun p hp => descCtx_rdC (scanSh_get m₁ a _ _ pv.sScan j hj p hp))).1]
    · rw [if_neg h4, if_neg h4]
      have cv := cont_rdC he₁ adm₁ (fun h => h1 ((fixed_iff he₁ adm₁).mpr h))
        (fun h => h2 ((var_iff he₁ adm₁).mpr h)) (fun h => h4 ((pos_iff he₁ adm₁).mpr h))
      rw [(contTr_congr base (S0 e₁.state) (cL e₁.state) (cC e₁.state) (cI e₁.state) (m0 e₁.state) (m0 e₂.state)
        (rq (rdRN he₁ adm₁ 16 (by omega)))
        (rq fun p hp => cv.1 p hp) (rq fun p hp => cv.2 p hp)).1]

theorem preTr_sameN {base : BitVec 64} (he₁ : entry m₁ a) (he₂ : entry m₂ a) (adm₁ : Adm e₁ m₁ a)
    (adm₂ : Adm e₂ m₂ a) (hsp : e₁.state.sp = e₂.state.sp) (same : ∀ p, RdC m₁ a p → m₁ p = m₂ p) :
    preTr base e₁.state = preTr base e₂.state := by
  have V := vals_baseN he₁ he₂ adm₁ adm₂ hsp same
  have mt := modeTr_sameN (base := base) he₁ he₂ adm₁ adm₂ hsp same
  unfold preTr
  rw [mt, V.S, V.L, V.X, V.sp]

theorem memW_sameN (he₁ : entry m₁ a) (he₂ : entry m₂ a) (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a)
    (hsp : e₁.state.sp = e₂.state.sp) (same : ∀ p, RdC m₁ a p → m₁ p = m₂ p) {q : BitVec 64}
    (hr : RdC m₁ a q) : (memW e₁.state).read8 q = (memW e₂.state).read8 q := by
  have V := vals_baseN he₁ he₂ adm₁ adm₂ hsp same
  have h0 := m0_sameN adm₁ adm₂ hsp same hr
  unfold memW
  rw [V.M]
  by_cases h1 : cM e₁.state = 1#64
  · rw [if_pos h1, if_pos h1]; exact h0
  rw [if_neg h1, if_neg h1]
  by_cases h2 : cM e₁.state = 2#64
  · rw [if_pos h2, if_pos h2, V.V h2, V.L, V.I]
    exact write_congr _ _ _ _ _ (Or.inr (write_congr _ _ _ _ _ (Or.inr h0)))
  · rw [if_neg h2, if_neg h2]; exact h0

theorem memBl_sameN (he₁ : entry m₁ a) (he₂ : entry m₂ a) (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a)
    (hg : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = false) (hsp : e₁.state.sp = e₂.state.sp) (same : ∀ p, RdC m₁ a p → m₁ p = m₂ p) {q : BitVec 64}
    (h : (RdC m₁ a q ∧ ¬stack e₁ q) ∨ Within (S0 e₁.state + 96#64) 24 q) :
    (memBl e₁.state).read8 q = (memBl e₂.state).read8 q := by
  have V := vals_sameN he₁ he₂ adm₁ adm₂ hg hsp same
  unfold memBl
  rw [V.S, V.P, V.B, V.F]
  rcases h with ⟨hr, _⟩ | hs
  · exact write_congr _ _ _ _ _ (Or.inr (write_congr _ _ _ _ _ (Or.inr (write_congr _ _ _ _ _
      (Or.inr (memW_sameN he₁ he₂ adm₁ adm₂ hsp same hr))))))
  · exact slot3_congr _ _ _ _ _ _ _ hs

theorem callee_sameN {base : BitVec 64} {u₁ u₂ : State} (he₁ : entry m₁ a) (he₂ : entry m₂ a)
    (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (hg : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = false)
    (hsp : e₁.state.sp = e₂.state.sp)
    (same : ∀ p, RdC m₁ a p → m₁ p = m₂ p) (at₁ : AtCall e₁ u₁) (at₂ : AtCall e₂ u₂) :
    Ssz.ARM64.ssz_value_level.trOf base (callState u₁ blOff) =
      Ssz.ARM64.ssz_value_level.trOf base (callState u₂ blOff) := by
  have V := vals_sameN he₁ he₂ adm₁ adm₂ hg hsp same
  have ok := Ssz.ARM64.ssz_value_level.okRN (callee_frame he₁ adm₁ hg).1 (callee_adm he₁ adm₁ hg at₁)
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
    exact (memBl_sameN he₁ he₂ adm₁ adm₂ hg hsp same (p24_classN he₁ adm₁ hg (hA _ (within_offset A i 8 hi (by omega))))).symm

/-- Two calls whose entry memories agree on `RdC`, with the same placement and SP,
have equal event lists. -/
theorem public_narrow (he₁ : entry m₁ a) (he₂ : entry m₂ a) (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a)
    (hb : e₁.base = e₂.base) (hsp : e₁.state.sp = e₂.state.sp) (same : ∀ p, RdC m₁ a p → m₁ p = m₂ p)
    {f₁ f₂ : State} {evs₁ evs₂ : List Event}
    (w₁ : DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁) (w₂ : DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂) :
    evs₁ = evs₂ := by
  have ag : Frame.AgreeOn (RdC m₁ a) m₁ m₂ := fun p h => (same p h).symm
  obtain ⟨hD, hL, hk⟩ := argsN he₁ ag
  by_cases hg : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = true
  · have hm := childGap_mode hg
    have h4₁ : cM e₁.state = 4#64 := (pos_iff he₁ adm₁).mpr hm
    have hn₁ := (pos_vals he₁ adm₁ hm).gap.mpr hg
    have hg₂ : childGap (D m₂ a) (L m₂ a) (idx m₂ a) = true := by
      rw [hL, hk, Frame.childGap_same hD]; exact hg
    have hm₂ := childGap_mode hg₂
    have h4₂ : cM e₂.state = 4#64 := (pos_iff he₂ adm₂).mpr hm₂
    have hn₂ := (pos_vals he₂ adm₂ hm₂).gap.mpr hg₂
    obtain ⟨g₁, wk₁, -⟩ := run_gap he₁ adm₁ h4₁ hn₁
    obtain ⟨g₂, wk₂, -⟩ := run_gap he₂ adm₂ h4₂ hn₂
    obtain ⟨-, rfl⟩ := w₁.unique wk₁.1
    obtain ⟨-, rfl⟩ := w₂.unique wk₂.1
    have V := vals_baseN he₁ he₂ adm₁ adm₂ hsp same
    have mt := modeTr_sameN (base := e₁.base) he₁ he₂ adm₁ adm₂ hsp same
    unfold gapTr
    rw [mt, V.S, V.L, V.X, V.sp, hb]
  · have hg' : childGap (D m₁ a) (L m₁ a) (idx m₁ a) = false := by simpa using hg
    have hg₂ : childGap (D m₂ a) (L m₂ a) (idx m₂ a) = false := by
      rw [hL, hk, Frame.childGap_same hD]; exact hg'
    obtain ⟨u₁, -, g₁, at₁, wk₁, -⟩ := run_of he₁ adm₁ hg' (found_of he₁ adm₁ hg')
    obtain ⟨u₂, -, g₂, at₂, wk₂, -⟩ := run_of he₂ adm₂ hg₂ (found_of he₂ adm₂ hg₂)
    obtain ⟨-, rfl⟩ := w₁.unique wk₁.1
    obtain ⟨-, rfl⟩ := w₂.unique wk₂.1
    have V := vals_sameN he₁ he₂ adm₁ adm₂ hg' hsp same
    unfold trC
    rw [preTr_sameN (base := e₁.base) he₁ he₂ adm₁ adm₂ hsp same,
      callee_sameN (base := e₁.base) he₁ he₂ adm₁ adm₂ hg' hsp same at₁ at₂, V.S, hb]

end

end Ssz.ARM64.ssz_child_level
