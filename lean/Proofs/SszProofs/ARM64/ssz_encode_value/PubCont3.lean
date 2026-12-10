import SszProofs.ARM64.ssz_encode_value.PubCont2

/-!
Label 40 in both runs (`k420_two`, the continuation `K420`): the field records are the same
(`fsl_two`), one field of pass 1 and of pass 2 in both runs (`p1_two_step`, `p2_two_step`: the
callee's events are equal by `callee_two`, the BL events by `mkEvent_bl_congr`, the child's
encoding of a variable field is the same by `encodeValue_frame_at`), all the fields
(`p1_two_all`, `p2_two_all`), and the exit to label 90.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At descriptorAt TypeField byteAt HoldsU64 HoldsBytes formPlace SlotRef slotAt)
open Ssz.Reference (nodeRec fieldRecs fieldVariable patchOffset fieldRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody varBefore varPre varStep fieldSlot EncCall ParentCall)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)
open Ssz.Proofs.Reference.Frame (fieldAt_same sameBytes_of_agree fieldAddr_same)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

/-- The bytes of field record `j` are in the descriptor. -/
theorem field_bytes {m : Bytes} {a : Args} (he : entry m a) {j : Nat} (hj : j < (D m a).fieldsCount) :
    (D m a).fieldAddr j + 32 ≤ 2 ^ 64 ∧ ∀ p, Ssz.Layout.Within ((D m a).fieldAddr j) 32 p → RdE m a p := by
  obtain ⟨_, hfit, _, _, _, _, h2, _⟩ := he.1.1
  have e2 : Ssz.Layout.fieldStride = 32 := rfl
  have hj' : j < (descriptorAt m a.desc).fieldsCount := hj
  have hb : (descriptorAt m a.desc).base = a.desc := rfl
  have hfa : (D m a).fieldAddr j + 32 ≤ a.desc + (D m a).size := by
    show (descriptorAt m a.desc).fieldAddr j + 32 ≤ _
    unfold Ssz.Layout.Descriptor.fieldAddr; rw [e2, hb]; simp only [e2] at h2
    have : 32 * j + 32 ≤ 32 * (descriptorAt m a.desc).fieldsCount := by omega
    show a.desc + _ + 32 * j + 32 ≤ a.desc + (descriptorAt m a.desc).size; omega
  have hge : a.desc ≤ (D m a).fieldAddr j := by
    show a.desc ≤ (descriptorAt m a.desc).fieldAddr j
    unfold Ssz.Layout.Descriptor.fieldAddr; rw [hb]; omega
  have hf : a.desc + (D m a).size ≤ 2 ^ 64 := hfit
  refine ⟨by omega, fun p hp => Or.inl (Or.inl ?_)⟩
  unfold Ssz.Layout.descriptorBytes Ssz.Layout.Within at *
  exact ⟨by omega, by show p.toNat < a.desc + (D m a).size; omega⟩

namespace EntryPair

variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (P : EntryPair e₁ e₂ m₁ m₂ a)
include P

theorem fieldAddr (j : Nat) : (D m₂ a).fieldAddr j = (D m₁ a).fieldAddr j := fieldAddr_same P.desc j

/-- The field records of the container are the same in both runs. -/
theorem fsl_two {v : Nat} (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v) :
    fsl m₂ a = fsl m₁ a := by
  obtain ⟨hfl, hcnt⟩ := fsl_len P.he₁ hb
  unfold fsl fieldRecs
  rw [P.nd]
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have hj : (ssz_encode_value.nd m₁ a).element + k < (D m₁ a).fieldsCount := by omega
  obtain ⟨hf, hrd⟩ := field_bytes P.he₁ hj
  unfold fieldRec
  rw [P.fieldAddr]
  exact fieldAt_same (sameBytes_of_agree (fun p hp => (P.ag p (hrd p hp)).symm) hf)

end EntryPair

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem p1_two_step (P : EntryPair e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) {v k : Nat} {u₁ u₂ : State} {evs : List Event}
    (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    (i₁ : P1W e₁ m₁ a v k u₁ evs) (i₂ : P1W e₂ m₂ a v k u₂ evs)
    (hsz : (fP m₂ a v k).size = (fP m₁ a v k).size) (hk : k < (fsl m₁ a).length) :
    ∃ t₁ t₂ evs', P1W e₁ m₁ a v (k + 1) t₁ evs' ∧ P1W e₂ m₂ a v (k + 1) t₂ evs' ∧
      (fP m₂ a v (k + 1)).size = (fP m₁ a v (k + 1)).size := by
  have hfs : fsl m₂ a = fsl m₁ a := P.fsl_two hb
  have hb₂ : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .fields v := by rw [P.body_eq]; exact hb
  have hk₂ : k < (fsl m₂ a).length := by rw [hfs]; exact hk
  obtain ⟨fk, hfk₁⟩ : ∃ fk, (fsl m₁ a)[k]'hk = fk := ⟨_, rfl⟩
  have hfk₂ : (fsl m₂ a)[k]'hk₂ = fk := by rw [← hfk₁]; exact List.getElem_of_eq hfs hk₂
  obtain ⟨h₁, H₁⟩ := p1_head_x P.he₁ P.A₁ hb i₁ hk hfk₁
  obtain ⟨h₂, H₂⟩ := p1_head_x P.he₂ P.A₂ hb₂ i₂ hk₂ hfk₂
  by_cases hv : fieldVariable fk = true
  · obtain ⟨t₁, Q₁, z₁⟩ := p1_hole_x P.he₁ P.A₁ hb i₁ hk hfk₁ H₁ hv
    obtain ⟨t₂, Q₂, z₂⟩ := p1_hole_x P.he₂ P.A₂ hb₂ i₂ hk₂ hfk₂ H₂ hv
    rw [P.hb, P.hT, P.fieldAddr, P.nd] at Q₂
    exact ⟨t₁, t₂, _, Q₁, Q₂, by rw [z₁, z₂, hsz]⟩
  · have hv' : fieldVariable fk = false := by simpa using hv
    obtain ⟨u3₁, f₁, ev₁, t₁, Q₁, pc₁, sp₁, c₁, sl₁, cu₁, hc₁, w₁, en₁, ad₁, lt₁, cn₁, hcn₁, z₁⟩ :=
      p1_fix_x P.he₁ P.A₁ (ihp.2 m₁ a) hb i₁ hk hfk₁ H₁ hv'
    obtain ⟨u3₂, f₂, ev₂, t₂, Q₂, pc₂, sp₂, c₂, sl₂, cu₂, _, w₂, en₂, ad₂, _, cn₂, hcn₂, z₂⟩ :=
      p1_fix_x P.he₂ P.A₂ (ihp.2 m₂ a) hb₂ i₂ hk₂ hfk₂ H₂ hv'
    rw [hsz, P.outE] at cu₂
    have ee : ev₁ = ev₂ := callee_two P ihp c₁ c₂ sl₁ sl₂ cu₁ cu₂ hc₁ w₁ w₂ en₁ en₂ ad₁ ad₂ lt₁
    have tg : u3₂.pc + bl544 = e₂.base + BitVec.ofNat 64 4880 := by rw [pc₂]; exact tgt_bl _ 5424 _ (by decide)
    have ne : u3₂.pc + bl544 ≠ e₂.sha := by
      rw [tg]; exact MerkleRec.local_ne_sha (by have ts : textBytes = 11728 := rfl; omega) P.A₂.placed
    have mk : mkEvent e₂.sha (.bl bl544) u3₂ = mkEvent e₂.sha (.bl bl544) u3₁ :=
      MerkleRec.mkEvent_bl_congr (by rw [pc₂, pc₁, P.hb]) (by rw [sp₂, sp₁, P.hT]) ne
    unfold fixTr at Q₂
    rw [mk, ← ee, P.hb, P.hT, P.hs, P.fieldAddr, P.nd] at Q₂
    have hcn : cn₂ = cn₁ :=
      Option.some.inj (hcn₂.symm.trans ((P.desc.node fk.node).trans hcn₁))
    exact ⟨t₁, t₂, _, Q₁, Q₂, by rw [z₁, z₂, hsz, hcn]⟩

theorem p1_two_all (P : EntryPair e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) {v : Nat}
    (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    {u₁ u₂ : State} {evs : List Event} (i₁ : P1W e₁ m₁ a v 0 u₁ evs) (i₂ : P1W e₂ m₂ a v 0 u₂ evs) :
    ∀ n, n ≤ (fsl m₁ a).length → ∃ t₁ t₂ evs', P1W e₁ m₁ a v n t₁ evs' ∧ P1W e₂ m₂ a v n t₂ evs' ∧
      (fP m₂ a v n).size = (fP m₁ a v n).size := by
  intro n
  induction n with
  | zero =>
    intro _
    have e0 : ∀ m : Bytes, fP m a v 0 = ByteArray.empty := fun m => rfl
    exact ⟨u₁, u₂, evs, i₁, i₂, by rw [e0, e0]⟩
  | succ n ih =>
    intro h
    obtain ⟨t₁, t₂, evs', j₁, j₂, hz⟩ := ih (by omega)
    exact p1_two_step P ihp hb j₁ j₂ hz (by omega)

theorem p2_two_step (P : EntryPair e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) {v k : Nat} {u₁ u₂ : State} {evs : List Event}
    (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    (i₁ : P2W e₁ m₁ a v k u₁ evs) (i₂ : P2W e₂ m₂ a v k u₂ evs)
    (hsz : (vB m₂ a v k).size = (vB m₁ a v k).size) (hk : k < (fsl m₁ a).length)
    (good₁ : FieldAccepted m₁ a v k hk)
    (good₂ : ∀ hk' : k < (fsl m₂ a).length, FieldAccepted m₂ a v k hk') :
    ∃ t₁ t₂ evs', P2W e₁ m₁ a v (k + 1) t₁ evs' ∧ P2W e₂ m₂ a v (k + 1) t₂ evs' ∧
      (vB m₂ a v (k + 1)).size = (vB m₁ a v (k + 1)).size := by
  have hfs : fsl m₂ a = fsl m₁ a := P.fsl_two hb
  have hb₂ : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .fields v := by rw [P.body_eq]; exact hb
  have hk₂ : k < (fsl m₂ a).length := by rw [hfs]; exact hk
  obtain ⟨fk, hfk₁⟩ : ∃ fk, (fsl m₁ a)[k]'hk = fk := ⟨_, rfl⟩
  have hfk₂ : (fsl m₂ a)[k]'hk₂ = fk := by rw [← hfk₁]; exact List.getElem_of_eq hfs hk₂
  obtain ⟨h₁, H₁⟩ := p2_head_x P.he₁ P.A₁ hb i₁ hk hfk₁
  obtain ⟨h₂, H₂⟩ := p2_head_x P.he₂ P.A₂ hb₂ i₂ hk₂ hfk₂
  by_cases hv : fieldVariable fk = true
  · have g₁ := good₁ (by rw [hfk₁]; exact hv)
    have g₂ := good₂ hk₂ (by rw [hfk₂]; exact hv)
    rw [hfk₁] at g₁
    rw [hfk₂] at g₂
    obtain ⟨u4₁, f₁, t₁, ev₁, cb₁, Q₁, pc₁, sp₁, c₁, sl₁, cu₁, hc₁, w₁, en₁, ad₁, lt₁, hcb₁, z₁, hp₁⟩ :=
      p2_var_x P.he₁ P.A₁ (ihp.2 m₁ a) hb i₁ hk hfk₁ H₁ hv g₁.1 g₁.2
    obtain ⟨u4₂, f₂, t₂, ev₂, cb₂, Q₂, pc₂, sp₂, c₂, sl₂, cu₂, _, w₂, en₂, ad₂, _, hcb₂, z₂, hp₂⟩ :=
      p2_var_x P.he₂ P.A₂ (ihp.2 m₂ a) hb₂ i₂ hk₂ hfk₂ H₂ hv g₂.1 g₂.2
    rw [hsz, P.outE] at cu₂
    have ee : ev₁ = ev₂ := callee_two P ihp c₁ c₂ sl₁ sl₂ cu₁ cu₂ hc₁ w₁ w₂ en₁ en₂ ad₁ ad₂ lt₁
    obtain ⟨hcv, hsub⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_slot P.he₁ hc₁
    have fr := Ssz.Proofs.Reference.Frame.encodeValue_frame_at (m := m₁) (m' := m₂) P.he₁.1.1
      (fun q hq => (P.ag q (Or.inl (Or.inl hq))).symm) hcv
      (fun q hq => (P.ag q (Or.inr (Or.inr (Or.inr (hsub q hq))))).symm)
    rw [fr, hcb₁] at hcb₂
    have hcb : cb₂ = cb₁ := (Except.ok.inj hcb₂).symm
    have tg : u4₂.pc + bl672 = e₂.base + BitVec.ofNat 64 4880 := by rw [pc₂]; exact tgt_bl _ 5552 _ (by decide)
    have ne : u4₂.pc + bl672 ≠ e₂.sha := by
      rw [tg]; exact MerkleRec.local_ne_sha (by have ts : textBytes = 11728 := rfl; omega) P.A₂.placed
    have mk : mkEvent e₂.sha (.bl bl672) u4₂ = mkEvent e₂.sha (.bl bl672) u4₁ :=
      MerkleRec.mkEvent_bl_congr (by rw [pc₂, pc₁, P.hb]) (by rw [sp₂, sp₁, P.hT]) ne
    unfold fixTr at Q₂
    rw [mk, ← ee, P.hb, P.hT, P.hs, P.fieldAddr, P.nd, P.oc, P.wrc] at Q₂
    exact ⟨t₁, t₂, _, Q₁, Q₂, by rw [z₁, z₂, hsz, hcb]⟩
  · have hv' : fieldVariable fk = false := by simpa using hv
    obtain ⟨t₁, Q₁, z₁⟩ := p2_skip_x P.he₁ P.A₁ i₁ hk hfk₁ H₁ hv'
    obtain ⟨t₂, Q₂, z₂⟩ := p2_skip_x P.he₂ P.A₂ i₂ hk₂ hfk₂ H₂ hv'
    rw [P.hb, P.hT, P.fieldAddr, P.nd] at Q₂
    exact ⟨t₁, t₂, _, Q₁, Q₂, by rw [z₁, z₂, hsz]⟩

theorem p2_two_all (P : Run2 e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) {v : Nat}
    (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    {u₁ u₂ : State} {evs : List Event} (i₁ : P2W e₁ m₁ a v 0 u₁ evs) (i₂ : P2W e₂ m₂ a v 0 u₂ evs)
    (hz : (vB m₂ a v 0).size = (vB m₁ a v 0).size) :
    ∀ n, n ≤ (fsl m₁ a).length → ∃ t₁ t₂ evs', P2W e₁ m₁ a v n t₁ evs' ∧ P2W e₂ m₂ a v n t₂ evs' ∧
      (vB m₂ a v n).size = (vB m₁ a v n).size := by
  intro n
  induction n with
  | zero => intro _; exact ⟨u₁, u₂, evs, i₁, i₂, hz⟩
  | succ n ih =>
    intro h
    obtain ⟨t₁, t₂, evs', j₁, j₂, hz'⟩ := ih (by omega)
    have hb₂ : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .fields v := by rw [P.body_eq]; exact hb
    have good {m : Bytes} (he : EntryK m a)
        (body : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
        (hk : n < (fsl m a).length) : FieldAccepted m a v n hk := by
      intro hv
      exact ⟨acc_var he body hk hv, child_accept he.entry (EncCall.fieldVar (child := cw m a)
        (out := ByteArray.empty) body hk hv) (Or.inr he.ok)⟩
    exact p2_two_step P.entries ihp hb j₁ j₂ hz' (by omega) (good P.he₁ hb _) (good P.k₂ hb₂)

/-- Label 40 in both runs. -/
theorem k420_two (P : Run2 e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) : K420 e₁ e₂ m₁ m₂ a := by
  intro v u₁ u₂ evs h x22₁ x22₂ hb
  have hfs : fsl m₂ a = fsl m₁ a := P.entries.fsl_two hb
  have hb₂ : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .fields v := by rw [P.body_eq]; exact hb
  obtain ⟨w₁, i₁⟩ := cont_head_x P.he₁.entry P.A₁ h.h₁ h.pc₁ x22₁ hb h.m₁
  obtain ⟨w₂, i₂⟩ := cont_head_x P.he₂ P.A₂ h.h₂ h.pc₂ x22₂ hb₂ h.m₂
  rw [P.hb, P.hT] at i₂
  obtain ⟨t₁, t₂, evs', j₁, j₂, hz⟩ := p1_two_all P.entries ihp hb i₁ i₂ (fsl m₁ a).length (Nat.le_refl _)
  have hl : (fsl m₂ a).length = (fsl m₁ a).length := by rw [hfs]
  rw [← hl] at j₂
  obtain ⟨y₁, Y₁⟩ := p1_done_x P.he₁.entry P.A₁ j₁
  obtain ⟨y₂, Y₂⟩ := p1_done_x P.he₂ P.A₂ j₂
  rw [P.hb, P.hT] at Y₂
  have hz0 : (vB m₂ a v 0).size = (vB m₁ a v 0).size := by rw [vB_zero, vB_zero, hl, hz]
  obtain ⟨s₁, s₂, evs'', q₁, q₂, _⟩ := p2_two_all P ihp hb Y₁ Y₂ hz0 (fsl m₁ a).length (Nat.le_refl _)
  rw [← hl] at q₂
  obtain ⟨z₁, Z₁⟩ := p2_exit_x P.he₁.entry P.A₁ hb q₁
  obtain ⟨z₂, Z₂⟩ := p2_exit_x P.he₂ P.A₂ hb₂ q₂
  rw [P.hb, P.hT] at Z₂
  exact ⟨z₁, z₂, _, Z₁, Z₂⟩

end

end Ssz.ARM64.ssz_encode_value
