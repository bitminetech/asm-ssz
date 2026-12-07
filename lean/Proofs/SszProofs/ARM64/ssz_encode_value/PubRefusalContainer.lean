import SszProofs.ARM64.ssz_encode_value.PubRefusalDispatch
import SszProofs.ARM64.ssz_encode_value.PubRefusalField
import SszProofs.ARM64.ssz_encode_value.PubCont3

/-! Both container passes follow the same field checks and reach the same first refusal. -/
namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue
open Ssz.Layout (TypeField)
open Ssz.Reference (fieldVariable)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody EncCall ParentCall fieldSlot)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem p2_prefixW2 (P : EntryPair e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) {v : Nat}
    (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    {u₁ u₂ : State} {evs : List Event} (I₁ : P2W e₁ m₁ a v 0 u₁ evs) (I₂ : P2W e₂ m₂ a v 0 u₂ evs)
    (initial : (vB m₂ a v 0).size = (vB m₁ a v 0).size) :
    ∀ n, n ≤ (fsl m₁ a).length → (∀ j, j < n → ∀ hj : j < (fsl m₁ a).length, FieldAccepted m₁ a v j hj) →
      ∃ u₁ u₂ evs, P2W e₁ m₁ a v n u₁ evs ∧ P2W e₂ m₂ a v n u₂ evs ∧
        (vB m₂ a v n).size = (vB m₁ a v n).size := by
  intro n
  induction n with
  | zero => intro _ _; exact ⟨u₁, u₂, evs, I₁, I₂, initial⟩
  | succ n next =>
    intro room good
    obtain ⟨t₁, t₂, tr, A₁, A₂, size⟩ := next (by omega) (fun j hj fit => good j (by omega) fit)
    have hk : n < (fsl m₁ a).length := by omega
    have fields := P.fsl_two hb
    have accepted : FieldAccepted m₁ a v n hk := good n (by omega) hk
    have accepted₂ (hk₂ : n < (fsl m₂ a).length) : FieldAccepted m₂ a v n hk₂ := by
      have field : (fsl m₂ a)[n]'hk₂ = (fsl m₁ a)[n]'hk := List.getElem_of_eq fields hk₂
      intro hv
      rw [field] at hv ⊢
      obtain ⟨fits, result⟩ := accepted hv
      have hc : ParentCall m₁ a ((fsl m₁ a)[n]'hk).node (fieldSlot v ((fsl m₁ a)[n]'hk)) (vP m₁ a v n) :=
        EncCall.fieldVar (child := cw m₁ a) (out := ByteArray.empty) hb hk hv
      rw [size, P.child_encode_eq hc]
      exact ⟨fits, result⟩
    exact p2_two_step P ihp hb A₁ A₂ size hk accepted accepted₂

theorem p2_child_refusalW2 (P : EntryPair e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) {v k : Nat}
    (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    {u₁ u₂ : State} {evs : List Event} (I₁ : P2W e₁ m₁ a v k u₁ evs) (I₂ : P2W e₂ m₂ a v k u₂ evs)
    (size : (vB m₂ a v k).size = (vB m₁ a v k).size) (hk : k < (fsl m₁ a).length)
    (hv : fieldVariable ((fsl m₁ a)[k]'hk) = true) (fits : (vB m₁ a v k).size < 2 ^ 32)
    (bad : ¬∃ bytes, Ssz.Reference.encodeValue (D m₁ a) m₁ ((fsl m₁ a)[k]'hk).node
      (fieldSlot v ((fsl m₁ a)[k]'hk)) = .ok bytes) : RefusedW2 e₁ e₂ m₁ m₂ a := by
  have hb₂ : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .fields v := by rw [P.body_eq]; exact hb
  have fields := P.fsl_two hb
  have hk₂ : k < (fsl m₂ a).length := by rw [fields]; exact hk
  have field : (fsl m₂ a)[k]'hk₂ = (fsl m₁ a)[k]'hk := List.getElem_of_eq fields hk₂
  have hv₂ : fieldVariable ((fsl m₂ a)[k]'hk₂) = true := by rw [field]; exact hv
  have hc : ParentCall m₁ a ((fsl m₁ a)[k]'hk).node (fieldSlot v ((fsl m₁ a)[k]'hk)) (vP m₁ a v k) :=
    EncCall.fieldVar (child := cw m₁ a) (out := ByteArray.empty) hb hk hv
  have bad₂ : ¬∃ bytes, Ssz.Reference.encodeValue (D m₂ a) m₂ ((fsl m₂ a)[k]'hk₂).node
      (fieldSlot v ((fsl m₂ a)[k]'hk₂)) = .ok bytes := by rw [field, P.child_encode_eq hc]; exact bad
  obtain ⟨u₁', f₁, t₁, L₁, R₁, pc₁, sp₁, ctx₁, sl₁, cu₁, w₁, en₁, ad₁, lt₁⟩ :=
    p2_child_refusalW P.he₁ P.A₁ (ihp.2 m₁ a) hb I₁ hk hv fits bad
  obtain ⟨u₂', f₂, t₂, L₂, R₂, pc₂, sp₂, ctx₂, sl₂, cu₂, w₂, en₂, ad₂, _⟩ :=
    p2_child_refusalW P.he₂ P.A₂ (ihp.2 m₂ a) hb₂ I₂ hk₂ hv₂ (by rw [size]; exact fits) bad₂
  rw [field] at R₂ sl₂ w₂ en₂ ad₂
  rw [size, P.outE] at cu₂
  have eq := callee_two P ihp ctx₁ ctx₂ sl₁ sl₂ cu₁ cu₂ hc w₁ w₂ en₁ en₂ ad₁ ad₂ lt₁
  have tg : u₂'.pc + bl672 = e₂.base + BitVec.ofNat 64 3632 := by rw [pc₂]; exact tgt_bl _ 4304 _ (by decide)
  have ne : u₂'.pc + bl672 ≠ e₂.sha := by
    rw [tg]
    exact MerkleRec.local_ne_sha (by have ts : textBytes = 10480 := rfl; omega) P.A₂.placed
  have mk : mkEvent e₂.sha (.bl bl672) u₂' = mkEvent e₂.sha (.bl bl672) u₁' :=
    MerkleRec.mkEvent_bl_congr (by rw [pc₂, pc₁, P.hb]) (by rw [sp₂, sp₁, P.hT]) ne
  rw [mk, ← eq, P.hs, P.hb, P.hT, P.oc, P.fieldAddr, P.nd] at R₂
  unfold fieldOffsetTrace at R₁ R₂
  rw [P.hb, P.hT, P.fieldAddr, P.nd] at R₂
  exact ⟨t₁, t₂, _, R₁, R₂⟩

theorem k420_refused (P : EntryPair e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a)
    (refuses : ¬Accepted m₁ a) : K420R e₁ e₂ m₁ m₂ a := by
  classical
  intro v u₁ u₂ evs h x22₁ x22₂ hb
  have fields := P.fsl_two hb
  have hb₂ : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .fields v := by rw [P.body_eq]; exact hb
  let bad (k : Nat) := ∃ hk : k < (fsl m₁ a).length, ¬FieldAccepted m₁ a v k hk
  have exists_bad : ∃ k, bad k := by
    by_contra allGood
    apply refuses
    apply accepted_fields P.he₁ hb
    intro k hk
    by_contra fail
    exact allGood ⟨k, hk, fail⟩
  let k := Nat.find exists_bad
  obtain ⟨hk, fails⟩ : bad k := Nat.find_spec exists_bad
  have earlier (j : Nat) (hj : j < k) (hJ : j < (fsl m₁ a).length) : FieldAccepted m₁ a v j hJ := by
    by_contra fail
    exact Nat.find_min exists_bad hj ⟨hJ, fail⟩
  obtain ⟨w₁, i₁⟩ := cont_head_x P.he₁ P.A₁ h.h₁ h.pc₁ x22₁ hb h.m₁
  obtain ⟨w₂, i₂⟩ := cont_head_x P.he₂ P.A₂ h.h₂ h.pc₂ x22₂ hb₂ h.m₂
  rw [P.hb, P.hT] at i₂
  obtain ⟨_, _, _, j₁, j₂, hz⟩ := p1_two_all P ihp hb i₁ i₂ (fsl m₁ a).length (Nat.le_refl _)
  have len₂ : (fsl m₂ a).length = (fsl m₁ a).length := by rw [fields]
  rw [← len₂] at j₂
  obtain ⟨_, Y₁⟩ := p1_done_x P.he₁ P.A₁ j₁
  obtain ⟨_, Y₂⟩ := p1_done_x P.he₂ P.A₂ j₂
  rw [P.hb, P.hT] at Y₂
  have initial : (vB m₂ a v 0).size = (vB m₁ a v 0).size := by rw [vB_zero, vB_zero, len₂, hz]
  obtain ⟨_, _, _, A₁, A₂, size⟩ := p2_prefixW2 P ihp hb Y₁ Y₂ initial k (by omega) earlier
  have hv : fieldVariable ((fsl m₁ a)[k]'hk) = true := by
    by_contra no
    exact fails (fun h => False.elim (no h))
  by_cases fit : (vB m₁ a v k).size < 2 ^ 32
  · exact p2_child_refusalW2 P ihp hb A₁ A₂ size hk hv fit (fun good => fails (fun _ => ⟨fit, good⟩))
  · have hk₂ : k < (fsl m₂ a).length := by rw [len₂]; exact hk
    have hv₂ : fieldVariable ((fsl m₂ a)[k]'hk₂) = true := by rw [List.getElem_of_eq fields hk₂]; exact hv
    obtain ⟨f₁, R₁⟩ := p2_offset_refusalW P.he₁ P.A₁ hb A₁ hk hv (by omega)
    obtain ⟨f₂, R₂⟩ := p2_offset_refusalW P.he₂ P.A₂ hb₂ A₂ hk₂ hv₂ (by rw [size]; omega)
    unfold fieldOffsetTrace at R₁ R₂
    rw [P.hb, P.hT, P.fieldAddr, P.nd] at R₂
    exact ⟨f₁, f₂, _, R₁, R₂⟩

end
end Ssz.ARM64.ssz_encode_value
