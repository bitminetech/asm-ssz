import SszProofs.ARM64.ssz_encode_value.PubRefusalDispatch
import SszProofs.ARM64.ssz_encode_value.PubRefusalElement
import SszProofs.ARM64.ssz_encode_value.PubVar2

/-! The two variable sequences reach the same first failing offset or child. -/
namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue
open Ssz.Reference (nodeRec walkFrom)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody EncCall ParentCall nestSlot)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem var_prefixW2 (P : EntryPair e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) {E c v : Nat}
    (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems E c v)
    (hs : (nodeRec (D m₁ a) E).sszSize = 0) (hc64 : c < 2 ^ 64)
    {u₁ u₂ : State} {evs : List Event} (I₁ : VInvW e₁ m₁ a E c v 0 u₁ evs) (I₂ : VInvW e₂ m₂ a E c v 0 u₂ evs)
    (initial : (nB m₂ a E c v 0).size = (nB m₁ a E c v 0).size) :
    ∀ n, n ≤ c → (∀ j, j < n → ElemAccepted m₁ a E c v j) →
      ∃ u₁ u₂ evs, VInvW e₁ m₁ a E c v n u₁ evs ∧ VInvW e₂ m₂ a E c v n u₂ evs ∧
        walkFrom m₂ n v = walkFrom m₁ n v ∧ (nB m₂ a E c v n).size = (nB m₁ a E c v n).size := by
  intro n
  induction n with
  | zero => intro _ _; exact ⟨u₁, u₂, evs, I₁, I₂, rfl, initial⟩
  | succ n next =>
    intro room good
    obtain ⟨t₁, t₂, tr, A₁, A₂, walk, size⟩ := next (by omega) (fun j hj => good j (by omega))
    have hk : n < c := by omega
    have hc : ParentCall m₁ a E (nestSlot m₁ v n) (nP m₁ a E c v n) :=
      EncCall.elemVar (child := cw m₁ a) (out := ByteArray.empty) hb hs hk
    have slot : nestSlot m₂ v n = nestSlot m₁ v n := by unfold nestSlot; rw [walk]
    have accepted := good n (by omega)
    have accepted₂ : ElemAccepted m₂ a E c v n := by
      unfold ElemAccepted
      rw [size, slot, P.child_encode_eq hc]
      exact accepted
    exact var_two_step P ihp hb hs hc64 A₁ A₂ walk size hk accepted accepted₂

theorem var_child_refusalW2 (P : EntryPair e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) {E c v k : Nat}
    (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems E c v)
    (hs : (nodeRec (D m₁ a) E).sszSize = 0) (hc64 : c < 2 ^ 64)
    {u₁ u₂ : State} {evs : List Event} (I₁ : VInvW e₁ m₁ a E c v k u₁ evs) (I₂ : VInvW e₂ m₂ a E c v k u₂ evs)
    (walk : walkFrom m₂ k v = walkFrom m₁ k v) (size : (nB m₂ a E c v k).size = (nB m₁ a E c v k).size)
    (hk : k < c) (fits : (nB m₁ a E c v k).size < 2 ^ 32)
    (bad : ¬∃ bytes, Ssz.Reference.encodeValue (D m₁ a) m₁ E (nestSlot m₁ v k) = .ok bytes) :
    RefusedW2 e₁ e₂ m₁ m₂ a := by
  have hb₂ : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .elems E c v := by rw [P.body_eq]; exact hb
  have hs₂ : (nodeRec (D m₂ a) E).sszSize = 0 := by rw [P.nodeRec (elem_lt P.he₁ hb)]; exact hs
  have slot : nestSlot m₂ v k = nestSlot m₁ v k := by unfold nestSlot; rw [walk]
  have hc : ParentCall m₁ a E (nestSlot m₁ v k) (nP m₁ a E c v k) :=
    EncCall.elemVar (child := cw m₁ a) (out := ByteArray.empty) hb hs hk
  have bad₂ : ¬∃ bytes, Ssz.Reference.encodeValue (D m₂ a) m₂ E (nestSlot m₂ v k) = .ok bytes := by
    rw [slot, P.child_encode_eq hc]
    exact bad
  obtain ⟨u₁', f₁, t₁, L₁, R₁, pc₁, sp₁, ctx₁, sl₁, cu₁, w₁, en₁, ad₁, lt₁⟩ :=
    var_child_refusalW P.he₁ P.A₁ (ihp.2 m₁ a) hb hs hc64 I₁ hk fits bad
  obtain ⟨u₂', f₂, t₂, L₂, R₂, pc₂, sp₂, ctx₂, sl₂, cu₂, w₂, en₂, ad₂, _⟩ :=
    var_child_refusalW P.he₂ P.A₂ (ihp.2 m₂ a) hb₂ hs₂ hc64 I₂ hk (by rw [size]; exact fits) bad₂
  rw [slot] at sl₂
  rw [size, P.outE] at cu₂
  have eq := callee_two P ihp ctx₁ ctx₂ sl₁ sl₂ cu₁ cu₂ hc w₁ w₂ en₁ en₂ ad₁ ad₂ lt₁
  have tg : u₂'.pc + bl904 = e₂.base + BitVec.ofNat 64 4880 := by rw [pc₂]; exact tgt_bl _ 5784 _ (by decide)
  have ne : u₂'.pc + bl904 ≠ e₂.sha := by
    rw [tg]
    exact MerkleRec.local_ne_sha (by have ts : textBytes = 11728 := rfl; omega) P.A₂.placed
  have mk : mkEvent e₂.sha (.bl bl904) u₂' = mkEvent e₂.sha (.bl bl904) u₁' :=
    MerkleRec.mkEvent_bl_congr (by rw [pc₂, pc₁, P.hb]) (by rw [sp₂, sp₁, P.hT]) ne
  unfold elementTestTrace at R₁ R₂
  rw [mk, ← eq, P.hs, P.hb, P.hT, P.oc] at R₂
  exact ⟨t₁, t₂, _, R₁, R₂⟩

theorem k792_refused (P : EntryPair e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a)
    (refuses : ¬Accepted m₁ a) : K792R e₁ e₂ m₁ m₂ a := by
  classical
  intro E c v u₁ u₂ evs h x25₁ x25₂ x26₁ x26₂ x27₁ x27₂ hb hs hc64
  have hb₂ : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .elems E c v := by rw [P.body_eq]; exact hb
  have hs₂ : (nodeRec (D m₂ a) E).sszSize = 0 := by rw [P.nodeRec (elem_lt P.he₁ hb)]; exact hs
  let bad (k : Nat) := k < c ∧ ¬ElemAccepted m₁ a E c v k
  have exists_bad : ∃ k, bad k := by
    by_contra allGood
    apply refuses
    apply accepted_var_elems P.he₁ hb hs
    intro k hk
    by_contra fail
    exact allGood ⟨k, hk, fail⟩
  let k := Nat.find exists_bad
  obtain ⟨hk, fails⟩ : bad k := Nat.find_spec exists_bad
  have earlier (j : Nat) (hj : j < k) : ElemAccepted m₁ a E c v j := by
    by_contra fail
    exact Nat.find_min exists_bad hj ⟨by omega, fail⟩
  obtain ⟨w₁, i₁, z₁⟩ := var_head_x P.he₁ P.A₁ h.h₁ h.pc₁ x25₁ x26₁ x27₁ hc64 h.m₁ hb hs
  obtain ⟨w₂, i₂, z₂⟩ := var_head_x P.he₂ P.A₂ h.h₂ h.pc₂ (by rw [P.nodeAddr]; exact x25₂) x26₂ x27₂ hc64 h.m₂ hb₂ hs₂
  rw [P.hb, P.hT] at i₂
  obtain ⟨_, _, _, A₁, A₂, walk, size⟩ := var_prefixW2 P ihp hb hs hc64 i₁ i₂ (by rw [z₁, z₂]) k (by omega) earlier
  by_cases fit : (nB m₁ a E c v k).size < 2 ^ 32
  · exact var_child_refusalW2 P ihp hb hs hc64 A₁ A₂ walk size hk fit (fun good => fails ⟨fit, good⟩)
  · obtain ⟨f₁, R₁⟩ := var_offset_refusalW P.he₁ P.A₁ hb hs hc64 A₁ hk (by omega)
    obtain ⟨f₂, R₂⟩ := var_offset_refusalW P.he₂ P.A₂ hb₂ hs₂ hc64 A₂ hk (by rw [size]; omega)
    unfold elementTestTrace at R₁ R₂
    rw [P.hb, P.hT] at R₂
    exact ⟨f₁, f₂, _, R₁, R₂⟩

end
end Ssz.ARM64.ssz_encode_value
