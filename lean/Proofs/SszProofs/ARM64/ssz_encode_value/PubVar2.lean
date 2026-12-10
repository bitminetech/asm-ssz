import SszProofs.ARM64.ssz_encode_value.PubVar

/-!
Label 70 in both runs (`var_two`, the continuation `K792`): one element in both runs
(`var_two_step`: the callee's events are equal by `callee_two`; the child's encoding is
the same in both runs (`encodeValue_frame_at`), so `cursor.out` and the next offset are
too), all `c` elements (`var_two_all`), the head (792 to 804) and the exit to label 90.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsBytes HoldsU64 SlotRef slotAt descriptorAt)
open Ssz.Reference (nodeRec walkFrom)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestSlot ParentCall InSpan)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem var_two_step (P : EntryPair e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) {E c v k : Nat} {u₁ u₂ : State} {evs : List Event}
    (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems E c v)
    (hs : (nodeRec (D m₁ a) E).sszSize = 0) (hc64 : c < 2 ^ 64)
    (i₁ : VInvW e₁ m₁ a E c v k u₁ evs) (i₂ : VInvW e₂ m₂ a E c v k u₂ evs)
    (hw : walkFrom m₂ k v = walkFrom m₁ k v) (hz : (nB m₂ a E c v k).size = (nB m₁ a E c v k).size)
    (hk : k < c)
    (good₁ : ElemAccepted m₁ a E c v k) (good₂ : ElemAccepted m₂ a E c v k) :
    ∃ t₁ t₂ evs', VInvW e₁ m₁ a E c v (k + 1) t₁ evs' ∧ VInvW e₂ m₂ a E c v (k + 1) t₂ evs' ∧
      walkFrom m₂ (k + 1) v = walkFrom m₁ (k + 1) v ∧
      (nB m₂ a E c v (k + 1)).size = (nB m₁ a E c v (k + 1)).size := by
  have hE := elem_lt P.he₁ hb
  have hR : nodeRec (D m₂ a) E = nodeRec (D m₁ a) E := P.nodeRec hE
  obtain ⟨u3₁, f₁, ev₁, t₁, cb₁, j₁, pc₁, sp₁, c₁, sl₁, cu₁, hc₁, w₁, en₁, ad₁, lt₁, hcb₁, hn₁, hw₁, isp₁⟩ :=
    var_step_x P.he₁ P.A₁ (ihp.2 m₁ a) hb hs hc64 i₁ hk good₁
  obtain ⟨u3₂, f₂, ev₂, t₂, cb₂, j₂, pc₂, sp₂, c₂, sl₂, cu₂, _, w₂, en₂, ad₂, _, hcb₂, hn₂, hw₂, _⟩ :=
    var_step_x P.he₂ P.A₂ (ihp.2 m₂ a) (by rw [P.body_eq]; exact hb) (by rw [hR]; exact hs) hc64 i₂ hk good₂
  have hns : nestSlot m₂ v k = nestSlot m₁ v k := by unfold nestSlot; rw [hw]
  rw [hns] at sl₂ hcb₂
  rw [hz, P.outE] at cu₂
  have ee : ev₁ = ev₂ := callee_two P ihp c₁ c₂ sl₁ sl₂ cu₁ cu₂ hc₁ w₁ w₂ en₁ en₂ ad₁ ad₂ lt₁
  obtain ⟨hcv, hsub⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_slot P.he₁ hc₁
  have fr := Ssz.Proofs.Reference.Frame.encodeValue_frame_at (m := m₁) (m' := m₂) P.he₁.1.1
    (fun q hq => (P.ag q (Or.inl (Or.inl hq))).symm) hcv
    (fun q hq => (P.ag q (Or.inr (Or.inr (Or.inr (hsub q hq))))).symm)
  rw [fr, hcb₁] at hcb₂
  have hcb : cb₂ = cb₁ := (Except.ok.inj hcb₂).symm
  have hu : u64At m₂ (walkFrom m₁ k v) = u64At m₁ (walkFrom m₁ k v) :=
    P.u64 (x := walkFrom m₁ k v) isp₁.1 fun q hq => Or.inr (Or.inr (Or.inr (isp₁.2 q hq)))
  have tg : u3₂.pc + bl904 = e₂.base + BitVec.ofNat 64 4880 := by rw [pc₂]; exact tgt_bl _ 5784 _ (by decide)
  have ne : u3₂.pc + bl904 ≠ e₂.sha := by
    rw [tg]; exact MerkleRec.local_ne_sha (by have ts : textBytes = 11728 := rfl; omega) P.A₂.placed
  have mk : mkEvent e₂.sha (.bl bl904) u3₂ = mkEvent e₂.sha (.bl bl904) u3₁ :=
    MerkleRec.mkEvent_bl_congr (by rw [pc₂, pc₁, P.hb]) (by rw [sp₂, sp₁, P.hT]) ne
  have tr : evs ++ v808 e₂.base (T0 e₂).sp ++
      offTr e₂.base (T0 e₂).sp (Xc a) (Kc a) (Oc m₂ a) (BitVec.ofNat 64 k) (wrc m₂ a) ++
      vcallTr e₂.base (T0 e₂).sp e₂.sha (BitVec.ofNat 64 (walkFrom m₂ k v)) u3₂ ev₂ =
      evs ++ v808 e₁.base (T0 e₁).sp ++
      offTr e₁.base (T0 e₁).sp (Xc a) (Kc a) (Oc m₁ a) (BitVec.ofNat 64 k) (wrc m₁ a) ++
      vcallTr e₁.base (T0 e₁).sp e₁.sha (BitVec.ofNat 64 (walkFrom m₁ k v)) u3₁ ev₁ := by
    unfold vcallTr; rw [mk, ← ee, P.hb, P.hT, P.hs, P.oc, P.wrc, hw]
  rw [tr] at j₂
  refine ⟨t₁, t₂, _, j₁, j₂, by rw [hw₂, hw₁, hw, hu], ?_⟩
  rw [hn₁, hn₂, ByteArray.size_append, ByteArray.size_append, nP_size hk, nP_size hk, hz, hcb]

theorem var_two_all (P : Run2 e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) {E c v : Nat}
    (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems E c v)
    (hs : (nodeRec (D m₁ a) E).sszSize = 0) (hc64 : c < 2 ^ 64)
    {u₁ u₂ : State} {evs : List Event} (i₁ : VInvW e₁ m₁ a E c v 0 u₁ evs) (i₂ : VInvW e₂ m₂ a E c v 0 u₂ evs)
    (hz : (nB m₂ a E c v 0).size = (nB m₁ a E c v 0).size) :
    ∀ n, n ≤ c → ∃ t₁ t₂ evs', VInvW e₁ m₁ a E c v n t₁ evs' ∧ VInvW e₂ m₂ a E c v n t₂ evs' ∧
      walkFrom m₂ n v = walkFrom m₁ n v ∧ (nB m₂ a E c v n).size = (nB m₁ a E c v n).size
  | 0, _ => ⟨u₁, u₂, evs, i₁, i₂, rfl, hz⟩
  | n + 1, h => by
    obtain ⟨t₁, t₂, evs', j₁, j₂, hw, hz'⟩ := var_two_all P ihp hb hs hc64 i₁ i₂ hz n (by omega)
    have hb₂ : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .elems E c v := by rw [P.body_eq]; exact hb
    have hs₂ : (nodeRec (D m₂ a) E).sszSize = 0 := by rw [P.nodeRec (elem_lt P.he₁.entry hb)]; exact hs
    have good {m : Bytes} (he : EntryK m a)
        (body : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
        (hs : (nodeRec (D m a) E).sszSize = 0) (hk : n < c) : ElemAccepted m a E c v n :=
      ⟨acc_nest he body hs hk, child_accept he.entry
        (Ssz.Proofs.Reference.CallSite.EncodeChild.EncCall.elemVar (child := cw m a)
          (out := ByteArray.empty) body hs hk) (Or.inr he.ok)⟩
    exact var_two_step P.entries ihp hb hs hc64 j₁ j₂ hw hz' (by omega) (good P.he₁ hb hs (by omega))
      (good P.k₂ hb₂ hs₂ (by omega))

/-- The head of label 70 (792 to 804) in one run. -/
theorem var_head_x {e : Env} {m : Bytes} (he : entry m a) (A : Adm e m a) {E c v : Nat} {u : State}
    {evs : List Event} (h : AtW e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 5700)
    (x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E))
    (x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c) (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v)
    (hc64 : c < 2 ^ 64) (hm : u.mem = M1 e m a)
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hs : (nodeRec (D m a) E).sszSize = 0) :
    ∃ u1, VInvW e m a E c v 0 u1 (evs ++ [aev e.base 5700 (T0 e).sp false (Kc a + 0#64), pev e.base 5704 (T0 e).sp,
      aev e.base 5708 (T0 e).sp true (Kc a + 0#64), pev e.base 5712 (T0 e).sp]) ∧
      (nB m a E c v 0).size = 4 * c := by
  have ho := out_fits he
  have htab := table_le he hb hs
  have hsz0 : (nB m a E c v 0).size = 4 * c := by
    rw [nB_zero, ByteArray.size_append, Ssz.Proofs.Reference.EncodeComposes.holeBytes_size]; simp
  obtain ⟨u1, s1, c1, pc1, m1, x28, x24, r1⟩ := var_head (ret := ret e) (A := Oc m a) h.ctx pc rfl rfl rfl h.x21
    (curS he A) (by rw [hm]; exact out_M1 he A)
  have h1 := h.ext s1 c1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
  refine ⟨u1, ⟨h1, pc1, x24, by rw [r1 _ (by decide) (by decide) (by decide), x25],
    by rw [r1 _ (by decide) (by decide) (by decide), x26], by rw [r1 _ (by decide) (by decide) (by decide), x27]; rfl,
    x28, ?_, Nat.zero_le _⟩, hsz0⟩
  rw [hsz0]
  apply holdsU64_of (by omega)
  rw [m1, read64_write64_same, x26, shl2 c hc64, ofNat_add]

/-- Label 70 in both runs. -/
theorem var_two (P : Run2 e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) : K792 e₁ e₂ m₁ m₂ a := by
  intro E c v u₁ u₂ evs h x25₁ x25₂ x26₁ x26₂ x27₁ x27₂ hb hs hc64
  have hE := elem_lt P.he₁.entry hb
  have hR : nodeRec (D m₂ a) E = nodeRec (D m₁ a) E := P.nodeRec hE
  obtain ⟨w₁, i₁, z₁⟩ := var_head_x P.he₁.entry P.A₁ h.h₁ h.pc₁ x25₁ x26₁ x27₁ hc64 h.m₁ hb hs
  obtain ⟨w₂, i₂, z₂⟩ := var_head_x P.he₂ P.A₂ h.h₂ h.pc₂ (by rw [P.nodeAddr]; exact x25₂) x26₂ x27₂ hc64 h.m₂
    (by rw [P.body_eq]; exact hb) (by rw [hR]; exact hs)
  rw [P.hb, P.hT] at i₂
  obtain ⟨t₁, t₂, evs', j₁, j₂, _, _⟩ := var_two_all P ihp hb hs hc64 i₁ i₂ (by rw [z₁, z₂]) c (Nat.le_refl _)
  obtain ⟨y₁, s₁, d₁, k₁⟩ := var_test (ret := ret e₁) j₁.at_.ctx j₁.pc
  obtain ⟨y₂, s₂, d₂, k₂⟩ := var_test (ret := ret e₂) j₂.at_.ctx j₂.pc
  rw [j₁.x26, j₁.x24, if_pos (Nat.le_refl _)] at k₁
  rw [j₂.x26, j₂.x24, if_pos (Nat.le_refl _)] at k₂
  have dd : DoneW e₂ m₂ a y₂ (evs' ++ [pev e₂.base 5716 (T0 e₂).sp, pev e₂.base 5720 (T0 e₂).sp]) :=
    ⟨j₂.at_.seg.trans s₂, d₂, k₂.pc⟩
  rw [P.hb, P.hT] at dd
  exact ⟨y₁, y₂, _, ⟨j₁.at_.seg.trans s₁, d₁, k₁.pc⟩, dd⟩

end

end Ssz.ARM64.ssz_encode_value
