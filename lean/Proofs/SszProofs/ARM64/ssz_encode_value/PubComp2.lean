import SszProofs.ARM64.ssz_encode_value.PubComp

/-!
Label 65 in both runs (`comp_two`, the continuation `K736`): one element in both runs
(`comp_two_step`: the callee's events are equal by `callee_two`, the BL events by
`mkEvent_bl_congr`), all `c` elements (`comp_two_all`), and the exit to label 90.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At bytesAt byteAt HoldsBytes HoldsU64 SlotRef slotAt descriptorAt kindBoolean formPlace)
open Ssz.Reference (nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot EncCall ParentCall)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem comp_two_step (P : Run2 e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) {E c v k : Nat} {u₁ u₂ : State} {evs : List Event}
    (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems E c v)
    (hs : (nodeRec (D m₁ a) E).sszSize ≠ 0) (hbk : ¬(nodeRec (D m₁ a) E).kind ≤ kindBoolean) (hc64 : c < 2 ^ 64)
    (i₁ : CInvW e₁ m₁ a E c v k u₁ evs) (i₂ : CInvW e₂ m₂ a E c v k u₂ evs)
    (hsz : (ePre m₂ a E v k).size = (ePre m₁ a E v k).size) (hk : k < c) :
    ∃ t₁ t₂ evs', CInvW e₁ m₁ a E c v (k + 1) t₁ evs' ∧ CInvW e₂ m₂ a E c v (k + 1) t₂ evs' ∧
      (ePre m₂ a E v (k + 1)).size = (ePre m₁ a E v (k + 1)).size := by
  have hE := elem_lt P.he₁.entry hb
  have hR : nodeRec (D m₂ a) E = nodeRec (D m₁ a) E := P.nodeRec hE
  obtain ⟨u1₁, f₁, ev₁, t₁, j₁, pc₁, sp₁, c₁, sl₁, cu₁, hc₁, w₁, en₁, ad₁, lt₁, sz₁⟩ :=
    comp_step_x P.he₁ P.A₁ (ihp.2 m₁ a) hb hs hbk hc64 i₁ hk
  obtain ⟨u1₂, f₂, ev₂, t₂, j₂, pc₂, sp₂, c₂, sl₂, cu₂, _, w₂, en₂, ad₂, _, sz₂⟩ :=
    comp_step_x P.k₂ P.A₂ (ihp.2 m₂ a) (by rw [P.body_eq]; exact hb) (by rw [hR]; exact hs) (by rw [hR]; exact hbk) hc64 i₂ hk
  have hslE : elemSlot (descriptorAt m₂ a.desc) E v k = elemSlot (descriptorAt m₁ a.desc) E v k := by
    unfold elemSlot
    rw [show nodeRec (descriptorAt m₂ a.desc) E = nodeRec (descriptorAt m₁ a.desc) E from hR]
  rw [hslE] at sl₂
  rw [hsz, P.outE] at cu₂
  have ee : ev₁ = ev₂ := callee_two P.entries ihp c₁ c₂ sl₁ sl₂ cu₁ cu₂ hc₁ w₁ w₂ en₁ en₂ ad₁ ad₂ lt₁
  have tg : u1₂.pc + bl796 = e₂.base + BitVec.ofNat 64 3632 := by rw [pc₂]; exact tgt_bl _ 4428 _ (by decide)
  have ne : u1₂.pc + bl796 ≠ e₂.sha := by
    rw [tg]; exact MerkleRec.local_ne_sha (by have ts : textBytes = 10480 := rfl; omega) P.A₂.placed
  have mk : mkEvent e₂.sha (.bl bl796) u1₂ = mkEvent e₂.sha (.bl bl796) u1₁ :=
    MerkleRec.mkEvent_bl_congr (by rw [pc₂, pc₁, P.hb]) (by rw [sp₂, sp₁, P.hT]) ne
  have tr : compTr e₂.base (T0 e₂).sp e₂.sha (BitVec.ofNat 64 ((D m₂ a).nodeAddr E)) u1₂ ev₂ =
      compTr e₁.base (T0 e₁).sp e₁.sha (BitVec.ofNat 64 ((D m₁ a).nodeAddr E)) u1₁ ev₁ := by
    unfold compTr; rw [mk, ← ee, P.hb, P.hT, P.hs, P.nodeAddr]
  rw [tr] at j₂
  exact ⟨t₁, t₂, _, j₁, j₂, by rw [sz₁, sz₂, hsz, hR]⟩

theorem comp_two_all (P : Run2 e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) {E c v : Nat}
    (hb : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems E c v)
    (hs : (nodeRec (D m₁ a) E).sszSize ≠ 0) (hbk : ¬(nodeRec (D m₁ a) E).kind ≤ kindBoolean) (hc64 : c < 2 ^ 64)
    {u₁ u₂ : State} {evs : List Event} (i₁ : CInvW e₁ m₁ a E c v 0 u₁ evs) (i₂ : CInvW e₂ m₂ a E c v 0 u₂ evs) :
    ∀ n, n ≤ c → ∃ t₁ t₂ evs', CInvW e₁ m₁ a E c v n t₁ evs' ∧ CInvW e₂ m₂ a E c v n t₂ evs' ∧
      (ePre m₂ a E v n).size = (ePre m₁ a E v n).size
  | 0, _ => ⟨u₁, u₂, evs, i₁, i₂, rfl⟩
  | n + 1, h => by
    obtain ⟨t₁, t₂, evs', j₁, j₂, hz⟩ := comp_two_all P ihp hb hs hbk hc64 i₁ i₂ n (by omega)
    exact comp_two_step P ihp hb hs hbk hc64 j₁ j₂ hz (by omega)

/-- The head of label 65 before any element, from the state at 736. -/
theorem cinv0 {e : Env} {m : Bytes} (he : EntryK m a) (A : Adm e m a) {E c v : Nat} {u : State} {evs : List Event}
    (h : AtW e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 4392)
    (x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E))
    (x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c) (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v)
    (hm : u.mem = M1 e m a) : CInvW e m a E c v 0 u evs := by
  have e0 : ePre m a E v 0 = ByteArray.empty := rfl
  have ho := out_fits he.entry
  refine ⟨h, pc, x25, by rw [Nat.sub_zero]; exact x26, by rw [Nat.zero_mul, Nat.add_zero]; exact x27, ?_,
    Nat.zero_le _⟩
  rw [e0]
  apply holdsU64_of (by simp; omega)
  rw [hm, out_M1 he.entry A]; simp

/-- Label 65 in both runs. -/
theorem comp_two (P : Run2 e₁ e₂ m₁ m₂ a) (ihp : IHP m₁ a) : K736 e₁ e₂ m₁ m₂ a := by
  intro E c v u₁ u₂ evs h x25₁ x25₂ x26₁ x26₂ x27₁ x27₂ hb hs hbk hc64
  have hE := elem_lt P.he₁.entry hb
  have hR : nodeRec (D m₂ a) E = nodeRec (D m₁ a) E := P.nodeRec hE
  have i₁ := cinv0 P.he₁ P.A₁ h.h₁ h.pc₁ x25₁ x26₁ x27₁ h.m₁
  have i₂ := cinv0 P.k₂ P.A₂ h.h₂ h.pc₂ (by rw [P.nodeAddr]; exact x25₂) x26₂ x27₂ h.m₂
  obtain ⟨t₁, t₂, evs', j₁, j₂, _⟩ := comp_two_all P ihp hb hs hbk hc64 i₁ i₂ c (Nat.le_refl _)
  obtain ⟨w₁, s₁, d₁, k₁⟩ := comp_exit (ret := ret e₁) j₁.at_.ctx j₁.pc (by rw [j₁.x26, Nat.sub_self])
  obtain ⟨w₂, s₂, d₂, k₂⟩ := comp_exit (ret := ret e₂) j₂.at_.ctx j₂.pc (by rw [j₂.x26, Nat.sub_self])
  have dd : DoneW e₂ m₂ a w₂ (evs' ++ [pev e₂.base 4392 (T0 e₂).sp]) := ⟨j₂.at_.seg.trans s₂, d₂, k₂.pc⟩
  rw [P.hb, P.hT] at dd
  exact ⟨w₁, w₂, _, ⟨j₁.at_.seg.trans s₁, d₁, k₁.pc⟩, dd⟩

end

end Ssz.ARM64.ssz_encode_value
