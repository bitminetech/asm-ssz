import SszProofs.X86_64.ssz_encode_value.PubTwoLeaf

/-! `TwoBasic`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody)
set_option maxHeartbeats 4000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The two instructions before the copy of basic elements. -/
theorem basic_pre {ee c A : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hes : (nodeRec (D m a) ee).sszSize ≠ 0) (hk : (nodeRec (D m a) ee).kind ≤ kindBoolean) {u : Cpu}
    (B : AtBasic e m a u (nodeRec (D m a) ee).sszSize c A) :
    PathOk e m a [(687, i687), (693, i693)] u ∧
      (runPath [(687, i687), (693, i693)] u).rip = pcAt e.link 698 ∧
      Base e m a (runPath [(687, i687), (693, i693)] u) ∧
      (runPath [(687, i687), (693, i693)] u).regs.get .rsi = nv A ∧
      (runPath [(687, i687), (693, i693)] u).regs.get .rdx = nv (c * (nodeRec (D m a) ee).sszSize) ∧
      (runPath [(687, i687), (693, i693)] u).mem = u.mem := by
  have hb := B.base
  have C40 := h.local_read u.mem 40 (by decide)
  rw [B.cnt] at C40
  have C48 := h.local_read u.mem 48 (by decide)
  rw [B.ptr] at C48
  obtain ⟨fit, sp⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_basic_in h.dv h.slotValid hbd hes hk
  have fit' : A + c * (nodeRec (D m a) ee).sszSize < 2 ^ 64 := fit
  have cl : c * (nodeRec (D m a) ee).sszSize < 2 ^ 64 := by omega
  have cl' : c < 2 ^ 64 := by rw [← B.cnt]; exact u64_lt _ _
  have pA : PathOk e m a [(687, i687), (693, i693)] u := by
    ev_path [hb.live, B.rip, hb.rsp, h.text_of hb.mem, h.depth_sub 136 (by decide), SP, C40, C48, Acc.imulRM]
    have ex : extraAccesses i687 u = [⟨false, nv (R e - 136 + 40), 8⟩] := by
      simp [extraAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, hb.rsp, SP, nv_add, Size.bytes]
    rw [ex]
    exact ⟨h.safe_frame false 40 8 (by decide), h.safe_frame false 48 8 (by decide)⟩
  set ua := runPath [(687, i687), (693, i693)] u with hua
  have fa : ua.rip = pcAt e.link 698 ∧ ua.mem = u.mem ∧ ua.ms = none ∧ ua.flags.df = false ∧
      ua.regs.get .rsp = SP e ∧ ua.regs.get .rbx = nv a.ctx ∧ ua.regs.get .r12 = nv a.node ∧
      ua.regs.get .r13 = nv a.cursor ∧ ua.regs.get .rsi = nv A ∧
      ua.regs.get .rdx = nv (nodeRec (D m a) ee).sszSize * nv c := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hua, hb.live, B.rip, hb.rsp, hb.rbx, hb.r12, hb.r13, C40, C48, B.rdx, hb.df, SP, df_mul,
        Ssz.X86_64.ssz_get_generalized_index.imul_eq]
  have mul : nv (nodeRec (D m a) ee).sszSize * nv c = nv (c * (nodeRec (D m a) ee).sszSize) := by
    rw [Nat.mul_comm]; exact (BitVec.ofNat_mul _ _).symm
  rw [mul] at fa
  exact ⟨pA, fa.1, ⟨fa.2.2.1, fa.2.2.2.1, fa.2.2.2.2.1, fa.2.2.2.2.2.1, fa.2.2.2.2.2.2.1,
    fa.2.2.2.2.2.2.2.1, by rw [fa.2.1]; exact hb.mem, by rw [fa.2.1]; exact hb.kind,
      by rw [fa.2.1]; exact hb.saved⟩, fa.2.2.2.2.2.2.2.2.1, fa.2.2.2.2.2.2.2.2.2, fa.2.1⟩

end Setup

theorem two_basic : TwoBasic := by
  intro e₁ e₂ m₁ m₂ a P ee c A hbd hes hk u₁ u₂ B₁ B₂
  have hee := P.h₁.elems_lt hbd
  have hbd₂ : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .elems ee c A := by rw [P.body]; exact hbd
  have hn : nodeRec (D m₂ a) ee = nodeRec (D m₁ a) ee := P.nodeRec hee
  have hn' : nodeRec (D m₂ a) ee = nodeRec (D m₁ a) ee := hn
  have B₂' : AtBasic e₂ m₂ a u₂ (nodeRec (D m₂ a) ee).sszSize c A := by rw [hn']; exact B₂
  obtain ⟨A₁, p₁, b₁, s₁, d₁, m₁'⟩ := P.h₁.basic_pre hbd hes hk B₁
  obtain ⟨A₂, p₂, b₂, s₂, d₂, m₂'⟩ := P.h₂.basic_pre hbd₂ (by rw [hn]; exact hes) (by rw [hn]; exact hk) B₂'
  have hR : R e₂ = R e₁ := by unfold R; rw [P.E.rsp]
  have ex : ∀ (e : Env) (u : Cpu), u.regs.get .rsp = SP e →
      extraAccesses i687 u = [⟨false, nv (R e - 136 + 40), 8⟩] := by
    intro e u hr
    simp [extraAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, hr, SP, nv_add, Size.bytes]
  have pa : PathAcc [(687, i687), (693, i693)] u₁ u₂ := by
    ev_path [PathAcc, B₁.base.live, B₂.base.live, B₁.rip, B₂.rip, B₁.base.rsp, B₂.base.rsp, hR, SP, Acc.imulRM]
    rw [ex e₁ u₁ B₁.base.rsp, ex e₂ u₂ B₂.base.rsp, hR]
  have X := path_two P.E _ u₁ u₂ (by decide +kernel) A₁ A₂ pa
  have hsz : (nodeRec (D m₁ a) ee).sszSize < 2 ^ 64 := by
    show (nodeRec (D m₁ a) ee).sszSize < 2 ^ 64
    have : u64At m₁ ((D m₁ a).nodeAddr ee + 24) = (nodeRec (D m₁ a) ee).sszSize := rfl
    rw [← this]; exact u64_lt _ _
  obtain ⟨fitb, sp⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_basic_in P.h₁.dv P.h₁.slotValid hbd hes hk
  have hw : ∀ {e : Env} {m : Bytes}, Setup e m a → encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A →
      (nodeRec (D m a) ee).sszSize ≠ 0 → (nodeRec (D m a) ee).kind ≤ kindBoolean →
      W0 m a = ByteArray.empty ++ bytesAt m A (c * (nodeRec (D m a) ee).sszSize) := by
    intro e m h hbd' hes' hk'
    show encStep _ _ _ _ _ _ = _
    rw [Ssz.Proofs.Reference.CallSite.EncodeChild.step_elems hbd']
    simp only [encElems, ne_eq, hes', not_false_eq_true, if_true, hk']
  have hw₁ := hw P.h₁ hbd hes hk
  have hroom : (ByteArray.empty : ByteArray).size + c * (nodeRec (D m₁ a) ee).sszSize ≤ encodedLength m₁ a := by
    rw [P.h₁.len_eq, hw₁]; simp [Ssz.Layout.bytesAt_size]
  have fit' : A + c * (nodeRec (D m₁ a) ee).sszSize < 2 ^ 64 := fitb
  obtain ⟨t₁, t₂, C, bb₁, bb₂, pc₁, pc₂, out₁, out₂, -, -, -, -⟩ := two_copy e₁ e₂ m₁ m₂ a P 698
    (Or.inr (Or.inr (Or.inr rfl))) _ _ b₁ b₂ p₁ p₂ A (c * (nodeRec (D m₁ a) ee).sszSize) ByteArray.empty s₁
    (by rw [s₂]) d₁ (by rw [d₂, hn]) (by rw [m₁']; exact B₁.out0) (by rw [m₂']; exact B₂.out0) hroom
    (P.h₁.inspan_src sp) (fun k hk => (sp.2 _ (by
      unfold Within; rw [nv_toNat ((Nat.add_lt_add_left hk A).trans fit')]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk A⟩))) (by omega)
  have J := two_jmp P.E 722 0xd8 5 l_722 943 (by decide) (by rw [ev_offset]; decide) pc₁ pc₂ bb₁.live bb₂.live
    (P.h₁.text_of bb₁.mem) (P.h₂.text_of bb₂.mem) P.h₁.adm.valid P.h₂.adm.valid
  refine ⟨_, _, (X.append C).append J, ⟨bb₁.rip _, rfl, ?_⟩, ⟨bb₂.rip _, rfl, ?_⟩⟩
  · rw [hw₁]; exact out₁
  · rw [hw P.h₂ hbd₂ (by rw [hn]; exact hes) (by rw [hn]; exact hk), hn]; exact out₂

end Ssz.X86_64.ssz_encode_value
