import SszProofs.X86_64.ssz_encode_value.PubTwoExit

/-! `TwoVec`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody)
set_option maxHeartbeats 4000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
theorem vec_pre (hf : (sl m a).form = 0) (hs : (nd m a).sszSize ≠ 0) (hk : (nd m a).kind ≠ kindContainer)
    (hv : (nd m a).kind = kindVector) {u : Cpu} (V : AtVec e m a u (sl m a).p) :
    PathOk e m a pVec u ∧ (runPath pVec u).rip = pcAt e.link 160 ∧ Base e m a (runPath pVec u) ∧
      At60 e m a {runPath pVec u with rip := pcAt e.link 671} (nd m a).element (nd m a).length (sl m a).p ∧
      encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems (nd m a).element (nd m a).length (sl m a).p := by
  have hb := V.base
  have r := h.rR
  have hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems (nd m a).element (nd m a).length (sl m a).p := by
    have hf' : (slotRef m a).form = formPlace := hf
    unfold encBody
    rw [if_neg (by rw [hf']; decide), if_neg hs, if_neg hk, if_pos hv]
  have E16 := h.node_load hb.mem 16 (by decide)
  rw [h.element_eq] at E16
  have L8 := h.node_load hb.mem 8 (by decide)
  rw [h.length_eq] at L8
  have C0 := h.ctx_load0 hb.mem
  have pl : (sl m a).p < 2 ^ 64 := u64_lt _ _
  have ll : (nd m a).length < 2 ^ 64 := u64_lt _ _
  have pA : PathOk e m a pVec u := by
    simp only [pVec]
    ev_path [hb.live, V.rip, hb.rsp, hb.r12, hb.rbx, h.text_of hb.mem, h.depth_sub 136 (by decide), SP, E16,
      L8, C0, ex130]
    have m1 := h.memOK_store hb.mem 40 (by decide) (nv (nd m a).length)
    exact ⟨h.node_safe 16 (by decide), h.ctx_safe0, h.node_safe 8 (by decide), h.safe_frame true 40 8 (by decide),
      h.text_of m1, h.safe_frame true 48 8 (by decide)⟩
  set ua := runPath pVec u with hua
  set M := (u.mem.writeSize .q (nv (R e - 136 + 40)) (nv (nd m a).length)).writeSize .q (nv (R e - 136 + 48))
    (nv (sl m a).p) with hM
  have fa : ua.rip = pcAt e.link 160 ∧ ua.mem = M ∧ ua.ms = none ∧ ua.flags.df = false ∧
      ua.regs.get .rsp = SP e ∧ ua.regs.get .rbx = nv a.ctx ∧ ua.regs.get .r12 = nv a.node ∧
      ua.regs.get .r13 = nv a.cursor ∧ ua.regs.get .rbp = nv (nd m a).element * 0x48#64 + nv (u64At m a.ctx) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pVec, hua, hb.live, V.rip, hb.rsp, hb.r12, hb.rbx, hb.r13, SP, E16, L8, C0, hb.df, df_mul, df_add,
        V.r14]
    all_goals rfl
  rw [h.node_ptr] at fa
  have hba : Base e m a ua := ⟨fa.2.2.1, fa.2.2.2.1, fa.2.2.2.2.1, fa.2.2.2.2.2.1, fa.2.2.2.2.2.2.1,
    fa.2.2.2.2.2.2.2.1, by rw [fa.2.1]; exact h.memOK_store (h.memOK_store hb.mem 40 (by decide) _) 48 (by decide) _,
    by rw [fa.2.1, hM, h.local_other _ 48 32 (by omega) (by omega) (by omega),
      h.local_other _ 40 32 (by omega) (by omega) (by omega)]; exact hb.kind,
      by rw [fa.2.1, hM, h.local_other _ 48 72 (by omega) (by omega) (by omega),
      h.local_other _ 40 72 (by omega) (by omega) (by omega)]; exact hb.saved⟩
  refine ⟨pA, fa.1, hba, ⟨hba.rip _, rfl, fa.2.2.2.2.2.2.2.2, ?_, ?_, ?_⟩, hbd⟩
  · show u64At ua.mem.read _ = _
    rw [fa.2.1, hM, h.local_other _ 48 40 (by omega) (by omega) (by omega), h.local_same _ 40 (by omega),
      nv_toNat ll]
  · show u64At ua.mem.read _ = _
    rw [fa.2.1, hM, h.local_same _ 48 (by omega), nv_toNat pl]
  · show Out m a ua.mem _
    rw [fa.2.1, hM]
    exact h.out_frame (h.out_frame V.out0 (Nat.zero_le _) 40 (by omega) _) (Nat.zero_le _) 48 (by omega) _


end Setup

theorem two_vec : TwoVec := by
  intro e₁ e₂ m₁ m₂ a P hf hs hk hv u₁ u₂ V₁ V₂
  obtain ⟨A₁, p₁, b₁, L₁, hbd⟩ := P.h₁.vec_pre hf hs hk hv V₁
  have hf₂ : (sl m₂ a).form = 0 := by rw [P.slEq]; exact hf
  have hs₂ : (nd m₂ a).sszSize ≠ 0 := by rw [P.ndEq]; exact hs
  have hk₂ : (nd m₂ a).kind ≠ kindContainer := by rw [P.ndEq]; exact hk
  have hv₂ : (nd m₂ a).kind = kindVector := by rw [P.ndEq]; exact hv
  have V₂' : AtVec e₂ m₂ a u₂ (sl m₂ a).p := by rw [P.slEq]; exact V₂
  obtain ⟨A₂, p₂, b₂, L₂, -⟩ := P.h₂.vec_pre hf₂ hs₂ hk₂ hv₂ V₂'
  have hR : R e₂ = R e₁ := by unfold R; rw [P.E.rsp]
  have pa : PathAcc pVec u₁ u₂ := by
    have hb₁ := V₁.base
    have hb₂ := V₂.base
    have E₁ := P.h₁.node_load hb₁.mem 16 (by decide)
    have E₂ := P.h₂.node_load hb₂.mem 16 (by decide)
    have C₁ := P.h₁.ctx_load0 hb₁.mem
    have C₂ := P.h₂.ctx_load0 hb₂.mem
    have L₁ := P.h₁.node_load hb₁.mem 8 (by decide)
    have L₂ := P.h₂.node_load hb₂.mem 8 (by decide)
    ev_path [pVec, PathAcc, hb₁.live, hb₂.live, V₁.rip, V₂.rip, hb₁.rsp, hb₂.rsp,
      hb₁.r12, hb₂.r12, hb₁.rbx, hb₂.rbx, E₁, E₂, C₁, C₂, L₁, L₂, SP, hR, ex130, extraAccesses]
  have X := path_two P.E _ u₁ u₂ (by decide +kernel) A₁ A₂ pa
  have J := two_jmp P.E 160 0x1fa 5 l_160 671 (by decide) (by rw [ev_offset]; decide) p₁ p₂ b₁.live b₂.live
    (P.h₁.text_of b₁.mem) (P.h₂.text_of b₂.mem) P.h₁.adm.valid P.h₂.adm.valid
  refine ⟨_, _, X.append J, L₁, ?_, hbd⟩
  rw [P.ndEq, P.slEq] at L₂
  exact L₂

end Ssz.X86_64.ssz_encode_value
