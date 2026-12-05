import SszProofs.X86_64.ssz_encode_value.ElemFixed2

/-! The whole loop of composite elements in place, from turn `k` to label 90. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot elemStep)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem elem_exit {ee c A : Nat} {u : Cpu} (L : LoopE e m a u ee c A c) :
    ∃ tr t, Piece e m a u t tr 2 ∧ Done e m a t (elemPre (D m a) (cw m a) ee A c .empty) := by
  have hb := L.base
  have dsp := h.depth_sub 136 (by decide)
  have pA : PathOk e m a [(727, i727)] u := by
    ev_path [hb.live, L.rip, hb.rsp, SP, h.text_of hb.mem, dsp, Ssz.X86_64.ssz_get_generalized_index.cmpMI_step]
    exact h.safe_frame false 40 8 (by decide)
  obtain ⟨trA, qA⟩ := path_piece _ u l_e727 pA
  set ua := runPath [(727, i727)] u with hua
  have cnt := h.local_read u.mem 40 (by decide)
  rw [L.cnt, Nat.sub_self] at cnt
  have fa : ua.rip = pcAt e.link 733 ∧ Cc.e.eval ua.flags = true ∧ ua.mem = u.mem ∧
      ua.regs = u.regs ∧ ua.flags.df = false ∧ ua.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hua, hb.live, L.rip, hb.rsp, SP, cnt, Ssz.X86_64.ssz_get_generalized_index.cmpMI_step,
        ssz_get_generalized_index.e_sub, df_sub, hb.df]
  have hba : Base e m a ua := ⟨fa.2.2.2.2.2, fa.2.2.2.2.1, by rw [fa.2.2.2.1]; exact hb.rsp,
    by rw [fa.2.2.2.1]; exact hb.rbx, by rw [fa.2.2.2.1]; exact hb.r12, by rw [fa.2.2.2.1]; exact hb.r13,
    by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
  have pj := h.jcc_base hba 733 .e 0xcc 6 l_e733 943 (by decide) (by rw [ev_offset]; decide) fa.1
  rw [fa.2.1, if_pos rfl] at pj
  exact ⟨_, _, qA.append pj, ⟨hba.rip _, rfl, by show Out m a ua.mem _; rw [fa.2.2.1]; exact L.out⟩⟩

/-- The loop from turn `k`: its steps are paid by the bytes it appends. -/
theorem elem_loop (ih : IH stepB m a) {ee c A : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hes : (nodeRec (D m a) ee).sszSize ≠ 0) (hbk : ¬(nodeRec (D m a) ee).kind ≤ kindBoolean)
    (hee : ee < (D m a).nodesCount) (hfit : ∀ k ≤ c, A + k * (nodeRec (D m a) ee).memSize < 2 ^ 64) :
    ∀ r k (u : Cpu), c - k = r → LoopE e m a u ee c A k →
      ∃ tr t n, Piece e m a u t tr n ∧ Done e m a t (elemPre (D m a) (cw m a) ee A c .empty) ∧
        n + 256 * lv m a * (elemPre (D m a) (cw m a) ee A k .empty).size ≤
          2 + 256 * lv m a * (elemPre (D m a) (cw m a) ee A c .empty).size := by
  intro r
  induction r with
  | zero =>
    intro k u hr L
    have hkc : k = c := by have := L.hk; omega
    subst hkc
    obtain ⟨tr, t, p, d⟩ := h.elem_exit L
    exact ⟨tr, t, 2, p, d, by omega⟩
  | succ r ih' =>
    intro k u hr L
    have hk : k < c := by omega
    obtain ⟨tr1, t1, n1, cb, p1, L1, succ, cb1, nle⟩ := h.elem_iter ih hbd hes hbk hee hfit L hk
    obtain ⟨tr2, t2, n2, p2, d2, b2⟩ := ih' (k + 1) t1 (by omega) L1
    refine ⟨_, _, _, p1.append p2, d2, ?_⟩
    rw [succ, ByteArray.size_append] at b2
    have L1' : 1 ≤ lv m a := h.one
    have : n1 ≤ 256 * lv m a * cb.size := by
      refine Nat.le_trans nle ?_
      unfold SBF
      obtain ⟨L', hL'⟩ : ∃ L', lv m a = L' + 1 := ⟨lv m a - 1, by omega⟩
      rw [hL', Nat.add_sub_cancel]
      have e1 : 256 * (L' + 1) * cb.size = 256 * (L' * cb.size) + 256 * cb.size := by
        rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add]
      have e2 : 128 * (2 * L' * cb.size + 1) = 256 * (L' * cb.size) + 128 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2, ← Nat.mul_assoc 128 2]
      rw [e1, e2]
      omega
    rw [Nat.mul_add] at b2
    omega

end Setup

end Ssz.X86_64.ssz_encode_value
