import SszProofs.X86_64.ssz_encode_value.VarH

/-! Label 70 and label 71 as a whole: from label 70 to label 90 with the walk's bytes. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestSlot nestStep)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
/-- The loop exit at `k = c`: offsets 784 to 794, then label 90. -/
theorem var_exit {ee c A : Nat} {u : Cpu} (L : LoopV e m a u ee c A c) :
    ∃ tr t, Piece e m a u t tr 3 ∧ Done e m a t (nestBefore m (cw m a) ee c A c .empty) := by
  have hb := L.base
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have I56 := h.local_read u.mem 56 (by decide)
  rw [L.idx] at I56
  have I40 := h.local_read u.mem 40 (by decide)
  rw [L.cnt] at I40
  have pA : PathOk e m a pV1 u := by
    simp only [pV1]
    ev_path [hb.live, L.rip, hb.rsp, SP, h.text_of hb.mem, dsp, I56, I40]
    exact ⟨h.safe_frame false 56 8 (by decide), h.safe_frame false 40 8 (by decide)⟩
  obtain ⟨trA, qA⟩ := path_piece _ u l_pV1 pA
  set ua := runPath pV1 u with hua
  have fa : ua.rip = pcAt e.link 845 ∧ Cc.ae.eval ua.flags = decide ((nv c).toNat ≤ (nv c).toNat) ∧
      ua.mem = u.mem ∧ ua.regs = u.regs.set .rax (nv c) ∧ ua.flags.df = false ∧ ua.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pV1, hua, hb.live, L.rip, hb.rsp, SP, I56, I40, ssz_get_generalized_index.ae_sub, df_sub, hb.df]
  have ne : ∀ g, g ≠ .rax → ua.regs.get g = u.regs.get g := fun g hg => by
    rw [fa.2.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have hba : Base e m a ua := ⟨fa.2.2.2.2.2, fa.2.2.2.2.1, by rw [ne _ (by decide)]; exact hb.rsp,
    by rw [ne _ (by decide)]; exact hb.rbx, by rw [ne _ (by decide)]; exact hb.r12,
    by rw [ne _ (by decide)]; exact hb.r13, by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind, by rw [fa.2.2.1]; exact hb.saved⟩
  have pj := h.jcc_base hba 845 .ae 0x60 2 l_845 943 (by decide) (by rw [ev_offset]; decide) fa.1
  rw [fa.2.1, decide_eq_true (Nat.le_refl _), if_pos rfl] at pj
  refine ⟨_, _, qA.append pj, ⟨hba.rip _, rfl, ?_⟩⟩
  show Out m a ua.mem _
  rw [fa.2.2.1]
  exact out_of_outH (outH_mono L.out (fun i hi => by unfold holesV at hi; omega))

/-- The loop from turn `k`: each turn is paid by its child's bytes and its 4 table bytes. -/
theorem var_loop (ih : IH stepB m a) {ee c A : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) :
    ∀ r k (u : Cpu), c - k = r → LoopV e m a u ee c A k →
      ∃ tr t n, Piece e m a u t tr n ∧ Done e m a t (nestBefore m (cw m a) ee c A c .empty) ∧
        n + 256 * lv m a * (nestBefore m (cw m a) ee c A k .empty).size ≤
          3 + 256 * lv m a * (nestBefore m (cw m a) ee c A c .empty).size + 1024 * lv m a * (c - k) := by
  intro r
  induction r with
  | zero =>
    intro k u hr L
    have hkc : k = c := by have := L.hk; omega
    subst hkc
    obtain ⟨tr, t, p, d⟩ := h.var_exit L
    exact ⟨tr, t, 3, p, d, by omega⟩
  | succ r ih' =>
    intro k u hr L
    have hk : k < c := by omega
    obtain ⟨tr1, t1, n1, cb, p1, L1, succ, nle⟩ := h.var_iter ih hbd hs L hk
    obtain ⟨tr2, t2, n2, p2, d2, b2⟩ := ih' (k + 1) t1 (by omega) L1
    refine ⟨_, _, _, p1.append p2, d2, ?_⟩
    rw [succ] at b2
    have L1' : 1 ≤ lv m a := h.one
    obtain ⟨L', hL'⟩ : ∃ L', lv m a = L' + 1 := ⟨lv m a - 1, by omega⟩
    rw [hL'] at b2 ⊢
    rw [hL', Nat.add_sub_cancel] at nle
    unfold SBF at nle
    have e1 : c - k = (c - (k + 1)) + 1 := by omega
    rw [e1]
    generalize (nestBefore m (cw m a) ee c A k ByteArray.empty).size = x at b2 ⊢
    generalize (nestBefore m (cw m a) ee c A c ByteArray.empty).size = y at b2 ⊢
    generalize c - (k + 1) = z at b2 ⊢
    generalize cb.size = w at b2 nle
    have q1 : 256 * (L' + 1) * (x + w) = 256 * (L' * x) + 256 * x + 256 * (L' * w) + 256 * w := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]; omega
    have q2 : 256 * (L' + 1) * x = 256 * (L' * x) + 256 * x := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    have q3 : 128 * (2 * L' * w + 1) = 256 * (L' * w) + 128 := by
      simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_one]; omega
    have q4 : 1024 * (L' + 1) * (z + 1) = 1024 * (L' + 1) * z + 1024 * L' + 1024 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul, Nat.mul_one]; omega
    rw [q1] at b2
    rw [q2, q4]
    rw [q3] at nle
    omega

theorem nest_zero_size {ee c A : Nat} : (nestBefore m (cw m a) ee c A 0 .empty).size = 4 * c := by
  simp [nestBefore, Ssz.Proofs.Reference.EncodeComposes.holeBytes_size]

/-- Label 70 to label 90: variable size elements. -/
theorem var_run (ih : IH stepB m a) {ee c A : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) {u : Cpu} (V : AtVar e m a u ee c (A % 2 ^ 64)) :
    ∃ tr t n, Piece e m a u t tr n ∧ Done e m a t (W0 m a) ∧ n ≤ 9 + 256 * lv m a * (W0 m a).size := by
  obtain ⟨tr0, u0, p0, L0⟩ := h.var_entry hbd hs V
  obtain ⟨tr1, t1, n1, p1, d1, b1⟩ := h.var_loop ih hbd hs (c - 0) 0 u0 rfl L0
  have hw := h.w0_nest hbd hs
  rw [h.nest_zero_size, Nat.sub_zero, ← hw] at b1
  rw [← hw] at d1
  refine ⟨_, _, _, p0.append p1, d1, ?_⟩
  have : 256 * lv m a * (4 * c) = 1024 * lv m a * c := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm (lv m a) 4 c] <;> omega
  omega

end Setup

end Ssz.X86_64.ssz_encode_value
