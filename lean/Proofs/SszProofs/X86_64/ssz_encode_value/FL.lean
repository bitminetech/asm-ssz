import SszProofs.X86_64.ssz_encode_value.FK

/-! Label 40 as a whole: the two passes as loops, from label 40 to label 90. Pass 1 keeps a
reserve per field that pays for that field's turn in pass 2. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)

/-- The steps pass 2 may still use for the fields from `k` on. -/
def resF (L : Nat) (fs : List TypeField) (k : Nat) : Nat :=
  ((fs.drop k).map (fun f => if fieldVariable f then 768 * L else 16)).sum

theorem res_succ (L : Nat) (fs : List TypeField) (k : Nat) (hk : k < fs.length) :
    resF L fs k = (if fieldVariable fs[k] then 768 * L else 16) + resF L fs (k + 1) := by
  unfold resF
  rw [List.drop_eq_getElem_cons hk, List.map_cons, List.sum_cons]

theorem res_end (L : Nat) (fs : List TypeField) : resF L fs fs.length = 0 := by
  unfold resF; rw [List.drop_length]; rfl

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
/-- The end of pass 2: offsets 509 to 519 jump to label 90. -/
theorem f2_exit {v : Nat} {u : Cpu} (L : LoopF2 e m a u v (FS m a).length) :
    ∃ tr t, Piece e m a u t tr 3 ∧ Done e m a t (varBefore (cw m a) v (FS m a) (FS m a).length .empty) := by
  have hb := L.base
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have I56 := h.local_read u.mem 56 (by decide)
  rw [L.idx] at I56
  have I40 := h.local_read u.mem 40 (by decide)
  rw [L.cnt] at I40
  have pA : PathOk e m a pG1 u := by
    simp only [pG1]
    ev_path [hb.live, L.rip, hb.rsp, SP, h.text_of hb.mem, dsp, I56, I40]
    exact ⟨h.safe_frame false 56 8 (by decide), h.safe_frame false 40 8 (by decide)⟩
  obtain ⟨trA, qA⟩ := path_piece _ u l_pG1 pA
  set ua := runPath pG1 u with hua
  have fa : ua.rip = pcAt e.link 536 ∧ Cc.ae.eval ua.flags = decide ((nv (FS m a).length).toNat ≤ (nv (FS m a).length).toNat) ∧
      ua.mem = u.mem ∧ ua.regs = u.regs.set .rax (nv (FS m a).length) ∧ ua.flags.df = false ∧ ua.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pG1, hua, hb.live, L.rip, hb.rsp, SP, I56, I40, ssz_get_generalized_index.ae_sub, df_sub, hb.df]
  have ne : ∀ g, g ≠ .rax → ua.regs.get g = u.regs.get g := fun g hg => by
    rw [fa.2.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have hba : Base e m a ua := ⟨fa.2.2.2.2.2, fa.2.2.2.2.1, by rw [ne _ (by decide)]; exact hb.rsp,
    by rw [ne _ (by decide)]; exact hb.rbx, by rw [ne _ (by decide)]; exact hb.r12,
    by rw [ne _ (by decide)]; exact hb.r13, by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind, by rw [fa.2.2.1]; exact hb.saved⟩
  have pj := h.jcc_base hba 536 .ae 0x191 6 l_536 943 (by decide) (by rw [ev_offset]; decide) fa.1
  rw [fa.2.1, decide_eq_true (Nat.le_refl _), if_pos rfl] at pj
  refine ⟨_, _, qA.append pj, ⟨hba.rip _, rfl, ?_⟩⟩
  show Out m a ua.mem _
  rw [fa.2.2.1]
  exact out_of_outH (outH_mono L.out (fun i hi => holes2_end _ i hi))

/-- Pass 2 from field `k`. -/
theorem pass2_loop (ih : IH stepB m a) {v : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) :
    ∀ r k (u : Cpu), (FS m a).length - k = r → LoopF2 e m a u v k →
      ∃ tr t n, Piece e m a u t tr n ∧ Done e m a t (varBefore (cw m a) v (FS m a) (FS m a).length .empty) ∧
        n + 256 * lv m a * (varBefore (cw m a) v (FS m a) k .empty).size ≤
          3 + 256 * lv m a * (varBefore (cw m a) v (FS m a) (FS m a).length .empty).size + resF (lv m a) (FS m a) k := by
  intro r
  induction r with
  | zero =>
    intro k u hr L
    have hkc : k = (FS m a).length := by have := L.hk; omega
    rw [hkc] at L ⊢
    obtain ⟨tr, t, p, d⟩ := h.f2_exit L
    exact ⟨tr, t, 3, p, d, by omega⟩
  | succ r ih' =>
    intro k u hr L
    have hk : k < (FS m a).length := by omega
    have L1' : 1 ≤ lv m a := h.one
    rw [res_succ _ _ _ hk]
    cases hv : fieldVariable (FS m a)[k]
    · obtain ⟨tr1, t1, p1, L1⟩ := h.f2_fixed hbd L hk hv
      obtain ⟨tr2, t2, n2, p2, d2, b2⟩ := ih' (k + 1) t1 (by omega) L1
      have succ : varBefore (cw m a) v (FS m a) (k + 1) .empty = varBefore (cw m a) v (FS m a) k .empty := by
        rw [var_succ _ _ _ _ hk]; unfold varStep; rw [if_neg (by rw [hv]; decide)]
      rw [succ] at b2
      exact ⟨_, _, _, p1.append p2, d2, by simp only [Bool.false_eq_true, if_false]; omega⟩
    · obtain ⟨tr1, t1, n1, p1, V, n1le⟩ := h.f2_patch hbd L hk hv
      obtain ⟨tr2, t2, n2, cb, p2, L2, sz, n2le⟩ := h.f2_call ih hbd hk V hv
      obtain ⟨tr3, t3, n3, p3, d3, b3⟩ := ih' (k + 1) t2 (by omega) L2
      refine ⟨_, _, _, (p1.append p2).append p3, d3, ?_⟩
      simp only [if_true]
      rw [sz] at b3
      obtain ⟨L', hL'⟩ : ∃ L', lv m a = L' + 1 := ⟨lv m a - 1, by omega⟩
      rw [hL'] at b3 ⊢
      rw [hL', Nat.add_sub_cancel] at n2le
      unfold SBF at n2le
      generalize (varBefore (cw m a) v (FS m a) k ByteArray.empty).size = x at b3 ⊢
      generalize (varBefore (cw m a) v (FS m a) (FS m a).length ByteArray.empty).size = y at b3 ⊢
      generalize resF (L' + 1) (FS m a) (k + 1) = z at b3 ⊢
      generalize cb.size = w at b3 n2le
      have q1 : 256 * (L' + 1) * (x + w) = 256 * (L' * x) + 256 * x + 256 * (L' * w) + 256 * w := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]; omega
      have q2 : 256 * (L' + 1) * x = 256 * (L' * x) + 256 * x := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      have q3 : 128 * (2 * L' * w + 1) = 256 * (L' * w) + 128 := by
        simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_one]; omega
      have q4 : 768 * (L' + 1) = 768 * L' + 768 := by rw [Nat.mul_add, Nat.mul_one]
      rw [q1] at b3
      rw [q2, q4]
      rw [q3] at n2le
      omega

/-- Pass 1 from field `k`, then the start of pass 2. -/
theorem pass1_loop (ih : IH stepB m a) {v : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) :
    ∀ r k (u : Cpu), (FS m a).length - k = r → LoopF1 e m a u v k →
      ∃ tr t n, Piece e m a u t tr n ∧ LoopF2 e m a t v 0 ∧
        n + 256 * lv m a * (fixedPre (cw m a) v (FS m a) k .empty).size + resF (lv m a) (FS m a) k ≤
          4 + 256 * lv m a * (fixedPre (cw m a) v (FS m a) (FS m a).length .empty).size := by
  intro r
  induction r with
  | zero =>
    intro k u hr L
    have hkc : k = (FS m a).length := by have := L.hk; omega
    rw [hkc] at L ⊢
    obtain ⟨tr, t, p, d⟩ := h.f1_exit hbd L
    exact ⟨tr, t, 4, p, d, by rw [res_end]; omega⟩
  | succ r ih' =>
    intro k u hr L
    have hk : k < (FS m a).length := by omega
    have L1' : 1 ≤ lv m a := h.one
    rw [res_succ _ _ _ hk]
    cases hv : fieldVariable (FS m a)[k]
    · obtain ⟨tr1, t1, n1, cb, p1, L1, sz, cb1, n1le⟩ := h.f1_fixed ih hbd L hk hv
      obtain ⟨tr2, t2, n2, p2, d2, b2⟩ := ih' (k + 1) t1 (by omega) L1
      refine ⟨_, _, _, p1.append p2, d2, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      rw [sz] at b2
      obtain ⟨L', hL'⟩ : ∃ L', lv m a = L' + 1 := ⟨lv m a - 1, by omega⟩
      rw [hL'] at b2 ⊢
      rw [hL', Nat.add_sub_cancel] at n1le
      unfold SBF at n1le
      generalize (fixedPre (cw m a) v (FS m a) k ByteArray.empty).size = x at b2 ⊢
      generalize (fixedPre (cw m a) v (FS m a) (FS m a).length ByteArray.empty).size = y at b2 ⊢
      generalize resF (L' + 1) (FS m a) (k + 1) = z at b2 ⊢
      generalize cb.size = w at b2 n1le cb1
      have q1 : 256 * (L' + 1) * (x + w) = 256 * (L' * x) + 256 * x + 256 * (L' * w) + 256 * w := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]; omega
      have q2 : 256 * (L' + 1) * x = 256 * (L' * x) + 256 * x := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      have q3 : 128 * (2 * L' * w + 1) = 256 * (L' * w) + 128 := by
        simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_one]; omega
      rw [q1] at b2
      rw [q2]
      rw [q3] at n1le
      omega
    · obtain ⟨tr1, t1, p1, L1⟩ := h.f1_var hbd L hk hv
      obtain ⟨tr2, t2, n2, p2, d2, b2⟩ := ih' (k + 1) t1 (by omega) L1
      refine ⟨_, _, _, p1.append p2, d2, ?_⟩
      simp only [if_true]
      have succ : (fixedPre (cw m a) v (FS m a) (k + 1) .empty).size =
          (fixedPre (cw m a) v (FS m a) k .empty).size + 4 := by
        rw [fixed_succ _ _ _ _ hk]; unfold fixedStep; rw [if_pos hv, ByteArray.size_append,
          Ssz.Proofs.Reference.EncodeComposes.holeBytes_size]
      rw [succ] at b2
      obtain ⟨L', hL'⟩ : ∃ L', lv m a = L' + 1 := ⟨lv m a - 1, by omega⟩
      rw [hL'] at b2 ⊢
      generalize (fixedPre (cw m a) v (FS m a) k ByteArray.empty).size = x at b2 ⊢
      generalize (fixedPre (cw m a) v (FS m a) (FS m a).length ByteArray.empty).size = y at b2 ⊢
      generalize resF (L' + 1) (FS m a) (k + 1) = z at b2 ⊢
      have q1 : 256 * (L' + 1) * (x + 4) = 256 * (L' * x) + 256 * x + 1024 * L' + 1024 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]; omega
      have q2 : 256 * (L' + 1) * x = 256 * (L' * x) + 256 * x := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      have q4 : 768 * (L' + 1) = 768 * L' + 768 := by rw [Nat.mul_add, Nat.mul_one]
      rw [q1] at b2
      rw [q2, q4]
      omega

/-- Label 40 to label 90: a container. -/
theorem fields_run (ih : IH stepB m a) {v : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    {u : Cpu} (F : AtFields e m a u v) :
    ∃ tr t n, Piece e m a u t tr n ∧ Done e m a t (W0 m a) ∧ n ≤ 16 + 256 * lv m a * (W0 m a).size := by
  obtain ⟨tr0, u0, p0, L0⟩ := h.fields_head F
  obtain ⟨tr1, u1, n1, p1, L1, b1⟩ := h.pass1_loop ih hbd _ 0 u0 rfl L0
  obtain ⟨tr2, t2, n2, p2, d2, b2⟩ := h.pass2_loop ih hbd _ 0 u1 rfl L1
  have hw := h.w0_fields hbd
  rw [← hw] at d2 b2
  rw [var_zero, ← fixed_all] at b2
  have e0 : (fixedPre (cw m a) v (FS m a) 0 ByteArray.empty).size = 0 := rfl
  rw [e0, Nat.mul_zero] at b1
  exact ⟨_, _, _, (p0.append p1).append p2, d2, by omega⟩

end Setup

end Ssz.X86_64.ssz_encode_value
