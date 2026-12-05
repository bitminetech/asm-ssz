import SszProofs.X86_64.ssz_encode_value.VarH

/-! Label 70 and label 71 as a whole: from label 70 to label 90 with the walk's bytes. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestSlot nestStep)
open Crypto.ARM64.Imported (DataAccess)

/-- One turn of the reference loop of label 71 (`encElemsC`, variable size elements). -/
def stepV (m : Bytes) (a : Args) (ee A : Nat) (o : ByteArray) (k : Nat) : Except Nat ByteArray :=
  if o.size - ByteArray.empty.size < 2 ^ 32 then
    cwC m a ee (nestSlot m A k) (patchOffset o (ByteArray.empty.size + 4 * k) (o.size - ByteArray.empty.size))
  else .error Status.RANGE

/-- The reference loop from element `k`, the walk state being the total walk's. -/
def loopR (m : Bytes) (a : Args) (ee c A k : Nat) : Except Nat ByteArray :=
  ((List.range c).drop k).foldlM (stepV m a ee A) (nestBefore m (cw m a) ee c A k .empty)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem loopR_step {ee c A k : Nat} (hk : k < c) :
    loopR m a ee c A k = (stepV m a ee A (nestBefore m (cw m a) ee c A k .empty) k).bind
      (fun o => ((List.range c).drop (k + 1)).foldlM (stepV m a ee A) o) := by
  unfold loopR
  rw [List.drop_eq_getElem_cons (by simpa using hk), List.foldlM_cons, List.getElem_range]
  rfl

theorem loopR_ok {ee c A k : Nat} (hk : k < c) {o : ByteArray}
    (hs : stepV m a ee A (nestBefore m (cw m a) ee c A k .empty) k = .ok o)
    (ho : o = nestBefore m (cw m a) ee c A (k + 1) .empty) :
    loopR m a ee c A k = loopR m a ee c A (k + 1) := by
  rw [h.loopR_step hk, hs]
  subst ho
  rfl

theorem loopR_err {ee c A k : Nat} (hk : k < c) {x : Nat}
    (hs : stepV m a ee A (nestBefore m (cw m a) ee c A k .empty) k = .error x) :
    loopR m a ee c A k = .error x := by
  rw [h.loopR_step hk, hs]; rfl

theorem loopR_end {ee c A : Nat} : loopR m a ee c A c = .ok (nestBefore m (cw m a) ee c A c .empty) := by
  unfold loopR
  rw [List.drop_eq_nil_of_le (by simp)]
  rfl

theorem stepV_ok {ee c A k : Nat} {cb : ByteArray} (hlt : (nestBefore m (cw m a) ee c A k .empty).size < 2 ^ 32)
    (hc : Ssz.Proofs.Reference.CallSite.EncodeChild.ChildOk (D m a) m ee (nestSlot m A k) cb true) :
    stepV m a ee A (nestBefore m (cw m a) ee c A k .empty) k = .ok (nestPre m (cw m a) ee c A k .empty ++ cb) := by
  unfold stepV
  rw [if_pos (by simpa using hlt)]
  have := hc.2.2.1 (patchOffset (nestBefore m (cw m a) ee c A k .empty) (ByteArray.empty.size + 4 * k)
    ((nestBefore m (cw m a) ee c A k .empty).size - ByteArray.empty.size))
  unfold cwC
  rw [this, h.nest_pre_eq]
  simp [Ssz.Proofs.Reference.EncodeComposes.verdict]

theorem stepV_false {ee c A k : Nat} {cb : ByteArray} (hlt : (nestBefore m (cw m a) ee c A k .empty).size < 2 ^ 32)
    (hc : Ssz.Proofs.Reference.CallSite.EncodeChild.ChildOk (D m a) m ee (nestSlot m A k) cb false) :
    stepV m a ee A (nestBefore m (cw m a) ee c A k .empty) k = .error Status.RANGE := by
  unfold stepV
  rw [if_pos (by simpa using hlt)]
  have := hc.2.2.1 (patchOffset (nestBefore m (cw m a) ee c A k .empty) (ByteArray.empty.size + 4 * k)
    ((nestBefore m (cw m a) ee c A k .empty).size - ByteArray.empty.size))
  unfold cwC
  rw [this]
  simp [Ssz.Proofs.Reference.EncodeComposes.verdict]

theorem stepV_range {ee c A k : Nat} (hge : 2 ^ 32 ≤ (nestBefore m (cw m a) ee c A k .empty).size) :
    stepV m a ee A (nestBefore m (cw m a) ee c A k .empty) k = .error Status.RANGE := by
  unfold stepV
  rw [if_neg (by simpa using hge)]

theorem nest_mono_succ {ee c A : Nat} (k : Nat) :
    (nestBefore m (cw m a) ee c A k .empty).size ≤ (nestBefore m (cw m a) ee c A (k + 1) .empty).size := by
  rw [nest_succ]
  have := Ssz.Proofs.Reference.CallSite.EncodeChild.walk_size (D m a) m (fuelW m a) ee (nestSlot m A k)
    (nestPre m (cw m a) ee c A k .empty)
  refine Nat.le_trans ?_ this
  unfold nestPre
  exact Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size _ _ _

theorem nest_mono {ee c A : Nat} {k j : Nat} (hkj : k ≤ j) :
    (nestBefore m (cw m a) ee c A k .empty).size ≤ (nestBefore m (cw m a) ee c A j .empty).size := by
  induction j, hkj using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih => exact Nat.le_trans ih (h.nest_mono_succ j)

theorem walkC_var {ee c A : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) :
    encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a) = loopR m a ee c A 0 := by
  unfold encodeWalkC
  rw [show valueFuel (D m a) = fuelW m a + 1 from Ssz.Proofs.Reference.CallSite.EncodeChild.valueFuel_eq _]
  show encStepC (D m a) m (encWalkC (D m a) m (fuelW m a)) _ _ .empty = _
  rw [Ssz.Proofs.Reference.CallSite.EncodeChild.stepC_elems hbd]
  unfold encElemsC
  simp only [hs, ne_eq, not_true_eq_false, if_false]
  unfold loopR nestBefore
  simp only [List.drop_zero, List.range_zero, List.foldl_nil]
  rfl

end Setup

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
    by rw [ne _ (by decide)]; exact hb.r13, by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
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
      ∃ tr t n, Piece e m a u t tr n ∧ DoneC e m a t (loopR m a ee c A k) ∧
        n + 256 * lv m a * (nestBefore m (cw m a) ee c A k .empty).size ≤
          3 + 256 * lv m a * (nestBefore m (cw m a) ee c A c .empty).size + 1024 * lv m a * (c - k) := by
  intro r
  induction r with
  | zero =>
    intro k u hr L
    have hkc : k = c := by have := L.hk; omega
    subst hkc
    obtain ⟨tr, t, p, d⟩ := h.var_exit L
    refine ⟨tr, t, 3, p, ?_, by omega⟩
    rw [h.loopR_end, DoneC_ok, h.w0_nest hbd hs]; exact d
  | succ r ih' =>
    intro k u hr L
    have hk : k < c := by omega
    obtain ⟨tr1, t1, n1, cb, ok, p1, hcb, hsucc, sz, nle, cs⟩ := h.var_iter ih hbd hs L hk
    have L1' : 1 ≤ lv m a := h.one
    obtain ⟨L', hL'⟩ : ∃ L', lv m a = L' + 1 := ⟨lv m a - 1, by omega⟩
    have mono := h.nest_mono (ee := ee) (c := c) (A := A) (k := k + 1) (j := c) (by omega)
    rw [hL', Nat.add_sub_cancel] at nle
    unfold SBF at nle
    have e1 : c - k = (c - (k + 1)) + 1 := by omega
    have refuse : n1 + 256 * lv m a * (nestBefore m (cw m a) ee c A k .empty).size ≤
        3 + 256 * lv m a * (nestBefore m (cw m a) ee c A c .empty).size + 1024 * lv m a * (c - k) := by
      rw [hL', e1]
      generalize (nestBefore m (cw m a) ee c A k ByteArray.empty).size = x at sz mono ⊢
      generalize (nestBefore m (cw m a) ee c A (k + 1) ByteArray.empty).size = x1 at sz mono ⊢
      generalize (nestBefore m (cw m a) ee c A c ByteArray.empty).size = y at mono ⊢
      generalize c - (k + 1) = z
      generalize cb.size = w at sz nle
      have q1 : 256 * (L' + 1) * x1 ≤ 256 * (L' + 1) * y := Nat.mul_le_mul_left _ mono
      have q2 : 256 * (L' + 1) * (x + w) = 256 * (L' * x) + 256 * x + 256 * (L' * w) + 256 * w := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]; omega
      have q3 : 256 * (L' + 1) * x = 256 * (L' * x) + 256 * x := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      have q4 : 128 * (2 * L' * w + 1) = 256 * (L' * w) + 128 := by
        simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_one]; omega
      have q5 : 1024 * (L' + 1) * (z + 1) = 1024 * (L' + 1) * z + 1024 * L' + 1024 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul, Nat.mul_one]; omega
      rw [sz] at q1
      rw [q4] at nle
      rw [q3, q5]
      omega
    rcases cs with ⟨hlt, hok, L1⟩ | ⟨hge, Rf⟩ | ⟨hlt, hok, Rf⟩
    · subst hok
      obtain ⟨tr2, t2, n2, p2, d2, b2⟩ := ih' (k + 1) t1 (by omega) L1
      refine ⟨_, _, _, p1.append p2, ?_, ?_⟩
      · rw [h.loopR_ok hk (h.stepV_ok hlt hcb) hsucc.symm]
        exact d2
      · rw [sz] at b2
        rw [hL'] at b2 ⊢
        rw [e1]
        generalize (nestBefore m (cw m a) ee c A k ByteArray.empty).size = x at b2 sz ⊢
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
    · refine ⟨_, _, _, p1, ?_, refuse⟩
      rw [h.loopR_err hk (h.stepV_range hge), DoneC_err]
      exact Rf
    · refine ⟨_, _, _, p1, ?_, refuse⟩
      rw [h.loopR_err hk (h.stepV_false hlt (by subst hok; exact hcb)), DoneC_err]
      exact Rf

theorem nest_zero_size {ee c A : Nat} : (nestBefore m (cw m a) ee c A 0 .empty).size = 4 * c := by
  simp [nestBefore, Ssz.Proofs.Reference.EncodeComposes.holeBytes_size]

/-- Label 70 to label 90: variable size elements. -/
theorem var_run (ih : IH stepB m a) {ee c A : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) {u : Cpu} (V : AtVar e m a u ee c (A % 2 ^ 64)) :
    ∃ tr t n, Piece e m a u t tr n ∧ DoneC e m a t (encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a)) ∧
      n ≤ 9 + 256 * lv m a * (W0 m a).size := by
  obtain ⟨tr0, u0, p0, L0⟩ := h.var_entry hbd hs V
  obtain ⟨tr1, t1, n1, p1, d1, b1⟩ := h.var_loop ih hbd hs (c - 0) 0 u0 rfl L0
  have hw := h.w0_nest hbd hs
  rw [h.nest_zero_size, Nat.sub_zero, ← hw] at b1
  refine ⟨_, _, _, p0.append p1, by rw [h.walkC_var hbd hs]; exact d1, ?_⟩
  have : 256 * lv m a * (4 * c) = 1024 * lv m a * c := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm (lv m a) 4 c] <;> omega
  omega

end Setup

end Ssz.X86_64.ssz_encode_value
