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

/-- One field of pass 2 of the reference loop (`encVarPassC`). -/
def stepF (m : Bytes) (a : Args) (v : Nat) (o : ByteArray) (f : TypeField) : Except Nat ByteArray :=
  if fieldVariable f then
    if o.size - ByteArray.empty.size < 2 ^ 32 then
      cwC m a f.node ⟨v + f.memOffset, v, formPlace⟩
        (patchOffset o (ByteArray.empty.size + f.sszOffset) (o.size - ByteArray.empty.size))
    else .error Status.RANGE
  else .ok o

/-- The reference pass 2 from field `k`, from the walk state `varBefore k`. -/
def varLoopR (m : Bytes) (a : Args) (v k : Nat) : Except Nat ByteArray :=
  ((FS m a).drop k).foldlM (stepF m a v) (varBefore (cw m a) v (FS m a) k .empty)

theorem fixedStep_eq {m : Bytes} {a : Args} {v : Nat} {f : TypeField} {cb : ByteArray}
    (hcb : Ssz.Proofs.Reference.CallSite.EncodeChild.ChildOk (D m a) m f.node ⟨v + f.memOffset, v, formPlace⟩ cb true)
    (o : ByteArray) :
    cwC m a f.node ⟨v + f.memOffset, v, formPlace⟩ o = .ok (cw m a f.node ⟨v + f.memOffset, v, formPlace⟩ o) := by
  have e1 := hcb.2.2.1 o
  have e2 := hcb.2.1 o
  show encWalkC (D m a) m (Ssz.Proofs.Reference.CallSite.EncodeChild.fuelC (D m a)) _ _ o = _
  rw [e1]
  show Ssz.Proofs.Reference.EncodeComposes.verdict true (o ++ cb) = .ok (encWalk (D m a) m (Ssz.Proofs.Reference.CallSite.EncodeChild.fuelC (D m a)) _ _ o)
  rw [e2]; rfl

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem varLoopR_step {v k : Nat} (hk : k < (FS m a).length) :
    varLoopR m a v k = (stepF m a v (varBefore (cw m a) v (FS m a) k .empty) (FS m a)[k]).bind
      (fun o => ((FS m a).drop (k + 1)).foldlM (stepF m a v) o) := by
  unfold varLoopR
  rw [List.drop_eq_getElem_cons hk, List.foldlM_cons]
  rfl

theorem varLoopR_ok {v k : Nat} (hk : k < (FS m a).length) {o : ByteArray}
    (hs : stepF m a v (varBefore (cw m a) v (FS m a) k .empty) (FS m a)[k] = .ok o)
    (ho : o = varBefore (cw m a) v (FS m a) (k + 1) .empty) : varLoopR m a v k = varLoopR m a v (k + 1) := by
  rw [h.varLoopR_step hk, hs, ho]
  unfold varLoopR
  simp only [bind, Except.bind]

theorem varLoopR_err {v k : Nat} (hk : k < (FS m a).length) {x : Nat}
    (hs : stepF m a v (varBefore (cw m a) v (FS m a) k .empty) (FS m a)[k] = .error x) :
    varLoopR m a v k = .error x := by
  rw [h.varLoopR_step hk, hs]; rfl

theorem varLoopR_end {v : Nat} :
    varLoopR m a v (FS m a).length = .ok (varBefore (cw m a) v (FS m a) (FS m a).length .empty) := by
  unfold varLoopR
  rw [List.drop_length]
  rfl

theorem stepF_fixed {v k : Nat} (hk : k < (FS m a).length) (hv : fieldVariable (FS m a)[k] = false) :
    stepF m a v (varBefore (cw m a) v (FS m a) k .empty) (FS m a)[k] = .ok (varBefore (cw m a) v (FS m a) k .empty) := by
  unfold stepF; simp only [hv, Bool.false_eq_true, if_false]

theorem stepF_ok {v : Nat} {o : ByteArray} {f : TypeField} (hv : fieldVariable f = true) {cb : ByteArray}
    (hlt : o.size < 2 ^ 32)
    (hc : Ssz.Proofs.Reference.CallSite.EncodeChild.ChildOk (D m a) m f.node ⟨v + f.memOffset, v, formPlace⟩ cb true) :
    stepF m a v o f = .ok (patchOffset o f.sszOffset o.size ++ cb) := by
  unfold stepF
  simp only [hv, if_true]
  rw [if_pos (by simpa using hlt)]
  have := hc.2.2.1 (patchOffset o (ByteArray.empty.size + f.sszOffset) (o.size - ByteArray.empty.size))
  unfold cwC
  rw [this]
  simp [Ssz.Proofs.Reference.EncodeComposes.verdict]

theorem stepF_false {v : Nat} {o : ByteArray} {f : TypeField} (hv : fieldVariable f = true) {cb : ByteArray}
    (hlt : o.size < 2 ^ 32)
    (hc : Ssz.Proofs.Reference.CallSite.EncodeChild.ChildOk (D m a) m f.node ⟨v + f.memOffset, v, formPlace⟩ cb false) :
    stepF m a v o f = .error Status.RANGE := by
  unfold stepF
  simp only [hv, if_true]
  rw [if_pos (by simpa using hlt)]
  have := hc.2.2.1 (patchOffset o (ByteArray.empty.size + f.sszOffset) (o.size - ByteArray.empty.size))
  unfold cwC
  rw [this]
  simp [Ssz.Proofs.Reference.EncodeComposes.verdict]

theorem stepF_range {v : Nat} {o : ByteArray} {f : TypeField} (hv : fieldVariable f = true)
    (hge : 2 ^ 32 ≤ o.size) : stepF m a v o f = .error Status.RANGE := by
  unfold stepF
  simp only [hv, if_true]
  rw [if_neg (by simpa using hge)]

theorem varMono {v : Nat} (k : Nat) (hk : k < (FS m a).length) :
    (varBefore (cw m a) v (FS m a) k .empty).size ≤ (varBefore (cw m a) v (FS m a) (k + 1) .empty).size := by
  rw [var_succ _ _ _ _ hk]
  exact varStep_mono (D m a) m (fuelW m a) v 0 _ _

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
    by rw [ne _ (by decide)]; exact hb.r13, by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
  have pj := h.jcc_base hba 536 .ae 0x191 6 l_536 943 (by decide) (by rw [ev_offset]; decide) fa.1
  rw [fa.2.1, decide_eq_true (Nat.le_refl _), if_pos rfl] at pj
  refine ⟨_, _, qA.append pj, ⟨hba.rip _, rfl, ?_⟩⟩
  show Out m a ua.mem _
  rw [fa.2.2.1]
  exact out_of_outH (outH_mono L.out (fun i hi => holes2_end _ i hi))

theorem varMonoAux {v : Nat} : ∀ d k, (FS m a).length - k = d → k ≤ (FS m a).length →
    (varBefore (cw m a) v (FS m a) k .empty).size ≤ (varBefore (cw m a) v (FS m a) (FS m a).length .empty).size := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have : k = (FS m a).length := by omega
    rw [this]
  | succ d ih =>
    intro k hd hk
    have hk' : k < (FS m a).length := by omega
    exact Nat.le_trans (h.varMono k hk') (ih (k + 1) (by omega) (by omega))

theorem varMonoGen {v : Nat} {k : Nat} (hk : k ≤ (FS m a).length) :
    (varBefore (cw m a) v (FS m a) k .empty).size ≤ (varBefore (cw m a) v (FS m a) (FS m a).length .empty).size :=
  h.varMonoAux _ k rfl hk

set_option maxHeartbeats 8000000 in
/-- Pass 2 from field `k`. -/
theorem pass2_loop (ih : IH stepB m a) {v : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) :
    ∀ r k (u : Cpu), (FS m a).length - k = r → LoopF2 e m a u v k →
      ∃ tr t n, Piece e m a u t tr n ∧ DoneC e m a t (varLoopR m a v k) ∧
        n + 256 * lv m a * (varBefore (cw m a) v (FS m a) k .empty).size ≤
          3 + 256 * lv m a * (varBefore (cw m a) v (FS m a) (FS m a).length .empty).size + resF (lv m a) (FS m a) k := by
  intro r
  induction r with
  | zero =>
    intro k u hr L
    have hkc : k = (FS m a).length := by have := L.hk; omega
    rw [hkc] at L ⊢
    obtain ⟨tr, t, p, d⟩ := h.f2_exit L
    refine ⟨tr, t, 3, p, ?_, by omega⟩
    rw [h.varLoopR_end, DoneC_ok, h.w0_fields hbd]; exact d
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
      refine ⟨_, _, _, p1.append p2, ?_, ?_⟩
      · rw [h.varLoopR_ok hk (h.stepF_fixed hk hv) succ.symm]; exact d2
      · rw [succ] at b2
        simp only [Bool.false_eq_true, if_false]
        omega
    · obtain ⟨tr1, t1, n1, p1, cs1, n1le⟩ := h.f2_patch hbd L hk hv
      obtain ⟨L', hL'⟩ : ∃ L', lv m a = L' + 1 := ⟨lv m a - 1, by omega⟩
      rcases cs1 with ⟨V, hlt⟩ | ⟨Rf, hge⟩
      swap
      · refine ⟨_, _, _, p1, ?_, ?_⟩
        · rw [h.varLoopR_err hk (h.stepF_range hv hge), DoneC_err]; exact Rf
        · simp only [if_true]
          have mk : (varBefore (cw m a) v (FS m a) k .empty).size ≤ (varBefore (cw m a) v (FS m a) (FS m a).length .empty).size :=
            h.varMonoGen (by omega)
          rw [hL']
          have q1 : 256 * (L' + 1) * (varBefore (cw m a) v (FS m a) k .empty).size ≤
              256 * (L' + 1) * (varBefore (cw m a) v (FS m a) (FS m a).length .empty).size := Nat.mul_le_mul_left _ mk
          have q2 : 768 * (L' + 1) = 768 * L' + 768 := by rw [Nat.mul_add, Nat.mul_one]
          omega
      obtain ⟨tr2, t2, n2, cb, ok, p2, hcb, hsucc, sz, n2le, cs2⟩ := h.f2_call ih hbd hk V hv
      rw [hL', Nat.add_sub_cancel] at n2le
      unfold SBF at n2le
      rcases cs2 with ⟨hok, L2⟩ | ⟨hok, Rf⟩
      · subst hok
        obtain ⟨tr3, t3, n3, p3, d3, b3⟩ := ih' (k + 1) t2 (by omega) L2
        refine ⟨_, _, _, (p1.append p2).append p3, ?_, ?_⟩
        · rw [h.varLoopR_ok hk (h.stepF_ok hv hlt hcb) (by rw [hsucc, var_pre_eq _ _ _ _ hk])]; exact d3
        · simp only [if_true]
          rw [sz] at b3
          rw [hL'] at b3 ⊢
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
      · refine ⟨_, _, _, p1.append p2, ?_, ?_⟩
        · rw [h.varLoopR_err hk (h.stepF_false hv hlt (by subst hok; exact hcb)), DoneC_err]; exact Rf
        · simp only [if_true]
          have mono := h.varMonoGen (v := v) (k := k + 1) (by omega)
          rw [sz] at mono
          rw [hL']
          generalize (varBefore (cw m a) v (FS m a) k ByteArray.empty).size = x at mono ⊢
          generalize (varBefore (cw m a) v (FS m a) (FS m a).length ByteArray.empty).size = y at mono ⊢
          generalize resF (L' + 1) (FS m a) (k + 1) = z
          generalize cb.size = w at mono n2le
          have q1 : 256 * (L' + 1) * (x + w) ≤ 256 * (L' + 1) * y := Nat.mul_le_mul_left _ mono
          have q2 : 256 * (L' + 1) * (x + w) = 256 * (L' * x) + 256 * x + 256 * (L' * w) + 256 * w := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]; omega
          have q3 : 256 * (L' + 1) * x = 256 * (L' * x) + 256 * x := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
          have q4 : 128 * (2 * L' * w + 1) = 256 * (L' * w) + 128 := by
            simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_one]; omega
          have q5 : 768 * (L' + 1) = 768 * L' + 768 := by rw [Nat.mul_add, Nat.mul_one]
          rw [q4] at n2le
          rw [q3, q5]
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

theorem foldlM_okAll {α β : Type} (f : β → α → Except Nat β) (g : β → α → β) (l : List α)
    (hf : ∀ x ∈ l, ∀ o, f o x = .ok (g o x)) : ∀ o, l.foldlM f o = .ok (l.foldl g o) := by
  induction l with
  | nil => intro o; rfl
  | cons x l ih =>
    intro o
    rw [List.foldlM_cons, hf x (List.mem_cons_self ..) o]
    exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) _

/-- Pass 1 never refuses: every fixed field's child is accepted. -/
theorem fixedC_ok {v : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) :
    encFixedPassC (cwC m a) v (FS m a) ByteArray.empty = .ok (encFixedPass (cw m a) v (FS m a) ByteArray.empty) := by
  unfold encFixedPassC encFixedPass
  refine foldlM_okAll h _ _ _ (fun x hx o => ?_) _
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  by_cases hv : fieldVariable (FS m a)[k] = true
  · simp only [hv, if_true]
  · have hv' : fieldVariable (FS m a)[k] = false := by simpa using hv
    have pc0 : PCall m a (FS m a)[k].node (fieldSlot v (FS m a)[k]) (fixedPre (cw m a) v (FS m a) k .empty) :=
      .fieldFixed hbd hk hv'
    obtain ⟨cb, ok, hcb, _, _, _, hfx, _⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_walk h.entry pc0
    have hok : ok = true := hfx (h.field_fixed_sz hbd hk hv')
    subst hok
    simp only [hv', Bool.false_eq_true, if_false]
    exact fixedStep_eq (m := m) (a := a) hcb o

theorem walkC_fields {v : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) :
    encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a) = varLoopR m a v 0 := by
  unfold encodeWalkC
  rw [show valueFuel (D m a) = fuelW m a + 1 from Ssz.Proofs.Reference.CallSite.EncodeChild.valueFuel_eq _]
  show encStepC (D m a) m (encWalkC (D m a) m (fuelW m a)) _ _ .empty = _
  rw [Ssz.Proofs.Reference.CallSite.EncodeChild.stepC_fields hbd]
  unfold encFieldsC
  dsimp only
  rw [show fieldRecs (D m a) (nodeRec (D m a) (nodeIndex m a)) = FS m a from rfl, h.fixedC_ok hbd]
  show encVarPassC (cwC m a) v ByteArray.empty.size (FS m a) (encFixedPass (cw m a) v (FS m a) ByteArray.empty) = _
  unfold encVarPassC varLoopR
  rw [var_zero]
  simp only [List.drop_zero]
  rfl

/-- Label 40 to label 90: a container. -/
theorem fields_run (ih : IH stepB m a) {v : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    {u : Cpu} (F : AtFields e m a u v) :
    ∃ tr t n, Piece e m a u t tr n ∧ DoneC e m a t (encodeWalkC (D m a) m (nodeIndex m a) (slotRef m a)) ∧
      n ≤ 16 + 256 * lv m a * (W0 m a).size := by
  obtain ⟨tr0, u0, p0, L0⟩ := h.fields_head F
  obtain ⟨tr1, u1, n1, p1, L1, b1⟩ := h.pass1_loop ih hbd _ 0 u0 rfl L0
  obtain ⟨tr2, t2, n2, p2, d2, b2⟩ := h.pass2_loop ih hbd _ 0 u1 rfl L1
  have hw := h.w0_fields hbd
  rw [← hw] at b2
  rw [var_zero, ← fixed_all] at b2
  have e0 : (fixedPre (cw m a) v (FS m a) 0 ByteArray.empty).size = 0 := rfl
  rw [e0, Nat.mul_zero] at b1
  refine ⟨_, _, _, (p0.append p1).append p2, ?_, by omega⟩
  rw [h.walkC_fields hbd]; exact d2

end Setup

end Ssz.X86_64.ssz_encode_value
