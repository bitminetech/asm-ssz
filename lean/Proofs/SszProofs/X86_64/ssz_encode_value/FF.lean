import SszProofs.X86_64.ssz_encode_value.FE

/-! Label 41 (pass 1) for a fixed field: the call at 488 and the step to the next field. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem kle_sbf {kD cs : Nat} {u : Cpu} {J j : Nat} (hlvc : lv (mcall e u J).read (cargs e m a j) + 1 ≤ lv m a)
    (elen : encodedLength (mcall e u J).read (cargs e m a j) = cs)
    (kle : kD ≤ stepB (mcall e u J).read (cargs e m a j)) : kD ≤ SBF cs (lv m a - 1) := by
  refine Nat.le_trans kle ?_
  unfold stepB SBF; rw [elen]
  have : lv (mcall e u J).read (cargs e m a j) ≤ lv m a - 1 := by omega
  have := Nat.mul_le_mul_right cs (Nat.mul_le_mul_left 2 this)
  omega

theorem field_fixed_size {v k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (hk : k < (FS m a).length) (hv : fieldVariable (FS m a)[k] = false) {cb : ByteArray}
    (hcb : Ssz.Proofs.Reference.CallSite.EncodeChild.ChildOk (D m a) m (FS m a)[k].node (fieldSlot v (FS m a)[k]) cb true)
    (hsv : (slotValue (D m a) m (FS m a)[k].node (fieldSlot v (FS m a)[k])).isSome) : 1 ≤ cb.size := by
  obtain ⟨c, hc, hvar⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.field_node h.allValid h.node_idx.1 hbd hk
  have hcs : c.sszSize ≠ 0 := by
    intro z; rw [hv, z] at hvar; exact absurd hvar (by decide)
  have hne : (D m a).NoEmptyVector := h.dv.2.2.2.2.2.2.2.2.2.2.2.1
  have := Ssz.Proofs.Reference.CallSite.EncodeChild.fixed_size h.allValid hne hc hcs hsv
  have e3 : encodeWalk (D m a) m (FS m a)[k].node (fieldSlot v (FS m a)[k]) = cb := hcb.2.2.2
  have e4 : cb.size = c.sszSize := by rw [← e3]; exact this
  omega

theorem field_fixed_sz {v k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (hk : k < (FS m a).length) (hv : fieldVariable (FS m a)[k] = false) :
    (nodeRec (D m a) (FS m a)[k].node).sszSize ≠ 0 := by
  obtain ⟨c, hc, hvar⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.field_node h.allValid h.node_idx.1 hbd hk
  have hcs : c.sszSize ≠ 0 := by
    intro z; rw [hv, z] at hvar; exact absurd hvar (by decide)
  rw [Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hc]; exact hcs

set_option maxHeartbeats 8000000 in
/-- Pass 1 for a fixed field `k`: the call, then the loop head with `k + 1`. -/
theorem f1_fixed (ih : IH stepB m a) {v k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    {u : Cpu} (L : LoopF1 e m a u v k) (hk : k < (FS m a).length) (hv : fieldVariable (FS m a)[k] = false) :
    ∃ tr t n, ∃ cb : ByteArray, Piece e m a u t tr n ∧ LoopF1 e m a t v (k + 1) ∧
      (fixedPre (cw m a) v (FS m a) (k + 1) .empty).size = (fixedPre (cw m a) v (FS m a) k .empty).size + cb.size ∧
      1 ≤ cb.size ∧ n ≤ 26 + SBF cb.size (lv m a - 1) := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  obtain ⟨tr0, u1, q0, hb1, rip1, mem1, rcx1, regs1⟩ := h.f1_test hbd L hk
  rw [hv] at rip1
  simp only [Bool.false_eq_true, if_false] at rip1
  have olen := h.fixed_le_w0 hbd k
  obtain ⟨tr2, uc, q2, atc, savc, locc⟩ := h.field_slot (Or.inl rfl) hbd hk hb1 rip1 rcx1
    (by rw [regs1 _ (by decide) (by decide)]; exact L.r14) (by rw [mem1]; exact L.out) olen
  have pc0 : PCall m a (FS m a)[k].node (fieldSlot v (FS m a)[k]) (fixedPre (cw m a) v (FS m a) k .empty) :=
    .fieldFixed hbd hk hv
  obtain ⟨trD, f, kD, cb, ok, qD, kle, hcb, hwo, hfx, hwalk, hroom, hlvc, elen, cs⟩ :=
    h.call_run ih (J := 449 + 47) (Or.inl rfl) atc pc0
  have hok : ok = true := hfx (h.field_fixed_sz hbd hk hv)
  rcases cs with ⟨_, aft⟩ | ⟨hf, _⟩
  swap
  · exact absurd (hok.symm.trans hf) (by decide)
  have kle' := h.kle_sbf hlvc elen kle
  have cb1 := h.field_fixed_size hbd hk hv (by subst hok; exact hcb) (Ssz.Proofs.Reference.CallSite.EncodeChild.child_slot h.entry pc0).1.2.1
  have hbf := aft.base
  have lf : ∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At f.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) :=
    fun d d1 d2 => by rw [aft.locals d d2, locc d d1 d2, mem1]
  have I56 : f.mem.readSize .q (nv (R e - 136 + 56)) = nv k := by
    rw [h.local_read _ 56 (by decide), lf 56 (by decide) (by decide), L.idx]
  have pB : PathOk e m a pF5 f := by
    simp only [pF5]
    ev_path [hbf.live, aft.rip, hbf.rsp, SP, dsp, I56, h.text_of hbf.mem, Acc.incM]
    exact safeAcc_append (h.safe_frame false 56 8 (by decide)) (h.safe_frame true 56 8 (by decide))
  obtain ⟨trB, qB⟩ := path_piece _ f l_pF5 pB
  set uc2 := runPath pF5 f with huc2
  set M2 := f.mem.writeSize .q (nv (R e - 136 + 56)) (nv (k + 1)) with hM2
  have fc : uc2.rip = pcAt e.link 515 ∧ uc2.mem = M2 ∧ uc2.regs = f.regs ∧ uc2.ms = none ∧ uc2.flags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pF5, huc2, hbf.live, aft.rip, hbf.rsp, SP, I56, hbf.df, df_inc]
    all_goals rfl
  have ok2 : MemOK e m a M2 := h.memOK_store hbf.mem 56 (by decide) _
  have hbc : Base e m a uc2 := ⟨fc.2.2.2.1, fc.2.2.2.2, by rw [fc.2.2.1]; exact hbf.rsp,
    by rw [fc.2.2.1]; exact hbf.rbx, by rw [fc.2.2.1]; exact hbf.r12, by rw [fc.2.2.1]; exact hbf.r13,
    by rw [fc.2.1]; exact ok2, by rw [fc.2.1, hM2, h.local_other _ 56 32 (by omega) (by omega) (by omega)]; exact hbf.kind,
      by rw [fc.2.1, hM2, h.local_other _ 56 72 (by omega) (by omega) (by omega)]; exact hbf.saved⟩
  have pE := h.jmp_base hbc 515 0xffffffffffffff96 2 l_515 411 (by decide) (by rw [ev_offset]; decide) fc.1
  have rg : ∀ g ∈ calleeSaved, uc2.regs.get g = u.regs.get g := fun g hg => by
    have n1 : g ≠ .rax := by rintro rfl; simp [calleeSaved] at hg
    have n2 : g ≠ .rcx := by rintro rfl; simp [calleeSaved] at hg
    rw [fc.2.2.1, aft.saved g hg, savc g hg, regs1 g n1 n2]
  have lo : ∀ d, 24 ≤ d → d + 8 ≤ 144 → (d + 8 ≤ 56 ∨ 64 ≤ d) →
      u64At uc2.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) := by
    intro d d1 hd hn
    rw [fc.2.1, hM2, h.local_other _ 56 d (by omega) hd (by omega), lf d d1 hd]
  have succ : fixedPre (cw m a) v (FS m a) (k + 1) .empty = fixedPre (cw m a) v (FS m a) k .empty ++ cb := by
    rw [fixed_succ _ _ _ _ hk]; unfold fixedStep; rw [if_neg (by rw [hv]; decide)]; exact hwalk
  refine ⟨_, _, _, cb, (((q0.append q2).append qD).append qB).append pE, ⟨hbc.rip _, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    by omega⟩, by rw [succ, ByteArray.size_append], cb1, ?_⟩
  · show uc2.regs.get .rbp = _; rw [rg _ (by simp [calleeSaved])]; exact L.rbp
  · show uc2.regs.get .r14 = _; rw [rg _ (by simp [calleeSaved])]; exact L.r14
  · show u64At uc2.mem.read _ = _; rw [lo 40 (by decide) (by decide) (by decide)]; exact L.cnt
  · show u64At uc2.mem.read _ = _
    rw [fc.2.1, hM2, h.local_same _ 56 (by decide), nv_toNat (by have := L.hk; have := u64_lt u.mem.read (R e - 136 + 40); rw [L.cnt] at this; omega)]
  · show u64At uc2.mem.read _ = _; rw [lo 64 (by decide) (by decide) (by decide)]; exact L.start
  · show OutH m a uc2.mem _ _
    rw [succ, fc.2.1, hM2]
    exact h.outH_frameX (outH_mono aft.out (holes1_mono _ k)) (by rw [ByteArray.size_append]; exact hroom) _
      (by omega) (by omega) _
  · simp only [List.length_cons, List.length_nil, pF5]
    omega

end Setup

end Ssz.X86_64.ssz_encode_value
