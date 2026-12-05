import SszProofs.X86_64.ssz_encode_value.FJ

/-! Label 46 (pass 2) for a variable field: the slot, the call at 617, the next index. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 16000000 in
/-- Pass 2 for a variable field `k`, from offset 570: the call, then the loop head with `k + 1`. -/
theorem f2_call (ih : IH stepB m a) {v k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    {u : Cpu} (hk : k < (FS m a).length) (V : MidF e m a u v k) (hv : fieldVariable (FS m a)[k] = true) :
    ∃ tr t n, ∃ (cb : ByteArray) (ok : Bool), Piece e m a u t tr n ∧
      Ssz.Proofs.Reference.CallSite.EncodeChild.ChildOk (D m a) m ((FS m a)[k]'hk).node
        (fieldSlot v ((FS m a)[k]'hk)) cb ok ∧
      varBefore (cw m a) v (FS m a) (k + 1) .empty = varPre (cw m a) v (FS m a) k .empty ++ cb ∧
      (varBefore (cw m a) v (FS m a) (k + 1) .empty).size = (varBefore (cw m a) v (FS m a) k .empty).size + cb.size ∧
      n ≤ 20 + SBF cb.size (lv m a - 1) ∧
      ((ok = true ∧ LoopF2 e m a t v (k + 1)) ∨ (ok = false ∧ Refused e m a t 31)) := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have hb := V.base
  have hpre := var_pre_eq (cw m a) v (FS m a) k hk
  have hole := Ssz.Proofs.Reference.CallSite.EncodeChild.pass1_hole_entry h.entry hbd hk hv
  have pl := h.pass_le_var (v := v) k
  have psz : (varPre (cw m a) v (FS m a) k .empty).size = (varBefore (cw m a) v (FS m a) k .empty).size := by
    rw [hpre]
    have hole' : ((FS m a)[k]'hk).sszOffset + 4 ≤ (encFixedPass (cw m a) v (FS m a) ByteArray.empty).size := hole
    have pl' : (encFixedPass (cw m a) v (FS m a) ByteArray.empty).size ≤
        (varBefore (cw m a) v (FS m a) k ByteArray.empty).size := pl
    exact Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size_eq _ _ _ (Nat.le_trans hole' pl')
  have olen : (varPre (cw m a) v (FS m a) k .empty).size ≤ encodedLength m a := by
    rw [psz]; exact h.var_le_w0 hbd k
  obtain ⟨tr2, uc, q2, atc, savc, locc⟩ := h.field_slot (Or.inr rfl) hbd hk hb V.rip V.rcx V.r14 V.out olen
  obtain ⟨trD, f, kD, cb, ok, qD, kle, hcb, hwo, hfx, hwalk, hroom, hlvc, elen, cs⟩ :=
    h.call_run ih (J := 600 + 47) (Or.inr (Or.inl rfl)) atc (.fieldVar hbd hk hv)
  have kle' := h.kle_sbf hlvc elen kle
  have succ : varBefore (cw m a) v (FS m a) (k + 1) .empty = varPre (cw m a) v (FS m a) k .empty ++ cb := by
    rw [var_succ _ _ _ _ hk]; unfold varStep; rw [if_pos hv, ← hwalk, hpre]
    simp only [ByteArray.size_empty, Nat.zero_add, Nat.sub_zero]
  have hsz : (varBefore (cw m a) v (FS m a) (k + 1) .empty).size = (varBefore (cw m a) v (FS m a) k .empty).size + cb.size := by
    rw [succ, ByteArray.size_append, psz]
  rcases cs with ⟨hok, aft⟩ | ⟨hok, Rf⟩
  swap
  · refine ⟨_, _, _, cb, ok, (q2.append qD), hcb, succ, hsz, ?_, Or.inr ⟨hok, Rf⟩⟩
    omega
  have hbf := aft.base
  have lf : ∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At f.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) :=
    fun d d1 d2 => by rw [aft.locals d d2, locc d d1 d2]
  have I56 : f.mem.readSize .q (nv (R e - 136 + 56)) = nv k := by
    rw [h.local_read _ 56 (by decide), lf 56 (by decide) (by decide), V.idx]
  have pB : PathOk e m a pG4 f := by
    simp only [pG4]
    ev_path [hbf.live, aft.rip, hbf.rsp, SP, dsp, I56, h.text_of hbf.mem, Acc.incM]
    exact safeAcc_append (h.safe_frame false 56 8 (by decide)) (h.safe_frame true 56 8 (by decide))
  obtain ⟨trB, qB⟩ := path_piece _ f l_pG4 pB
  set uc2 := runPath pG4 f with huc2
  set M2 := f.mem.writeSize .q (nv (R e - 136 + 56)) (nv (k + 1)) with hM2
  have fc : uc2.rip = pcAt e.link 666 ∧ uc2.mem = M2 ∧ uc2.regs = f.regs ∧ uc2.ms = none ∧ uc2.flags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pG4, huc2, hbf.live, aft.rip, hbf.rsp, SP, I56, hbf.df, df_inc]
    all_goals rfl
  have ok2 : MemOK e m a M2 := h.memOK_store hbf.mem 56 (by decide) _
  have hbc : Base e m a uc2 := ⟨fc.2.2.2.1, fc.2.2.2.2, by rw [fc.2.2.1]; exact hbf.rsp,
    by rw [fc.2.2.1]; exact hbf.rbx, by rw [fc.2.2.1]; exact hbf.r12, by rw [fc.2.2.1]; exact hbf.r13,
    by rw [fc.2.1]; exact ok2, by rw [fc.2.1, hM2, h.local_other _ 56 32 (by omega) (by omega) (by omega)]; exact hbf.kind,
      by rw [fc.2.1, hM2, h.local_other _ 56 72 (by omega) (by omega) (by omega)]; exact hbf.saved⟩
  have pE := h.jmp_base hbc 666 0xffffffffffffff6f 5 l_666 526 (by decide) (by rw [ev_offset]; decide) fc.1
  have rg : ∀ g ∈ calleeSaved, uc2.regs.get g = u.regs.get g := fun g hg => by
    rw [fc.2.2.1, aft.saved g hg, savc g hg]
  have lo : ∀ d, 24 ≤ d → d + 8 ≤ 144 → (d + 8 ≤ 56 ∨ 64 ≤ d) →
      u64At uc2.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) := by
    intro d d1 hd hn
    rw [fc.2.1, hM2, h.local_other _ 56 d (by omega) hd (by omega), lf d d1 hd]
  have cl : (FS m a).length < 2 ^ 64 := by rw [← V.cnt]; exact u64_lt _ _
  refine ⟨_, _, _, cb, ok, (((q2.append qD).append qB).append pE), hcb, succ, hsz, ?_,
    Or.inl ⟨hok, ⟨hbc.rip _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩⟩⟩
  · simp only [List.length_cons, List.length_nil, pG4]
    omega
  · show uc2.regs.get .rbp = _; rw [rg _ (by simp [calleeSaved])]; exact V.rbp
  · show uc2.regs.get .r14 = _; rw [rg _ (by simp [calleeSaved])]; exact V.r14
  · show u64At uc2.mem.read _ = _; rw [lo 40 (by decide) (by decide) (by decide)]; exact V.cnt
  · show u64At uc2.mem.read _ = _
    rw [fc.2.1, hM2, h.local_same _ 56 (by decide), nv_toNat (by omega)]
  · show u64At uc2.mem.read _ = _; rw [lo 64 (by decide) (by decide) (by decide)]; exact V.start
  · show OutH m a uc2.mem _ _
    rw [succ, fc.2.1, hM2]
    exact h.outH_frameX aft.out (by rw [ByteArray.size_append]; exact hroom) _ (by omega) (by omega) _

end Setup

end Ssz.X86_64.ssz_encode_value
