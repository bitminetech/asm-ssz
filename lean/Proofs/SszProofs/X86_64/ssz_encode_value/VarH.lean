import SszProofs.X86_64.ssz_encode_value.VarG

/-! Label 71, one whole turn: the call of nested element `k` and the walk past its size
header (offsets 853 to 876). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestSlot nestStep InSpan)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
/-- One turn of label 71: from the loop head with `k < c` to the loop head with `k + 1`. -/
theorem var_iter (ih : IH stepB m a) {ee c A k : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) {u : Cpu} (L : LoopV e m a u ee c A k) (hk : k < c) :
    ∃ tr t n, ∃ (cb : ByteArray) (ok : Bool), Piece e m a u t tr n ∧
      Ssz.Proofs.Reference.CallSite.EncodeChild.ChildOk (D m a) m ee (nestSlot m A k) cb ok ∧
      nestBefore m (cw m a) ee c A (k + 1) .empty = nestPre m (cw m a) ee c A k .empty ++ cb ∧
      (nestBefore m (cw m a) ee c A (k + 1) .empty).size = (nestBefore m (cw m a) ee c A k .empty).size + cb.size ∧
      n ≤ 28 + SBF cb.size (lv m a - 1) ∧
      (((nestBefore m (cw m a) ee c A k .empty).size < 2 ^ 32 ∧ ok = true ∧ LoopV e m a t ee c A (k + 1)) ∨
       (2 ^ 32 ≤ (nestBefore m (cw m a) ee c A k .empty).size ∧ Refused e m a t 31) ∨
       ((nestBefore m (cw m a) ee c A k .empty).size < 2 ^ 32 ∧ ok = false ∧ Refused e m a t 31)) := by
  have r := h.rR
  have dsp := h.depth_sub 136 (by decide)
  obtain ⟨tr1, u1, n1, q1, vm, n1le⟩ := h.var_mid hbd hs L hk
  have pc0 : PCall m a ee (nestSlot m A k) (nestPre m (cw m a) ee c A k .empty) := .elemVar hbd hs hk
  have psz := h.nest_pre_size (ee := ee) (A := A) hk
  have hsuccG : ∀ cb : ByteArray, encWalk (D m a) m (fuelW m a) ee (nestSlot m A k)
      (nestPre m (cw m a) ee c A k .empty) = nestPre m (cw m a) ee c A k .empty ++ cb →
      nestBefore m (cw m a) ee c A (k + 1) .empty = nestPre m (cw m a) ee c A k .empty ++ cb := fun cb hw =>
    (nest_succ m (cw m a) ee c A k .empty).trans hw
  rcases vm with ⟨V, hlt⟩ | ⟨Rf, hge⟩
  swap
  · obtain ⟨cb0, ok0, hok0, hw0, hroom0, _⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_walk h.entry pc0
    have hs0 := hsuccG cb0 hw0
    have sz0 : (nestBefore m (cw m a) ee c A (k + 1) .empty).size = (nestBefore m (cw m a) ee c A k .empty).size + cb0.size := by
      rw [hs0, ByteArray.size_append, psz]
    refine ⟨_, _, _, cb0, ok0, q1, hok0, hs0, sz0, by omega, Or.inr (Or.inl ⟨hge, Rf⟩)⟩
  obtain ⟨tr2, uc, q2, atc, rbpc, locc⟩ := h.var_slot hbd hs V
  obtain ⟨trD, f, kD, cb, ok, qD, kle, hcb, hwo, hfx, hwalk, hroom, hlvc, elen, cs⟩ :=
    h.call_run ih (J := 913) (Or.inr (Or.inr (Or.inr rfl))) atc pc0
  have kle' : kD ≤ SBF cb.size (lv m a - 1) := by
    refine Nat.le_trans kle ?_
    unfold stepB SBF; rw [elen]
    have : lv (mcall e uc 913).read (cargs e m a ee) ≤ lv m a - 1 := by omega
    have := Nat.mul_le_mul_right cb.size (Nat.mul_le_mul_left 2 this)
    omega
  have hsucc : nestBefore m (cw m a) ee c A (k + 1) .empty = nestPre m (cw m a) ee c A k .empty ++ cb :=
    hsuccG cb hwalk
  have hsz : (nestBefore m (cw m a) ee c A (k + 1) .empty).size = (nestBefore m (cw m a) ee c A k .empty).size + cb.size := by
    rw [hsucc, ByteArray.size_append, psz]
  rcases cs with ⟨hok, aft⟩ | ⟨hok, Rf⟩
  swap
  · refine ⟨_, _, _, cb, ok, ((q1.append q2).append qD), hcb, hsucc, hsz, ?_, Or.inr (Or.inr ⟨hlt, hok, Rf⟩)⟩
    simp only [List.length_cons, List.length_nil] at n1le ⊢
    omega
  obtain ⟨_, sp8, hstep, hfit⟩ := h.var_span hbd hs hk
  set X := walkFrom m k A with hX
  set Y := u64At m X with hY
  have hXf : X < 2 ^ 64 := by omega
  have hbf := aft.base
  have lf : ∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At f.mem.read (R e - 136 + d) = u64At u1.mem.read (R e - 136 + d) :=
    fun d d1 d2 => by rw [aft.locals d d2, locc d d1 d2]
  have F48 : f.mem.readSize .q (nv (R e - 136 + 48)) = nv X := by
    rw [h.local_read _ 48 (by decide), lf 48 (by decide) (by decide), V.ptr, Nat.mod_eq_of_lt hXf]
  have F56 : f.mem.readSize .q (nv (R e - 136 + 56)) = nv k := by
    rw [h.local_read _ 56 (by decide), lf 56 (by decide) (by decide), V.idx]
  have src := h.inspan_src sp8
  have HX : f.mem.readSize .q (nv X) = nv Y := h.load_frozen hbf.mem X src
  have hYm : Y % 18446744073709551616 = Y := Nat.mod_eq_of_lt (by omega)
  set M5 := (f.mem.writeSize .q (nv (R e - 136 + 48)) (nv (X + Y))) with hM5
  have F56' : M5.readSize .q (nv (R e - 136 + 56)) = nv k := by
    rw [h.local_read _ 56 (by decide), hM5, h.local_other _ 48 56 (by omega) (by omega) (by omega),
      lf 56 (by decide) (by decide), V.idx]
  have pC' : PathOk e m a pV5 f := by
    simp only [pV5]
    ev_path [hbf.live, aft.rip, hbf.rsp, SP, dsp, F48, HX, h.text_of hbf.mem, Acc.addMR, Acc.incM, hYm, ← hM5, F56']
    exact ⟨h.safe_frame false 48 8 (by decide), h.safe_read X 8 (by omega) (fun j hj => (src j hj).1),
      safeAcc_append (h.safe_frame false 48 8 (by decide)) (h.safe_frame true 48 8 (by decide)),
      h.text_of (h.memOK_store hbf.mem 48 (by decide) _),
      safeAcc_append (h.safe_frame false 56 8 (by decide)) (h.safe_frame true 56 8 (by decide))⟩
  obtain ⟨trC, qC⟩ := path_piece _ f l_pV5 pC'
  set M6 := M5.writeSize .q (nv (R e - 136 + 56)) (nv (k + 1)) with hM6
  set uC := runPath pV5 f with huC
  have fC : uC.mem = M6 ∧ uC.rip = pcAt e.link 941 ∧ uC.ms = none ∧ uC.flags.df = false ∧
      uC.regs.get .rsp = SP e ∧ uC.regs.get .rbx = nv a.ctx ∧ uC.regs.get .r12 = nv a.node ∧
      uC.regs.get .r13 = nv a.cursor ∧ uC.regs.get .rbp = f.regs.get .rbp := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pV5, huC, hbf.live, aft.rip, hbf.rsp, SP, F48, HX, hbf.df, hbf.rbx, hbf.r12, hbf.r13, hYm, ← hM5,
        F56', df_add, df_inc]
    all_goals rfl
  have ok6 : MemOK e m a M6 := h.memOK_store (h.memOK_store hbf.mem 48 (by decide) _) 56 (by decide) _
  have lo6 : ∀ d, d + 8 ≤ 144 → (d + 8 ≤ 48 ∨ 64 ≤ d) → u64At M6.read (R e - 136 + d) = u64At f.mem.read (R e - 136 + d) := by
    intro d hd hn
    rw [hM6, h.local_other _ 56 d (by omega) hd (by omega), hM5, h.local_other _ 48 d (by omega) hd (by omega)]
  have hbC : Base e m a uC := ⟨fC.2.2.1, fC.2.2.2.1, fC.2.2.2.2.1, fC.2.2.2.2.2.1, fC.2.2.2.2.2.2.1,
    fC.2.2.2.2.2.2.2.1, by rw [fC.1]; exact ok6, by rw [fC.1, lo6 32 (by decide) (by decide)]; exact hbf.kind, by rw [fC.1, lo6 72 (by decide) (by decide)]; exact hbf.saved⟩
  have pE := h.jmp_base hbC 941 0xffffffffffffff94 2 l_941 835 (by decide) (by rw [ev_offset]; decide) fC.2.1
  have cl : c < 2 ^ 64 := by rw [← L.cnt]; exact u64_lt _ _
  refine ⟨_, _, _, cb, ok, (((q1.append q2).append qD).append qC).append pE, hcb, hsucc, hsz, ?_,
    Or.inl ⟨hlt, hok, ⟨hbC.rip _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩⟩⟩
  · show uC.regs.get .rbp = _
    rw [fC.2.2.2.2.2.2.2.2, aft.saved .rbp (by simp [calleeSaved]), rbpc]; exact V.rbp
  · show u64At uC.mem.read _ = _
    rw [fC.1, lo6 40 (by decide) (by decide), lf 40 (by decide) (by decide)]; exact V.cnt
  · show u64At uC.mem.read _ = _
    rw [fC.1, hM6, h.local_other _ 56 48 (by omega) (by omega) (by omega), hM5, h.local_same _ 48 (by omega),
      nv_toNat hfit, hstep, Nat.mod_eq_of_lt hfit]
  · show u64At uC.mem.read _ = _
    rw [fC.1, hM6, h.local_same _ 56 (by omega), nv_toNat (by omega)]
  · show u64At uC.mem.read _ = _
    rw [fC.1, lo6 64 (by decide) (by decide), lf 64 (by decide) (by decide)]; exact V.start
  · show OutH m a uC.mem _ _
    rw [hsucc, fC.1, hM6, hM5]
    exact h.outH_frameX (h.outH_frameX aft.out (by rw [ByteArray.size_append]; exact hroom) _ (by omega) (by omega) _)
      (by rw [ByteArray.size_append]; exact hroom) _ (by omega) (by omega) _
  · simp only [List.length_cons, List.length_nil, pV5] at n1le ⊢
    omega

end Setup

end Ssz.X86_64.ssz_encode_value
