import SszProofs.X86_64.ssz_encode_value.PubVD

/-! Public trace of the variable size elements, two runs: the walk past the child's size
header and the jump back to the loop head (offsets 923 to 941), after a call that returned 0.

`Setup.var_back` is the last part of `Setup.var_iter` with the path `pV5` and the facts the
two runs need (the walk pointer read from the frame) exposed. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestSlot nestStep InSpan)
open Crypto.ARM64.Imported (DataAccess)
set_option maxHeartbeats 4000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The bytes before element `k` fit the output. -/
theorem nest_room {ee c A k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) (hk : k < c) :
    (nestBefore m (cw m a) ee c A k .empty).size ≤ encodedLength m a ∧
      out m a + (nestBefore m (cw m a) ee c A k .empty).size < 2 ^ 64 := by
  have room := h.outRoom
  have cf := h.cursorFits
  have pc0 : PCall m a ee (nestSlot m A k) (nestPre m (cw m a) ee c A k .empty) := .elemVar hbd hs hk
  obtain ⟨cb0, ok0, _, _, hroom0, _⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_walk h.entry pc0
  have psz := h.nest_pre_size (ee := ee) (A := A) hk
  have o4 : 4 * c ≤ (nestBefore m (cw m a) ee c A k .empty).size := h.nest_size_le
  have olen : (nestBefore m (cw m a) ee c A k .empty).size ≤ encodedLength m a := by omega
  exact ⟨olen, by omega⟩

set_option maxHeartbeats 8000000 in
/-- Offsets 923 to 941 (the end of `var_iter`): the path, the walk pointer, and the loop head. -/
theorem var_back {ee c A k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) {u1 uc f : Cpu} {cb : ByteArray}
    (V : MidV e m a u1 878 ee c A k) (rbpc : uc.regs.get .rbp = u1.regs.get .rbp)
    (locc : ∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At uc.mem.read (R e - 136 + d) = u64At u1.mem.read (R e - 136 + d))
    (aft : AfterCall e m a uc f 913 (nestPre m (cw m a) ee c A k .empty ++ cb) (holesV (k + 1) c))
    (hsucc : nestBefore m (cw m a) ee c A (k + 1) .empty = nestPre m (cw m a) ee c A k .empty ++ cb)
    (hroom : (nestPre m (cw m a) ee c A k .empty).size + cb.size ≤ encodedLength m a) :
    (PathOk e m a pV5 f ∧ f.mem.readSize .q (nv (R e - 136 + 48)) = nv (walkFrom m k A) ∧
      Base e m a (runPath pV5 f) ∧ (runPath pV5 f).rip = pcAt e.link 941) ∧
    ∃ tr t, Piece e m a f t tr 5 ∧ LoopV e m a t ee c A (k + 1) := by
  have r := h.rR
  have dsp := h.depth_sub 136 (by decide)
  obtain ⟨_, sp8, hstep, hfit⟩ := h.var_span hbd hs V.hk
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
  have hYm : Y % 18446744073709551616 = Y := Nat.mod_eq_of_lt (u64_lt m X)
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
    fC.2.2.2.2.2.2.2.1, by rw [fC.1]; exact ok6, by rw [fC.1, lo6 32 (by decide) (by decide)]; exact hbf.kind,
      by rw [fC.1, lo6 72 (by decide) (by decide)]; exact hbf.saved⟩
  have pE := h.jmp_base hbC 941 0xffffffffffffff94 2 l_941 835 (by decide) (by rw [ev_offset]; decide) fC.2.1
  have cl : c < 2 ^ 64 := by rw [← V.cnt]; exact u64_lt _ _
  have nextFit : k + 1 < 2 ^ 64 := by have := V.hk; omega
  refine ⟨⟨pC', F48, hbC, fC.2.1⟩, _, _, (qC.append pE).congr rfl rfl,
    ⟨hbC.rip _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, by have := V.hk; omega⟩⟩
  · show uC.regs.get .rbp = _
    rw [fC.2.2.2.2.2.2.2.2, aft.saved .rbp (by simp [calleeSaved]), rbpc]; exact V.rbp
  · show u64At uC.mem.read _ = _
    rw [fC.1, lo6 40 (by decide) (by decide), lf 40 (by decide) (by decide)]; exact V.cnt
  · show u64At uC.mem.read _ = _
    rw [fC.1, hM6, h.local_other _ 56 48 (by omega) (by omega) (by omega), hM5, h.local_same _ 48 (by omega),
      nv_toNat hfit, hstep, Nat.mod_eq_of_lt hfit]
  · show u64At uC.mem.read _ = _
    rw [fC.1, hM6, h.local_same _ 56 (by omega), nv_toNat nextFit]
  · show u64At uC.mem.read _ = _
    rw [fC.1, lo6 64 (by decide) (by decide), lf 64 (by decide) (by decide)]; exact V.start
  · show OutH m a uC.mem _ _
    rw [hsucc, fC.1, hM6, hM5]
    exact h.outH_frameX (h.outH_frameX aft.out (by rw [ByteArray.size_append]; exact hroom) _ (by omega) (by omega) _)
      (by rw [ByteArray.size_append]; exact hroom) _ (by omega) (by omega) _

end Setup

end Ssz.X86_64.ssz_encode_value
