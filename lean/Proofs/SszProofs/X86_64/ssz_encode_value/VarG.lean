import SszProofs.X86_64.ssz_encode_value.VarF

/-! Label 71, offsets 818 to 876: the slot of nested element `k`, the recursive call, the
walk past its size header, and the jump back to the loop head. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestSlot nestStep InSpan)
open Crypto.ARM64.Imported (DataAccess)

def pV4 : List (Nat × Instr) :=
  [(878, i878), (883, i883), (887, i887), (892, i892), (901, i901), (904, i904), (907, i907), (910, i910)]
theorem l_pV4 : pathListed pV4 = true := by decide +kernel
def pV5 : List (Nat × Instr) := [(923, i923), (928, i928), (931, i931), (936, i936)]
theorem l_pV5 : pathListed pV5 = true := by decide +kernel
theorem l_941 : listed ev 941 [i941] = true := by decide +kernel

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem var_span {ee c A k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) (hk : k < c) :
    8 ≤ u64At m (walkFrom m k A) ∧ InSpan (D m a) m (nodeIndex m a) (slotRef m a) (walkFrom m k A) 8 ∧
      walkFrom m (k + 1) A = walkFrom m k A + u64At m (walkFrom m k A) ∧
      walkFrom m k A + u64At m (walkFrom m k A) < 2 ^ 64 := by
  obtain ⟨hv, hsv⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.entry_parts h.entry
  obtain ⟨h8, h2, h3, h4⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_var_in hv hsv hbd hs hk
  exact ⟨h8, Ssz.Proofs.Reference.CallSite.EncodeChild.inSpan_sub h2 h8, h3, h4⟩

set_option maxHeartbeats 8000000 in
/-- Offsets 818 to 850: the child slot `nestSlot` at `SP` and the call arguments. -/
theorem var_slot {ee c A k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) {u : Cpu} (V : MidV e m a u 878 ee c A k) :
    ∃ tr t, Piece e m a u t tr 8 ∧
      AtCall e m a t 913 ee (nestSlot m A k) (nestPre m (cw m a) ee c A k .empty) (holesV (k + 1) c) ∧
      t.regs.get .rbp = u.regs.get .rbp ∧
      (∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At t.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d)) := by
  have r := h.rR
  have hb := V.base
  have dsp := h.depth_sub 136 (by decide)
  obtain ⟨_, _, _, hfit⟩ := h.var_span hbd hs V.hk
  set X := walkFrom m k A with hX
  have hXf : X < 2 ^ 64 := by omega
  have P48 : u.mem.readSize .q (nv (R e - 136 + 48)) = nv X := by
    rw [h.local_read u.mem 48 (by decide), V.ptr, Nat.mod_eq_of_lt hXf]
  have pB' : PathOk e m a pV4 u := by
    simp only [pV4]
    ev_path [hb.live, V.rip, hb.rsp, SP, dsp, P48, h.text_of hb.mem]
    have m1 := h.memOK_storeX hb.mem (R e - 136) (by omega) (by omega) (nv X)
    have m2 := h.memOK_storeX m1 (R e - 136 + 8) (by omega) (by omega) (nv X)
    have m3 := h.memOK_storeX m2 (R e - 136 + 16) (by omega) (by omega) 1#64
    refine ⟨h.safe_frameX false _ 8 (by omega) (by omega), h.safe_frameX true _ 8 (by omega) (by omega),
      h.text_of m1, h.safe_frameX true _ 8 (by omega) (by omega), h.text_of m2,
      h.safe_frameX true _ 8 (by omega) (by omega), ?_⟩
    repeat' apply And.intro
    all_goals exact h.text_of m3
  obtain ⟨trB, qB⟩ := path_piece _ u l_pV4 pB'
  set M3 := ((u.mem.writeSize .q (nv (R e - 136)) (nv X)).writeSize .q (nv (R e - 136 + 8)) (nv X)).writeSize .q
    (nv (R e - 136 + 16)) 1#64 with hM3
  set uc := runPath pV4 u with huc
  have fc : uc.mem = M3 ∧ uc.rip = pcAt e.link 913 ∧ uc.ms = none ∧ uc.flags.df = false ∧
      uc.regs.get .rsi = nv ((D m a).nodeAddr ee) ∧ uc.regs.get .rdi = nv a.ctx ∧ uc.regs.get .rdx = SP e ∧
      uc.regs.get .rcx = nv a.cursor ∧ uc.regs.get .rsp = SP e ∧ uc.regs.get .rbx = nv a.ctx ∧
      uc.regs.get .r12 = nv a.node ∧ uc.regs.get .r13 = nv a.cursor ∧ uc.regs.get .rbp = u.regs.get .rbp := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pV4, huc, hb.live, V.rip, hb.rsp, SP, P48, hb.df, V.rbp, hb.rbx, hb.r12, hb.r13]
    all_goals rfl
  have loc : ∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At uc.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) := by
    intro d d1 d2
    rw [fc.1, hM3, h.local_other _ 16 d (by omega) d2 (by omega), h.local_other _ 8 d (by omega) d2 (by omega)]
    have := h.local_other u.mem 0 d (by omega) d2 (by omega) (nv X)
    rw [Nat.add_zero] at this; rw [this]
  have psz := h.nest_pre_size (ee := ee) (A := A) V.hk
  have pc0 : PCall m a ee (nestSlot m A k) (nestPre m (cw m a) ee c A k .empty) := .elemVar hbd hs V.hk
  obtain ⟨cb0, ok0, _, _, hroom0, _⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_walk h.entry pc0
  have olen : (nestPre m (cw m a) ee c A k .empty).size ≤ encodedLength m a := by omega
  refine ⟨_, _, qB, ⟨⟨fc.2.2.1, fc.2.2.2.1, fc.2.2.2.2.2.2.2.2.1, fc.2.2.2.2.2.2.2.2.2.1, fc.2.2.2.2.2.2.2.2.2.2.1,
      fc.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩, fc.2.1, fc.2.2.2.2.1, fc.2.2.2.2.2.1, fc.2.2.2.2.2.2.1,
      fc.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩, fc.2.2.2.2.2.2.2.2.2.2.2.2, loc⟩
  · rw [fc.1]
    exact h.memOK_storeX (h.memOK_storeX (h.memOK_storeX hb.mem _ (by omega) (by omega) _) _ (by omega)
      (by omega) _) _ (by omega) (by omega) _
  · rw [loc 32 (by decide) (by decide)]; exact hb.kind
  · rw [loc 72 (by decide) (by decide)]; exact hb.saved
  · rw [fc.1, hM3, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_same _ _ (by omega) _, nv_toNat hXf]; rfl
  · rw [fc.1, hM3, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_same _ _ (by omega) _, nv_toNat hXf]; rfl
  · rw [fc.1, hM3, ssz_child_level.u64_store_same _ _ (by omega) _]; rfl
  · rw [fc.1]
    exact h.outH_frameX (h.outH_frameX (h.outH_frameX V.out olen _ (by omega) (by omega) _) olen _ (by omega)
      (by omega) _) olen _ (by omega) (by omega) _

end Setup

end Ssz.X86_64.ssz_encode_value
