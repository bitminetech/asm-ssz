import SszProofs.X86_64.ssz_encode_value.FA

/-! Label 40, offsets 359 to 394: the field table, the count, the start, index 0. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)

/-- Pass 1 loop head (offset 403) after `k` fields. -/
structure LoopF1 (e : Env) (m : Bytes) (a : Args) (u : Cpu) (v k : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link 411
  rbp : u.regs.get .rbp = nv ((D m a).fieldAddr (nd m a).element)
  r14 : u.regs.get .r14 = nv v
  cnt : u64At u.mem.read (R e - 136 + 40) = (FS m a).length
  idx : u64At u.mem.read (R e - 136 + 56) = k
  start : u64At u.mem.read (R e - 136 + 64) = out m a
  out : OutH m a u.mem (fixedPre (cw m a) v (FS m a) k .empty) (holes1 (FS m a) k)
  hk : k ≤ (FS m a).length

def pF0 : List (Nat × Instr) :=
  [(367, i367), (372, i372), (376, i376), (380, i380), (383, i383), (388, i388), (393, i393), (397, i397), (402, i402)]
theorem l_pF0 : pathListed pF0 = true := by decide +kernel

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem field_ptr (x : Nat) : nv x <<< 5 + nv (u64At m (a.ctx + 8)) = nv ((D m a).fieldAddr x) := by
  rw [h.ctx_fields, shl5]
  unfold Descriptor.fieldAddr fieldStride
  have hb : (D m a).base = a.desc := rfl
  rw [hb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 8000000 in
theorem fields_head {v : Nat} {u : Cpu} (F : AtFields e m a u v) :
    ∃ tr t, Piece e m a u t tr 9 ∧ LoopF1 e m a t v 0 := by
  have hb := F.base
  have r := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have E16 := h.node_load hb.mem 16 (by decide)
  rw [h.element_eq] at E16
  have L8 := h.node_load hb.mem 8 (by decide)
  rw [h.length_eq] at L8
  have C8 := h.ctx_load hb.mem 8 (by decide)
  have CR : u.mem.readSize .q (nv a.cursor) = nv (out m a) := by
    rw [h.cursor_read, F.out0.1, ByteArray.size_empty, Nat.add_zero]
  set M1 := u.mem.writeSize .q (nv (R e - 136 + 40)) (nv (nd m a).length) with hM1
  have ok1 : MemOK e m a M1 := h.memOK_store hb.mem 40 (by decide) _
  have CR1 : M1.readSize .q (nv a.cursor) = nv (out m a) := by
    have cf := h.cursorFits
    have cfr := h.cursor_frame
    rw [h.cursor_read, hM1, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ← h.cursor_read, CR]
  set M2 := M1.writeSize .q (nv (R e - 136 + 64)) (nv (out m a)) with hM2
  have ok2 : MemOK e m a M2 := h.memOK_store ok1 64 (by decide) _
  have pA : PathOk e m a pF0 u := by
    simp only [pF0]
    ev_path [hb.live, F.rip, hb.rsp, hb.r12, hb.rbx, hb.r13, h.text_of hb.mem, dsp, SP, E16, L8, C8, ← hM1, CR1,
      ← hM2, h.text_of ok1, h.text_of ok2]
    exact ⟨h.node_safe 16 (by decide), h.ctx_safe 8 (by decide), h.node_safe 8 (by decide),
      h.safe_frame true 40 8 (by decide), h.cursor_safe_r, h.safe_frame true 64 8 (by decide),
      h.safe_frame true 56 8 (by decide)⟩
  obtain ⟨trA, qA⟩ := path_piece _ u l_pF0 pA
  set ua := runPath pF0 u with hua
  set M3 := M2.writeSize .q (nv (R e - 136 + 56)) 0#64 with hM3
  have fa : ua.rip = pcAt e.link 411 ∧ ua.mem = M3 ∧ ua.ms = none ∧ ua.flags.df = false ∧
      ua.regs.get .rsp = SP e ∧ ua.regs.get .rbx = nv a.ctx ∧ ua.regs.get .r12 = nv a.node ∧
      ua.regs.get .r13 = nv a.cursor ∧ ua.regs.get .rbp = nv (nd m a).element <<< 5 + nv (u64At m (a.ctx + 8)) ∧
      ua.regs.get .r14 = nv v := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pF0, hua, hb.live, F.rip, hb.rsp, hb.r12, hb.rbx, hb.r13, SP, E16, L8, C8, ← hM1, CR1, ← hM2,
        hb.df, df_add, df_shift, F.r14]
    all_goals rfl
  rw [h.field_ptr] at fa
  have ok3 : MemOK e m a M3 := h.memOK_store ok2 56 (by decide) _
  have ll : (nd m a).length < 2 ^ 64 := by rw [← h.length_eq]; exact u64_lt _ _
  have room := h.outRoom
  have hb3 : Base e m a ua := ⟨fa.2.2.1, fa.2.2.2.1, fa.2.2.2.2.1, fa.2.2.2.2.2.1, fa.2.2.2.2.2.2.1,
    fa.2.2.2.2.2.2.2.1, by rw [fa.2.1]; exact ok3,
    by rw [fa.2.1, hM3, h.local_other _ 56 32 (by omega) (by omega) (by omega), hM2,
      h.local_other _ 64 32 (by omega) (by omega) (by omega), hM1,
      h.local_other _ 40 32 (by omega) (by omega) (by omega)]; exact hb.kind,
      by rw [fa.2.1, hM3, h.local_other _ 56 72 (by omega) (by omega) (by omega), hM2,
      h.local_other _ 64 72 (by omega) (by omega) (by omega), hM1,
      h.local_other _ 40 72 (by omega) (by omega) (by omega)]; exact hb.saved⟩
  refine ⟨_, _, qA, ⟨hb3, fa.1, fa.2.2.2.2.2.2.2.2.1, fa.2.2.2.2.2.2.2.2.2, ?_, ?_, ?_, ?_, Nat.zero_le _⟩⟩
  · rw [fa.2.1, hM3, h.local_other _ 56 40 (by omega) (by omega) (by omega), hM2,
      h.local_other _ 64 40 (by omega) (by omega) (by omega), hM1, h.local_same _ 40 (by omega), nv_toNat ll,
      h.fs_len]
  · rw [fa.2.1, hM3, h.local_same _ 56 (by omega)]; rfl
  · rw [fa.2.1, hM3, h.local_other _ 56 64 (by omega) (by omega) (by omega), hM2, h.local_same _ 64 (by omega),
      nv_toNat (by omega)]
  · have e0 : fixedPre (cw m a) v (FS m a) 0 ByteArray.empty = ByteArray.empty := rfl
    rw [fa.2.1, hM3, hM2, hM1, e0]
    exact outH_mono (h.outH_frameX (h.outH_frameX (h.outH_frameX (outH_of_out F.out0) (Nat.zero_le _) _
      (by omega) (by omega) _) (Nat.zero_le _) _ (by omega) (by omega) _) (Nat.zero_le _) _ (by omega) (by omega) _)
      (fun _ c => c.elim)

end Setup

end Ssz.X86_64.ssz_encode_value
