import SszProofs.X86_64.ssz_encode_value.VarA

/-! Label 70 (offsets 0x2f1 to 0x30f): the offset table of `c` holes, and the loop head
(label 71) with its exit to label 90. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestSlot nestStep)
open Crypto.ARM64.Imported (DataAccess)

/-- The table entries of elements `k` to `c - 1` are not yet written. -/
def holesV (k c : Nat) (i : Nat) : Prop := 4 * k ≤ i ∧ i < 4 * c

/-- Label 71 after `k` nested elements. -/
structure LoopV (e : Env) (m : Bytes) (a : Args) (u : Cpu) (ee c A k : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link 835
  rbp : u.regs.get .rbp = nv ((D m a).nodeAddr ee)
  cnt : u64At u.mem.read (R e - 136 + 40) = c
  ptr : u64At u.mem.read (R e - 136 + 48) = walkFrom m k A % 2 ^ 64
  idx : u64At u.mem.read (R e - 136 + 56) = k
  start : u64At u.mem.read (R e - 136 + 64) = out m a
  out : OutH m a u.mem (nestBefore m (cw m a) ee c A k .empty) (holesV k c)
  hk : k ≤ c

def pV0 : List (Nat × Instr) := [(804, i804), (808, i808), (813, i813), (818, i818), (822, i822), (826, i826)]
theorem l_pV0 : pathListed pV0 = true := by decide +kernel
def pV1 : List (Nat × Instr) := [(835, i835), (840, i840)]
theorem l_pV1 : pathListed pV1 = true := by decide +kernel
theorem l_845 : listed ev 845 [i845] = true := by decide +kernel

theorem leaIdx4_step' (s : Cpu) (live : s.ms = none) (dst base idx : GPR) (len : Nat) :
    X86.step ⟨.lea .q dst {base := some base, index := some idx, scale := Scale.s4, disp := 0x0#64}, len⟩ s = {s with
      regs := s.regs.set dst (s.regs.get base + s.regs.get idx * 4 + 0),
      rip := s.rip + BitVec.ofNat 64 len} := leaIdx4_step s live dst base idx len

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem w0_nest {ee c A : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) : W0 m a = nestBefore m (cw m a) ee c A c .empty := by
  rw [h.w0_elems hbd, Ssz.Proofs.Reference.CallSite.EncodeChild.elems_nest _ hs]
  rfl

theorem nest_size_le {ee c A k : Nat} :
    4 * c ≤ (nestBefore m (cw m a) ee c A k .empty).size := by
  unfold nestBefore
  refine Nat.le_trans ?_ (Ssz.Proofs.Reference.CallSite.EncodeChild.fold_mono _
    (fun o x => Nat.le_trans (Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size _ _ _)
      (Ssz.Proofs.Reference.CallSite.EncodeChild.walk_size _ m _ _ _ _)) _ _)
  simp [Ssz.Proofs.Reference.EncodeComposes.holeBytes_size]

set_option maxHeartbeats 8000000 in
/-- Label 70: the table start saved, `cursor.out` past `4c` hole bytes, the index 0. -/
theorem var_entry {ee c A : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) {u : Cpu} (V : AtVar e m a u ee c (A % 2 ^ 64)) :
    ∃ tr t, Piece e m a u t tr 6 ∧ LoopV e m a t ee c A 0 := by
  have hb := V.base
  have r0 := h.rR
  have room := h.outRoom
  have cf := h.cursorFits
  have dsp := h.depth_sub 136 (by decide)
  have hw := h.w0_nest hbd hs
  have c4 : 4 * c ≤ encodedLength m a := by
    rw [h.len_eq, hw]; exact h.nest_size_le
  have CR : u.mem.readSize .q (nv a.cursor) = nv (out m a) := by
    rw [h.cursor_read, V.out0.1, ByteArray.size_empty, Nat.add_zero]
  have C40 := h.local_read u.mem 40 (by decide)
  rw [V.cnt] at C40
  set M1 := u.mem.writeSize .q (nv (R e - 136 + 64)) (nv (out m a)) with hM1
  have ok1 : MemOK e m a M1 := h.memOK_store hb.mem 64 (by decide) _
  have C40' : M1.readSize .q (nv (R e - 136 + 40)) = nv c := by
    rw [h.local_read _ 40 (by decide), hM1, h.local_other _ 64 40 (by omega) (by omega) (by omega), V.cnt]
  have ok2 : MemOK e m a (M1.writeSize .q (nv a.cursor) (nv (out m a + 4 * c))) := h.memOK_cursor ok1 _
  have cl : c < 2 ^ 64 := by omega
  have hc4 : (nv c * 4 : Val).toNat = 4 * c := by
    rw [BitVec.toNat_mul, nv_toNat cl]; simp; omega
  have pA : PathOk e m a pV0 u := by
    simp only [pV0]
    ev_path [hb.live, V.rip, hb.rsp, hb.r13, dsp, SP, h.text_of hb.mem, CR, ← hM1, C40', h.text_of ok1, leaIdx4_step',
      hc4]
    exact ⟨h.cursor_safe_r, h.safe_frame true 64 8 (by decide), h.safe_frame false 40 8 (by decide), h.cursor_safe_w,
      h.text_of ok2, h.safe_frame true 56 8 (by decide)⟩
  obtain ⟨trA, qA⟩ := path_piece _ u l_pV0 pA
  set ua := runPath pV0 u with hua
  set M2 := (M1.writeSize .q (nv a.cursor) (nv (out m a + 4 * c))).writeSize .q (nv (R e - 136 + 56)) 0#64 with hM2
  have fa : ua.rip = pcAt e.link 835 ∧ ua.ms = none ∧ ua.flags.df = false ∧ ua.mem = M2 ∧
      ua.regs.get .rsp = u.regs.get .rsp ∧ ua.regs.get .rbx = u.regs.get .rbx ∧
      ua.regs.get .r12 = u.regs.get .r12 ∧ ua.regs.get .r13 = u.regs.get .r13 ∧ ua.regs.get .rbp = u.regs.get .rbp := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pV0, hua, hb.live, V.rip, hb.rsp, hb.r13, SP, CR, ← hM1, C40', leaIdx4_step', hc4, hb.df]
    all_goals rfl
  have ok3 : MemOK e m a M2 := h.memOK_store ok2 56 (by decide) _
  have loc : ∀ d, d + 8 ≤ 144 → (d + 8 ≤ 56 ∨ 64 ≤ d) → (d + 8 ≤ 64 ∨ 72 ≤ d) → u64At M2.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) := by
    intro d hd n56 n64
    rw [hM2, h.local_other _ 56 d (by omega) hd (by omega), h.local_cursor _ d hd, hM1,
      h.local_other _ 64 d (by omega) hd (by omega)]
  have hbA : Base e m a ua := ⟨fa.2.1, fa.2.2.1, by rw [fa.2.2.2.2.1]; exact hb.rsp,
    by rw [fa.2.2.2.2.2.1]; exact hb.rbx, by rw [fa.2.2.2.2.2.2.1]; exact hb.r12,
    by rw [fa.2.2.2.2.2.2.2.1]; exact hb.r13, by rw [fa.2.2.2.1]; exact ok3,
    by rw [fa.2.2.2.1, loc 32 (by decide) (by decide) (by decide)]; exact hb.kind,
      by rw [fa.2.2.2.1, loc 72 (by decide) (by decide) (by decide)]; exact hb.saved⟩
  have ol : out m a < 2 ^ 64 := by omega
  refine ⟨_, _, qA, ⟨hbA, fa.1, by rw [fa.2.2.2.2.2.2.2.2]; exact V.rbp, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _⟩⟩
  · rw [fa.2.2.2.1, loc 40 (by decide) (by decide) (by decide)]; exact V.cnt
  · rw [fa.2.2.2.1, loc 48 (by decide) (by decide) (by decide)]; exact V.ptr
  · rw [fa.2.2.2.1, hM2, h.local_same _ 56 (by decide)]; rfl
  · rw [fa.2.2.2.1, hM2, h.local_other _ 56 64 (by omega) (by omega) (by omega), h.local_cursor _ 64 (by decide), hM1,
      h.local_same _ 64 (by decide), nv_toNat ol]
  · refine ⟨?_, fun _ i hni => absurd ⟨Nat.zero_le _, ?_⟩ hni⟩
    · have cfr := h.cursor_frame
      rw [fa.2.2.2.1, hM2, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
        h.u64_cursor_store, nv_toNat (by omega)]
      simp [nestBefore, Ssz.Proofs.Reference.EncodeComposes.holeBytes_size]
    · have := i.isLt
      simp only [nestBefore, List.range_zero, List.foldl_nil, ByteArray.size_append, ByteArray.size_empty,
        Ssz.Proofs.Reference.EncodeComposes.holeBytes_size] at this
      omega

end Setup

end Ssz.X86_64.ssz_encode_value
