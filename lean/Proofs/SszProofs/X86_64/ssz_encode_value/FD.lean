import SszProofs.X86_64.ssz_encode_value.FC

/-! Label 41 (pass 1) for a variable field: `cursor.out` past a 4-byte hole (offsets 434 to
498). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)

def pF4 : List (Nat × Instr) := [(442, i442)]
theorem l_pF4 : pathListed pF4 = true := by decide +kernel
theorem l_447 : listed ev 447 [i447] = true := by decide +kernel
def pF5 : List (Nat × Instr) := [(510, i510)]
theorem l_pF5 : pathListed pF5 = true := by decide +kernel
theorem l_515 : listed ev 515 [i515] = true := by decide +kernel

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- `cursor.out` moved past a hole of 4 bytes. -/
theorem outH_skip4 {M : Mem} {o : ByteArray} {H H' : Nat → Prop} (ho : OutH m a M o H)
    (hlen : o.size + 4 ≤ encodedLength m a) (hs : ∀ i, H i → H' i)
    (hn : ∀ i, o.size ≤ i → i < o.size + 4 → H' i) :
    OutH m a (M.writeSize .q (nv a.cursor) (nv (out m a + o.size + 4)))
      (o ++ Ssz.Reference.holeBytes 4) H' := by
  have room := h.outRoom
  have cf := h.cursorFits
  refine ⟨?_, fun hw i hni => ?_⟩
  · rw [h.u64_cursor_store, nv_toNat (by omega), ByteArray.size_append,
      Ssz.Proofs.Reference.EncodeComposes.holeBytes_size, Nat.add_assoc]
  · have hs4 : (o ++ Ssz.Reference.holeBytes 4).size = o.size + 4 := by
      rw [ByteArray.size_append, Ssz.Proofs.Reference.EncodeComposes.holeBytes_size]
    have il : i.val < o.size := by
      have := Nat.lt_of_lt_of_eq i.isLt hs4
      by_contra c; exact hni (hn _ (by omega) (by omega))
    have oc := h.out_cursor hw
    unfold Apart at oc
    show byteAt _ _ = _
    unfold byteAt
    rw [store_nat_outside _ _ (by omega) _ _ (by rw [nv_toNat (by omega)]; omega)]
    have := ho.2 hw ⟨i.val, il⟩ (fun c => hni (hs _ c))
    unfold byteAt at this
    rw [this]
    simp only [Fin.getElem_fin]
    rw [ByteArray.getElem_append_left il]

set_option maxHeartbeats 8000000 in
/-- Pass 1 for a variable field `k`. -/
theorem f1_var {v k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v) {u : Cpu}
    (L : LoopF1 e m a u v k) (hk : k < (FS m a).length) (hv : fieldVariable (FS m a)[k] = true) :
    ∃ tr t, Piece e m a u t tr 11 ∧ LoopF1 e m a t v (k + 1) := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have room := h.outRoom
  have cf := h.cursorFits
  obtain ⟨tr0, u1, q0, hb1, rip1, mem1, rcx1, regs1⟩ := h.f1_test hbd L hk
  rw [if_pos hv] at rip1
  set o := fixedPre (cw m a) v (FS m a) k .empty with ho
  have off : o.size = (FS m a)[k].sszOffset :=
    Ssz.Proofs.Reference.CallSite.EncodeChild.pass1_offset_entry h.entry hbd hk
  have hole := Ssz.Proofs.Reference.CallSite.EncodeChild.pass1_hole_entry h.entry hbd hk hv
  have fpl := h.fixed_le_w0 hbd (FS m a).length
  rw [fixed_all] at fpl
  have olen : o.size + 4 ≤ encodedLength m a := by
    have : (FS m a)[k].sszOffset + 4 ≤ (encFixedPass (cw m a) v (FS m a) ByteArray.empty).size := hole
    omega
  have CR : u1.mem.readSize .q (nv a.cursor) = nv (out m a + o.size) := by
    rw [mem1, h.cursor_read, L.out.1]
  have pA : PathOk e m a pF4 u1 := by
    simp only [pF4]
    ev_path [hb1.live, rip1, hb1.r13, hb1.rsp, SP, dsp, CR, h.text_of hb1.mem, Acc.addMI]
    exact safeAcc_append h.cursor_safe_r h.cursor_safe_w
  obtain ⟨trA, qA⟩ := path_piece _ u1 l_pF4 pA
  set ua := runPath pF4 u1 with hua
  set M1 := u1.mem.writeSize .q (nv a.cursor) (nv (out m a + o.size + 4)) with hM1
  have fa : ua.rip = pcAt e.link 447 ∧ ua.mem = M1 ∧ ua.regs = u1.regs ∧ ua.ms = none ∧ ua.flags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pF4, hua, hb1.live, rip1, hb1.r13, CR, hb1.df, df_add]
    all_goals rfl
  have ok1 : MemOK e m a M1 := h.memOK_cursor hb1.mem _
  have hba : Base e m a ua := ⟨fa.2.2.2.1, fa.2.2.2.2, by rw [fa.2.2.1]; exact hb1.rsp,
    by rw [fa.2.2.1]; exact hb1.rbx, by rw [fa.2.2.1]; exact hb1.r12, by rw [fa.2.2.1]; exact hb1.r13,
    by rw [fa.2.1]; exact ok1, by rw [fa.2.1, hM1, h.local_cursor _ 32 (by decide)]; exact hb1.kind,
      by rw [fa.2.1, hM1, h.local_cursor _ 72 (by decide)]; exact hb1.saved⟩
  have pj := h.jmp_base hba 447 0x3d 2 l_447 510 (by decide) (by rw [ev_offset]; decide) fa.1
  set ub := {ua with rip := pcAt e.link 510} with hub
  have I56 : ub.mem.readSize .q (nv (R e - 136 + 56)) = nv k := by
    rw [h.local_read _ 56 (by decide), hub]
    show nv (u64At ua.mem.read _) = _
    rw [fa.2.1, hM1, h.local_cursor _ 56 (by decide), mem1, L.idx]
  have I56' : M1.readSize .q (nv (R e - 136 + 56)) = nv k := by
    rw [h.local_read _ 56 (by decide), hM1, h.local_cursor _ 56 (by decide), mem1, L.idx]
  have pB : PathOk e m a pF5 ub := by
    simp only [pF5]
    ev_path [hba.live, hub, hba.rsp, SP, dsp, I56, h.text_of hba.mem, Acc.incM]
    exact safeAcc_append (h.safe_frame false 56 8 (by decide)) (h.safe_frame true 56 8 (by decide))
  obtain ⟨trB, qB⟩ := path_piece _ ub l_pF5 pB
  set uc := runPath pF5 ub with huc
  set M2 := M1.writeSize .q (nv (R e - 136 + 56)) (nv (k + 1)) with hM2
  have fc : uc.rip = pcAt e.link 515 ∧ uc.mem = M2 ∧ uc.regs = ua.regs ∧ uc.ms = none ∧ uc.flags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pF5, huc, hub, hba.live, hba.rsp, SP, I56, fa.2.1, I56', hba.df, df_inc]
    all_goals rfl
  have ok2 : MemOK e m a M2 := h.memOK_store ok1 56 (by decide) _
  have hbc : Base e m a uc := ⟨fc.2.2.2.1, fc.2.2.2.2, by rw [fc.2.2.1]; exact hba.rsp,
    by rw [fc.2.2.1]; exact hba.rbx, by rw [fc.2.2.1]; exact hba.r12, by rw [fc.2.2.1]; exact hba.r13,
    by rw [fc.2.1]; exact ok2, by rw [fc.2.1, hM2, h.local_other _ 56 32 (by omega) (by omega) (by omega), hM1, h.local_cursor _ 32 (by decide)]; exact hb1.kind,
      by rw [fc.2.1, hM2, h.local_other _ 56 72 (by omega) (by omega) (by omega), hM1, h.local_cursor _ 72 (by decide)]; exact hb1.saved⟩
  have pE := h.jmp_base hbc 515 0xffffffffffffff96 2 l_515 411 (by decide) (by rw [ev_offset]; decide) fc.1
  have lo : ∀ d, d + 8 ≤ 144 → (d + 8 ≤ 56 ∨ 64 ≤ d) →
      u64At uc.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) := by
    intro d hd hn
    rw [fc.2.1, hM2, h.local_other _ 56 d (by omega) hd (by omega), hM1, h.local_cursor _ d hd, mem1]
  have rg : ∀ g, g ≠ .rax → g ≠ .rcx → uc.regs.get g = u.regs.get g := fun g n1 n2 => by
    rw [fc.2.2.1, fa.2.2.1, regs1 g n1 n2]
  have cl : (FS m a).length < 2 ^ 64 := by rw [← L.cnt]; exact u64_lt _ _
  refine ⟨_, _, (((q0.append qA).append pj).append qB).append pE, ⟨hbc.rip _, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    by omega⟩⟩
  · show uc.regs.get .rbp = _; rw [rg _ (by decide) (by decide)]; exact L.rbp
  · show uc.regs.get .r14 = _; rw [rg _ (by decide) (by decide)]; exact L.r14
  · show u64At uc.mem.read _ = _; rw [lo 40 (by decide) (by decide)]; exact L.cnt
  · show u64At uc.mem.read _ = _
    rw [fc.2.1, hM2, h.local_same _ 56 (by decide), nv_toNat (by omega)]
  · show u64At uc.mem.read _ = _; rw [lo 64 (by decide) (by decide)]; exact L.start
  · show OutH m a uc.mem _ _
    have succ : fixedPre (cw m a) v (FS m a) (k + 1) .empty = o ++ Ssz.Reference.holeBytes 4 := by
      rw [fixed_succ _ _ _ _ hk]; unfold fixedStep; rw [if_pos hv]
    rw [succ, fc.2.1, hM2, hM1, mem1]
    refine h.outH_frameX (h.outH_skip4 L.out olen (holes1_mono _ k) (fun i i1 i2 =>
      holes1_add _ k hk hv i (Or.inr ⟨by rw [← off]; exact i1, by rw [← off]; exact i2⟩))) ?_ _ (by omega) (by omega) _
    rw [ByteArray.size_append, Ssz.Proofs.Reference.EncodeComposes.holeBytes_size]; exact olen

end Setup

end Ssz.X86_64.ssz_encode_value
