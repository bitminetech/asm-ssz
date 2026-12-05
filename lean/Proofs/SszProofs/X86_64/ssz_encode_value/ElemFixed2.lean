import SszProofs.X86_64.ssz_encode_value.ElemFixed

/-! One turn of the loop of composite elements in place. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot elemStep)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
theorem elem_iter (ih : IH stepB m a) {ee c A : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hes : (nodeRec (D m a) ee).sszSize ≠ 0) (hbk : ¬(nodeRec (D m a) ee).kind ≤ kindBoolean)
    (hee : ee < (D m a).nodesCount) (hfit : ∀ k ≤ c, A + k * (nodeRec (D m a) ee).memSize < 2 ^ 64)
    {u : Cpu} {k : Nat} (L : LoopE e m a u ee c A k) (hk : k < c) :
    ∃ tr t n cb, Piece e m a u t tr n ∧ LoopE e m a t ee c A (k + 1) ∧
      elemPre (D m a) (cw m a) ee A (k + 1) .empty = elemPre (D m a) (cw m a) ee A k .empty ++ cb ∧
      1 ≤ cb.size ∧ n ≤ 20 + SBF cb.size (lv m a - 1) := by
  have r := h.rR
  have hb := L.base
  have dsp := h.depth_sub 136 (by decide)
  set o := elemPre (D m a) (cw m a) ee A k .empty with ho
  -- 0x2ad: compare the count left with 0
  have pA : PathOk e m a [(727, i727)] u := by
    ev_path [hb.live, L.rip, hb.rsp, SP, h.text_of hb.mem, dsp, Ssz.X86_64.ssz_get_generalized_index.cmpMI_step]
    exact h.safe_frame false 40 8 (by decide)
  obtain ⟨trA, qA⟩ := path_piece _ u l_e727 pA
  set ua := runPath [(727, i727)] u with hua
  have cnt := h.local_read u.mem 40 (by decide)
  rw [L.cnt] at cnt
  have fa : ua.rip = pcAt e.link 733 ∧ Cc.e.eval ua.flags = decide (nv (c - k) = 0#64) ∧ ua.mem = u.mem ∧
      ua.regs = u.regs ∧ ua.flags.df = false ∧ ua.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hua, hb.live, L.rip, hb.rsp, SP, cnt, Ssz.X86_64.ssz_get_generalized_index.cmpMI_step,
        ssz_get_generalized_index.e_sub, df_sub, hb.df]
  have hba : Base e m a ua := ⟨fa.2.2.2.2.2, fa.2.2.2.2.1, by rw [fa.2.2.2.1]; exact hb.rsp,
    by rw [fa.2.2.2.1]; exact hb.rbx, by rw [fa.2.2.2.1]; exact hb.r12, by rw [fa.2.2.2.1]; exact hb.r13,
    by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
  have pj := h.jcc_base hba 733 .e 0xcc 6 l_e733 943 (by decide) (by rw [ev_offset]; decide) fa.1
  have ck : c - k < 2 ^ 64 := by rw [← L.cnt]; exact u64_lt _ _
  have hz : decide (nv (c - k) = 0#64) = false := by
    simp only [decide_eq_false_iff_not]; intro c0
    have := (nv_eq_iff (y := 0) (by omega) (by decide)).mp c0; omega
  rw [fa.2.1, hz] at pj
  simp only [Bool.false_eq_true, if_false] at pj
  set ub := {ua with rip := pcAt e.link (733 + 6)} with hub
  have P48 : u.mem.readSize .q (nv (R e - 136 + 48)) = nv (A + k * (nodeRec (D m a) ee).memSize) := by
    rw [h.local_read u.mem 48 (by decide), L.ptr]
  have rbp0 := L.rbp
  have pB' : PathOk e m a pB ub := by
    simp only [pB]
    ev_path [hub, hua, hb.live, L.rip, hb.rsp, SP, dsp, Ssz.X86_64.ssz_get_generalized_index.cmpMI_step, P48,
      h.text_of hb.mem]
    have m1 := h.memOK_storeX hb.mem (R e - 136) (by omega) (by omega) (nv (A + k * (nodeRec (D m a) ee).memSize))
    have m2 := h.memOK_storeX m1 (R e - 136 + 8) (by omega) (by omega) (nv (A + k * (nodeRec (D m a) ee).memSize))
    have m3 := h.memOK_storeX m2 (R e - 136 + 16) (by omega) (by omega) 0#64
    refine ⟨h.safe_frameX false _ 8 (by omega) (by omega), h.safe_frameX true _ 8 (by omega) (by omega),
      h.text_of m1, h.safe_frameX true _ 8 (by omega) (by omega), h.text_of m2,
      h.safe_frameX true _ 8 (by omega) (by omega), ?_⟩
    repeat' apply And.intro
    all_goals exact h.text_of m3
  obtain ⟨trB, qB⟩ := path_piece _ ub l_pB pB'
  set X := A + k * (nodeRec (D m a) ee).memSize with hX
  have hXf : X < 2 ^ 64 := hfit k (by omega)
  set M3 := ((u.mem.writeSize .q (nv (R e - 136)) (nv X)).writeSize .q (nv (R e - 136 + 8)) (nv X)).writeSize .q
    (nv (R e - 136 + 16)) 0#64 with hM3
  set uc := runPath pB ub with huc
  have fc : uc.mem = M3 ∧ uc.rip = pcAt e.link 774 ∧ uc.ms = none ∧ uc.flags.df = false ∧
      uc.regs.get .rsi = nv ((D m a).nodeAddr ee) ∧ uc.regs.get .rdi = nv a.ctx ∧ uc.regs.get .rdx = SP e ∧
      uc.regs.get .rcx = nv a.cursor ∧ uc.regs.get .rsp = SP e ∧ uc.regs.get .rbx = nv a.ctx ∧
      uc.regs.get .r12 = nv a.node ∧ uc.regs.get .r13 = nv a.cursor ∧ uc.regs.get .rbp = u.regs.get .rbp := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pB, huc, hub, hua, hb.live, L.rip, hb.rsp, SP, P48, hb.df, df_sub, rbp0, hb.rbx, hb.r12, hb.r13,
        Ssz.X86_64.ssz_get_generalized_index.cmpMI_step]
    all_goals rfl
  have pc0 : PCall m a ee (elemSlot (D m a) ee A k) o := .elemFixed hbd hes hbk hk
  obtain ⟨cb0, ok0, _, _, hroom0, _⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_walk h.entry pc0
  have olen : o.size ≤ encodedLength m a := by omega
  have r0 := h.rR
  have atc : AtCall e m a uc 774 ee (elemSlot (D m a) ee A k) o (fun _ => False) := by
    refine ⟨⟨fc.2.2.1, fc.2.2.2.1, fc.2.2.2.2.2.2.2.2.1, fc.2.2.2.2.2.2.2.2.2.1, fc.2.2.2.2.2.2.2.2.2.2.1,
      fc.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩, fc.2.1, fc.2.2.2.2.1, fc.2.2.2.2.2.1, fc.2.2.2.2.2.2.1,
      fc.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩ <;> rw [fc.1]
    · exact h.memOK_storeX (h.memOK_storeX (h.memOK_storeX hb.mem _ (by omega) (by omega) _) _ (by omega)
        (by omega) _) _ (by omega) (by omega) _
    · rw [hM3, h.local_other _ 16 32 (by omega) (by omega) (by omega), h.local_other _ 8 32 (by omega) (by omega)
        (by omega)]
      have := h.local_other u.mem 0 32 (by omega) (by omega) (by omega) (nv X)
      rw [Nat.add_zero] at this; rw [this]; exact hb.kind
    · rw [hM3, h.local_other _ 16 72 (by omega) (by omega) (by omega), h.local_other _ 8 72 (by omega) (by omega)
        (by omega)]
      have := h.local_other u.mem 0 72 (by omega) (by omega) (by omega) (nv X)
      rw [Nat.add_zero] at this; rw [this]; exact hb.saved
    · rw [hM3, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
        ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
        ssz_child_level.u64_store_same _ _ (by omega) _, nv_toNat hXf]; rfl
    · rw [hM3, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
        ssz_child_level.u64_store_same _ _ (by omega) _, nv_toNat hXf]; rfl
    · rw [hM3, ssz_child_level.u64_store_same _ _ (by omega) _]; rfl
    · exact outH_of_out <| h.out_frameX (h.out_frameX (h.out_frameX L.out olen _ (by omega) (by omega) _) olen _ (by omega)
        (by omega) _) olen _ (by omega) (by omega) _
  obtain ⟨trD, f, kD, cb, ok, qD, kle, hcb0, hwo, hfx, hwalk, hroom, hlvc, elen, cs⟩ :=
    h.call_run ih (J := 774) (Or.inr (Or.inr (Or.inl rfl))) atc pc0
  have hok : ok = true := hfx hes
  rcases cs with ⟨_, aft⟩ | ⟨hf, _⟩
  swap
  · exact absurd (hok.symm.trans hf) (by decide)
  have hcb : encodeValue (D m a) m ee (elemSlot (D m a) ee A k) = .ok cb := by
    rw [hcb0.1, hok]; rfl
  have hN := h.allValid
  have hne : (D m a).NoEmptyVector := h.dv.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨nee, hnee⟩ := Ssz.Proofs.Reference.MerkleLinks.node_some _ ee hee
  have hre : nodeRec (D m a) ee = nee := Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hnee
  have cbs : cb.size = (nodeRec (D m a) ee).sszSize := by
    have hes' : nee.sszSize ≠ 0 := by rw [← hre]; exact hes
    have pcs := Ssz.Proofs.Reference.CallSite.EncodeChild.child_slot h.entry pc0
    have fs := Ssz.Proofs.Reference.CallSite.EncodeChild.fixed_size hN hne hnee hes' pcs.1.2.1
    rw [hre, ← hcb0.2.2.2]; exact fs
  have kle' : kD ≤ SBF cb.size (lv m a - 1) := by
    refine Nat.le_trans kle ?_
    unfold stepB SBF; rw [elen]
    have : lv (mcall e uc 774).read (cargs e m a ee) ≤ lv m a - 1 := by omega
    have := Nat.mul_le_mul_right cb.size (Nat.mul_le_mul_left 2 this)
    omega
  have hbf := aft.base
  have rbpf : f.regs.get .rbp = nv ((D m a).nodeAddr ee) := by
    rw [aft.saved .rbp (by simp [calleeSaved]), fc.2.2.2.2.2.2.2.2.2.2.2.2, rbp0]
  have l56 : u64At f.mem.read (R e - 136 + 48) = X := by
    rw [aft.locals 48 (by omega), fc.1, hM3, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _, L.ptr]
  have l40 : u64At f.mem.read (R e - 136 + 40) = c - k := by
    rw [aft.locals 40 (by omega), fc.1, hM3, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _, L.cnt]
  have F48 := h.local_read f.mem 48 (by decide)
  rw [l56] at F48
  have F40 := h.local_read f.mem 40 (by decide)
  rw [l40] at F40
  have MS := h.nodeJ_load hbf.mem hee 32 (by decide)
  have pC' : PathOk e m a pC f := by
    simp only [pC]
    ev_path [hbf.live, aft.rip, hbf.rsp, SP, dsp, rbpf, F48, F40, MS, h.text_of hbf.mem,
      Ssz.X86_64.ssz_encode_value.addMR_step, Ssz.X86_64.ssz_encode_value.decM_step, Acc.addMR, Acc.decM]
    exact ⟨h.nodeJ_safe hee 32 (by decide),
      safeAcc_append (h.safe_frame false 48 8 (by decide)) (h.safe_frame true 48 8 (by decide)),
      h.text_of (h.memOK_store hbf.mem 48 (by decide) _),
      safeAcc_append (h.safe_frame false 40 8 (by decide)) (h.safe_frame true 40 8 (by decide))⟩
  obtain ⟨trC, qC⟩ := path_piece _ f l_pC pC'
  set mem := u64At m ((D m a).nodeAddr ee + 32) with hmem
  have memeq : mem = (nodeRec (D m a) ee).memSize := rfl
  have hX1 : X + mem < 2 ^ 64 := by have := hfit (k + 1) (by omega); rw [memeq, hX]; rw [Nat.add_mul] at this; omega
  set MC := (f.mem.writeSize .q (nv (R e - 136 + 48)) (nv (X + mem % 18446744073709551616))).writeSize .q
    (nv (R e - 136 + 40)) (nv (c - k) - 1#64) with hMC
  have F40' : (f.mem.writeSize .q (nv (R e - 136 + 48)) (nv (X + mem % 18446744073709551616))).readSize .q
      (nv (R e - 136 + 40)) = nv (c - k) := by
    rw [h.local_read _ 40 (by decide), h.local_other _ 48 40 (by omega) (by omega) (by omega), l40]
  set uC := runPath pC f with huC
  have fC : uC.mem = MC ∧ uC.rip = pcAt e.link 802 ∧ uC.ms = none ∧ uC.flags.df = false ∧
      uC.regs.get .rsp = SP e ∧ uC.regs.get .rbx = nv a.ctx ∧ uC.regs.get .r12 = nv a.node ∧
      uC.regs.get .r13 = nv a.cursor ∧ uC.regs.get .rbp = nv ((D m a).nodeAddr ee) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pC, huC, hbf.live, aft.rip, hbf.rsp, SP, rbpf, F48, F40, MS, hbf.df, hbf.rbx, hbf.r12, hbf.r13,
        Ssz.X86_64.ssz_encode_value.addMR_step, Ssz.X86_64.ssz_encode_value.decM_step, df_add, df_dec, df_mul, F40']
    all_goals rfl
  have hbC : Base e m a uC := ⟨fC.2.2.1, fC.2.2.2.1, fC.2.2.2.2.1, fC.2.2.2.2.2.1, fC.2.2.2.2.2.2.1,
    fC.2.2.2.2.2.2.2.1, by rw [fC.1]; exact h.memOK_store (h.memOK_store hbf.mem 48 (by decide) _) 40 (by decide) _,
    by rw [fC.1, hMC, h.local_other _ 40 32 (by omega) (by omega) (by omega),
      h.local_other _ 48 32 (by omega) (by omega) (by omega)]; exact hbf.kind,
    by rw [fC.1, hMC, h.local_other _ 40 72 (by omega) (by omega) (by omega),
      h.local_other _ 48 72 (by omega) (by omega) (by omega)]; exact hbf.saved⟩
  have pE := h.jmp_base hbC 802 0xffffffffffffffb3 2 l_e802 727 (by decide) (by rw [ev_offset]; decide) fC.2.1
  have succ : elemPre (D m a) (cw m a) ee A (k + 1) .empty = o ++ cb := by
    rw [h.elemPre_succ]; exact hwalk
  have mm : mem % 18446744073709551616 = mem := Nat.mod_eq_of_lt (by omega)
  refine ⟨_, _, _, cb, ((((((qA.append pj).append qB).append qD).append qC).append pE)), ⟨hbC.rip _, rfl, fC.2.2.2.2.2.2.2.2,
    ?_, ?_, ?_, by omega⟩, succ, by rw [cbs]; omega, ?_⟩
  · change u64At uC.mem.read (R e - 136 + 40) = c - (k + 1)
    rw [fC.1, hMC, h.local_same _ 40 (by omega), BitVec.toNat_sub, nv_toNat (by omega)]
    rw [nv_toNat ck]
    omega
  · change u64At uC.mem.read (R e - 136 + 48) = A + (k + 1) * (nodeRec (D m a) ee).memSize
    rw [fC.1, hMC, h.local_other _ 40 48 (by omega) (by omega) (by omega), h.local_same _ 48 (by omega), mm,
      nv_toNat hX1, memeq, hX, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · change Out m a uC.mem _
    rw [succ, fC.1, hMC]
    exact h.out_frame (h.out_frame (out_of_outH aft.out) (by rw [ByteArray.size_append]; exact hroom) 48 (by omega) _)
      (by rw [ByteArray.size_append]; exact hroom) 40 (by omega) _
  · simp only [List.length_cons, List.length_nil, pB, pC]
    omega

end Setup

end Ssz.X86_64.ssz_encode_value
