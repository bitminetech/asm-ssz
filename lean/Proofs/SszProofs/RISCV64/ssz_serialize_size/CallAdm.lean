import SszProofs.RISCV64.ssz_serialize_size.Callee
import SszProofs.RISCV64.LocalCallL

/-! The callee's general admissible entry at the call (`jal` at linked 0x1412): stack bound
1728 below the call's `sp`, inside the caller's 1872-byte region. -/

namespace Ssz.RISCV64.ssz_serialize_size

open Crypto.RISCV64
open Ssz.Contract.SerializeSize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (Op localAt routineBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.VL (St)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.CallSite.EncodeTop (encArgs)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- The call instruction. -/
def jalOp : Op := .base (.jal 1 0xfffffffffffffbfe)

theorem jal_mem1 (rel : Addr) (s : CPU) : ((Op.base (.jal 1 rel)).step s).mem = s.mem := rfl
theorem jal_pc1 (rel : Addr) (s : CPU) : ((Op.base (.jal 1 rel)).step s).pc = s.pc + rel := rfl
theorem jal_reg1 (rel : Addr) (s : CPU) (x : Reg) :
    ((Op.base (.jal 1 rel)).step s).reg x = if x = 0 then 0 else if x = 1 then s.pc + 4#64 else s.reg x := by
  show (s.put 1 (s.pc + 4#64)).reg x = _
  simp only [reg_put]
theorem jal_mem (s : CPU) : (jalOp.step s).mem = s.mem := jal_mem1 _ s
theorem jal_pc (s : CPU) : (jalOp.step s).pc = s.pc + 0xfffffffffffffbfe := jal_pc1 _ s
theorem jal_reg (s : CPU) (x : Reg) :
    (jalOp.step s).reg x = if x = 0 then 0 else if x = 1 then s.pc + 4#64 else s.reg x := jal_reg1 _ s x
theorem jal_reg' (s : CPU) {x : Reg} (h0 : x ≠ 0) (h1 : x ≠ 1) : (jalOp.step s).reg x = s.reg x := by
  rw [jal_reg, if_neg h0, if_neg h1]

theorem argRegs4 {t : CPU} {x0 x1 x2 x3 : Nat} (h0 : t.reg 10 = ofN x0) (h1 : t.reg 11 = ofN x1)
    (h2 : t.reg 12 = ofN x2) (h3 : t.reg 13 = ofN x3) :
    ∀ i (h : i < [x0, x1, x2, x3].length), t.reg (BitVec.ofNat 5 (10 + i)) = ofN [x0, x1, x2, x3][i] := by
  intro i h
  simp only [List.length_cons, List.length_nil] at h
  match i, h with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
include g W

theorem nd_lt : ndP a P + 72 ≤ 2 ^ 64 := by
  have tF := desc_facts g.ent
  have V := pubv g
  have : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by have := tF.2.2.2.2.1; omega
  unfold ndP; rw [← V.2.1, ← V.2.2.1]; have := tF.2.1; have := tF.2.2.2.2.2.1; omega

theorem nodeAddr_eq : (descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root = ndP a P := by
  have V := pubv g
  unfold Descriptor.nodeAddr ndP; simp only [descriptorAt, nodeStride]; rw [← V.2.1, ← V.2.2.1]; rfl

/-- The callee's admissible entry, for every Sail state that agrees with the CPU after the `jal`. -/
theorem callee_adm (hp : P.nScr ≤ P.scr) {s : CPU}
    (stJ : St Tr base e.cpu 0x1412 (WL base e a P) (viewJ a P) s) (sail : Crypto.RISCV64.SailPort.Machine)
    (board : Crypto.RISCV64.SailPort.ScalarBoard sail) (view : Crypto.RISCV64.SailPort.StateAgrees sail (jalOp.step s)) :
    MachineL.Admissible Image.ssz_encode_value (ssz_encode_value.args (calleeA m a P)) ssz_encode_value.bound
      (Ssz.Contract.EncodeValue.readable (mcOf base e a P) (calleeA m a P))
      (Ssz.Contract.EncodeValue.writable (mcOf base e a P) (calleeA m a P)) ⟨sail, jalOp.step s, base⟩
      (mcOf base e a P) := by
  have hb := g.base
  have adm := g.adm
  have C := W.C
  obtain ⟨bytes, ok, CF⟩ := callee g W hp
  have placed : Placed base e.cpu.mem := hb ▸ adm.placed
  have auth := stJ.auth
  have hsp : s.reg 2 = spc P := stJ.known 2 _ rfl
  have hpc : s.pc = base + ofN 0x1412 := stJ.pc
  have sl := slN_eq g W
  have big := spBig W
  have spA := C.spA
  have sF := C.sF
  have sbig := C.big
  unfold scr at sF sbig
  have hspc : (spc P).toNat = P.sp.toNat - 144 := by unfold spc; bv_omega
  -- the callee's stack region lies in the caller's
  have cstk : ∀ q, Machine.stack ssz_encode_value.bound ⟨sail, jalOp.step s, base⟩ q →
      Machine.stack bound e q ∧ ¬Within (slN P) 48 q := by
    intro q hq
    unfold Machine.stack ssz_encode_value.bound at hq
    simp only at hq
    rw [jal_reg' s (by decide) (by decide), hsp] at hq
    refine ⟨?_, ?_⟩
    · rw [stk_iff g W]; unfold spc at hq; generalize P.sp = sp at *; bv_omega
    · unfold Within; rw [sl]; unfold spc at hq; generalize P.sp = sp at *; bv_omega
  have himg : ∀ p, Machine.image ⟨sail, jalOp.step s, base⟩ p ↔ Machine.image e p := by
    intro p; unfold Machine.image; rw [hb]
  have mem : ∀ p, (jalOp.step s).mem.read8 p = mcOf base e a P p := by
    intro p; rw [jal_mem, stJ.mem]; rfl
  have sw : ∀ p, Within (slN P + 32) 8 p → Within (slN P) 48 p := fun p h => by unfold Within at *; omega
  refine ⟨board, view, ?_, ?_, mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- placement after the stores
    show Placed base (jalOp.step s).mem
    rw [jal_mem]
    refine LocalCallL.placed_of placed auth fun k hk => ?_
    rw [show s.mem.read8 _ = mcOf base e a P _ from by rw [stJ.mem]; rfl, adm.memory]
    have hi : Machine.image e (base + ofN k) := by
      unfold Machine.image; rw [hb, Ssz.RISCV64.Bytes.offset_toNat base (by have := placed.window.2; omega)]; exact hk
    refine mc_eq g W _ (fun hs => (adm.stackApart _ hs).1 hi) (fun hc => adm.dataApart _ ?_ hi)
    exact show writable m a _ from scr_w g W (by unfold Within scratchSize; omega)
  · show (jalOp.step s).mem.canRead base imageSpan = true
    rw [jal_mem]; exact auth.read _ _ (hb ▸ adm.imageRead)
  · show (jalOp.step s).pc = routineBase base Image.ssz_encode_value
    rw [jal_pc, hpc, BitVec.add_assoc]
    unfold routineBase; rw [show Image.ssz_encode_value.offset = 0x1010 from rfl]
    congr 1
  · have r10 : (jalOp.step s).reg 10 = ofN (a.scratch + scrCtx) := by
      rw [jal_reg' s (by decide) (by decide)]; exact stJ.known 10 _ rfl
    have r11 : (jalOp.step s).reg 11 = ofN ((descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root) := by
      rw [jal_reg' s (by decide) (by decide), nodeAddr_eq g W]; exact stJ.known 11 _ rfl
    have r12 : (jalOp.step s).reg 12 = ofN (slN P) := by
      rw [jal_reg' s (by decide) (by decide), stJ.known 12 _ rfl]
      apply BitVec.eq_of_toNat_eq; rw [toNat_of (by unfold slN; exact BitVec.isLt _)]; unfold slN spc; bv_omega
    have r13 : (jalOp.step s).reg 13 = ofN (slN P + 32) := by
      rw [jal_reg' s (by decide) (by decide), stJ.known 13 _ rfl]
      apply BitVec.eq_of_toNat_eq; rw [toNat_of (by rw [sl]; omega)]; rw [sl]; unfold spc; bv_omega
    exact argRegs4 r10 r11 r12 r13
  · intro x hx
    have := nd_lt g W
    simp only [ssz_encode_value.args, calleeA, encArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [nodeAddr_eq g W] at hx
    unfold scrCtx at hx
    rcases hx with h | h | h | h <;> rw [h] <;> omega
  · show ((jalOp.step s).reg 2).toNat % 16 = 0
    rw [jal_reg' s (by decide) (by decide), hsp, hspc]; omega
  · show 0x80000000 + ssz_encode_value.bound ≤ ((jalOp.step s).reg 2).toNat ∧ ((jalOp.step s).reg 2).toNat ≤ 0x100000000
    rw [jal_reg' s (by decide) (by decide), hsp, hspc]; unfold ssz_encode_value.bound
    have := C.spR; unfold bound at this; omega
  · show ((jalOp.step s).reg 1).toNat % 2 = 0
    have h4 : (s.pc + 4#64).toNat = base.toNat + 0x1416 := by
      rw [hpc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
      exact Ssz.RISCV64.Ops.addr_toNat placed (N := 0x1412 + 4) (by have := span_ge; omega)
    rw [jal_reg, if_neg (by decide), if_pos rfl, h4]
    have := placed.aligned; omega
  · intro q hq
    obtain ⟨hs, hl⟩ := cstk q hq
    have A := adm.stackApart q hs
    refine ⟨by rw [himg]; exact A.1, fun hr => ?_, fun hw => ?_⟩
    · rcases CF.reads q hr with h | h | h | h | h | h
      · exact A.2.1 (Or.inl h)
      · exact A.2.1 (Or.inr (Or.inl h))
      · exact A.2.2 (scr_w g W (within_sub g W (by unfold scrSha; omega)
          (by unfold scrSha scratchSize; omega) h))
      · exact A.1 (zt_image g (by rw [← show ctxZero (mcOf base e a P) (a.scratch + scrCtx) = (zv base).toNat from by
          unfold ctxZero scrCtx; rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega]; exact w_zero W]; exact h))
      · exact hl (within_sub g W (by omega) (by omega) h)
      · exact hl (within_sub g W (by omega) (by omega) h)
    · exact hl (sw q (CF.writes q hw))
  · intro p hw
    rw [himg]
    exact (loc_apart g W (sw p (CF.writes p hw))).1
  · intro q hq
    obtain ⟨hs, -⟩ := cstk q hq
    obtain ⟨r, w⟩ := adm.stackPerm q hs
    show (jalOp.step s).mem.canRead q 1 = true ∧ (jalOp.step s).mem.canWrite q 1 = true
    rw [jal_mem]
    exact ⟨auth.read _ _ r, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact w⟩
  · intro p hr
    show (jalOp.step s).mem.canRead p 1 = true
    rw [jal_mem]
    apply auth.read
    rcases CF.reads p hr with h | h | h | h | h | h
    · exact adm.readPerm p (Or.inl h)
    · exact adm.readPerm p (Or.inr (Or.inl h))
    · exact (adm.writePerm p (scr_w g W (within_sub g W (by unfold scrSha; omega)
          (by unfold scrSha scratchSize; omega) h))).1
    · have hz : Within (zv base).toNat 2080 p := by
        rw [← show ctxZero (mcOf base e a P) (a.scratch + scrCtx) = (zv base).toNat from by
          unfold ctxZero scrCtx; rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega]; exact w_zero W]; exact h
      have hi := zt_image g hz
      unfold Machine.image at hi; rw [hb] at hi
      have := Ssz.RISCV64.Mem.canRead_byte _ base imageSpan (hb ▸ adm.imageRead) _ hi
      rwa [show base + ofN (p - base).toNat = p by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega] at this
    · exact (adm.stackPerm p (loc_stack g W (within_sub g W (by omega) (by omega) h))).1
    · exact (adm.stackPerm p (loc_stack g W (within_sub g W (by omega) (by omega) h))).1
  · intro p hw
    show (jalOp.step s).mem.canRead p 1 = true ∧ (jalOp.step s).mem.canWrite p 1 = true
    rw [jal_mem]
    obtain ⟨r, w⟩ := adm.stackPerm p (loc_stack g W (sw p (CF.writes p hw)))
    exact ⟨auth.read _ _ r, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact w⟩

end

end Ssz.RISCV64.ssz_serialize_size
