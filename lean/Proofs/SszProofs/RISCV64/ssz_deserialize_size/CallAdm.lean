import SszProofs.RISCV64.ssz_deserialize_size.Callee
import SszProofs.RISCV64.LocalCallL

/-! The callee's general admissible entry at a call of `DE_TOP` (`jal` at linked `J`):
stack bound 4224 below the call's `sp`, inside the caller's 4384-byte region. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.Contract.L0 (sharedReads)
open Ssz.RISCV64 (Op localAt routineBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.VL (St)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.CallSite.DecodeTop (topArgs)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem jal_mem1 (rel : Addr) (s : CPU) : ((Op.base (.jal 1 rel)).step s).mem = s.mem := rfl
theorem jal_pc1 (rel : Addr) (s : CPU) : ((Op.base (.jal 1 rel)).step s).pc = s.pc + rel := rfl
theorem jal_reg1 (rel : Addr) (s : CPU) (x : Reg) :
    ((Op.base (.jal 1 rel)).step s).reg x = if x = 0 then 0 else if x = 1 then s.pc + 4#64 else s.reg x := by
  show (s.put 1 (s.pc + 4#64)).reg x = _
  simp only [reg_put]

/-- A call instruction. -/
def jalOp (rel : Addr) : Op := .base (.jal 1 rel)

theorem jal_reg' (rel : Addr) (s : CPU) {x : Reg} (h0 : x ≠ 0) (h1 : x ≠ 1) : ((jalOp rel).step s).reg x = s.reg x := by
  show ((Op.base (.jal 1 rel)).step s).reg x = _
  rw [jal_reg1, if_neg h0, if_neg h1]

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
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (C : CallFacts e m a P)
include g C

theorem nd_lt : ndP a P + 72 ≤ 2 ^ 64 := by
  have tF := desc_facts g.ent
  have V := pubv g
  have : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by have := tF.2.2.2.2.1; omega
  unfold ndP; rw [← V.2.1, ← V.2.2.1]; have := tF.2.1; have := tF.2.2.2.2.2.1; omega

theorem nodeAddr_eq : (descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root = ndP a P := by
  have V := pubv g
  unfold Descriptor.nodeAddr ndP; simp only [descriptorAt, nodeStride]; rw [← V.2.1, ← V.2.2.1]; rfl

/-- What the callee may read is readable, writable, an image byte or a byte of the
call's slot and cursor. -/
theorem cread {x : List (Addr × Addr)} (hx : XN P x) {p : Crypto.Baseline.Address}
    (hS : Ssz.Proofs.Reference.Frame.DescSame (descriptorAt m a.type) (descriptorAt (mcOf base e a P x) a.type))
    (h : sharedReads (mcOf base e a P x) (a.scratch + 96) a.type p ∨ Within (slN P) 32 p ∨ Within (slN P + 32) 16 p ∨
      Within (startOf m a) (countOf m a) p) :
    readable m a p ∨ writable m a p ∨ Machine.image e p ∨ Within (slN P) 48 p := by
  have sF := C.sF; have sbig := C.big
  unfold scr at sF sbig
  rcases h with ((h | h | h | h) | h | h | h)
  · left; left; unfold descriptorBytes at h ⊢; rw [hS.size] at h; exact h
  · right; left; exact scr_w g C (within_sub (by omega) (by unfold scratchSize; omega) h)
  · right; left
    rw [show ctxSha (mcOf base e a P x) (a.scratch + 96) = a.scratch + 8 by
      unfold ctxSha; rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega]; exact w_sha C hx] at h
    exact scr_w g C (within_sub (by omega) (by unfold scratchSize; omega) h)
  · right; right; left
    rw [show ctxZero (mcOf base e a P x) (a.scratch + 96) = (zv base).toNat by
      unfold ctxZero; rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega]; exact w_zero C hx] at h
    exact zt_image g h
  · right; right; right; exact within_sub (by omega) (by omega) h
  · right; right; right; exact within_sub (by omega) (by omega) h
  · left; right; right; left; exact h

/-- The callee's admissible entry, for every Sail state that agrees with the CPU after the `jal`. -/
theorem callee_adm {x : List (Addr × Addr)} (hx : XN P x) (CF : CalleeFacts m a P (mcOf base e a P x))
    (hS : Ssz.Proofs.Reference.Frame.DescSame (descriptorAt m a.type) (descriptorAt (mcOf base e a P x) a.type))
    {J : Nat} {rel : Addr} (hJ : J + 4 ≤ imageSpan) (hJ2 : J % 2 = 0) (hrel : ofN J + rel = ofN 0x1540) {s : CPU}
    (hpc : s.pc = base + ofN J) (auth : Ssz.RISCV64.Bytes.Auth e.cpu.mem s.mem)
    (hmem : ∀ p, s.mem.read8 p = mcOf base e a P x p)
    (hsp : s.reg 2 = spc P) (h10 : s.reg 10 = ofN (a.scratch + 96)) (h11 : s.reg 11 = ofN (ndP a P))
    (h12 : s.reg 12 = spc P) (h13 : s.reg 13 = spc P + 0x20)
    (sail : Crypto.RISCV64.SailPort.Machine)
    (board : Crypto.RISCV64.SailPort.ScalarBoard sail) (view : Crypto.RISCV64.SailPort.StateAgrees sail ((jalOp rel).step s)) :
    MachineL.Admissible Image.ssz_decode_value (ssz_decode_value.args (calleeA m a P)) cBound
      (Ssz.Contract.DecodeValue.readable (mcOf base e a P x) (calleeA m a P))
      (Ssz.Contract.DecodeValue.writable (mcOf base e a P x) (calleeA m a P)) ⟨sail, (jalOp rel).step s, base⟩
      (mcOf base e a P x) := by
  have hb := g.base
  have adm := g.adm
  have placed : Placed base e.cpu.mem := hb ▸ adm.placed
  have sl := slN_eq g C
  have big := spBig C
  have spA := C.spA
  have sF := C.sF
  have sbig := C.big
  unfold scr at sF sbig
  have hspc : (spc P).toNat = P.sp.toNat - 160 := by unfold spc; bv_omega
  have cstk : ∀ q, Machine.stack cBound ⟨sail, (jalOp rel).step s, base⟩ q →
      Machine.stack bound e q ∧ ¬Within (slN P) 48 q := by
    intro q hq
    unfold Machine.stack cBound at hq
    simp only at hq
    rw [jal_reg' rel s (by decide) (by decide), hsp] at hq
    refine ⟨?_, ?_⟩
    · rw [stk_iff g C]; unfold spc at hq; generalize P.sp = sp at *; bv_omega
    · unfold Within; rw [sl]; unfold spc at hq; generalize P.sp = sp at *; bv_omega
  have himg : ∀ p, Machine.image ⟨sail, (jalOp rel).step s, base⟩ p ↔ Machine.image e p := by
    intro p; unfold Machine.image; rw [hb]
  have mem : ∀ p, ((jalOp rel).step s).mem.read8 p = mcOf base e a P x p := by
    intro p; rw [show ((jalOp rel).step s).mem = s.mem from jal_mem1 rel s]; exact hmem p
  have sw : ∀ p, Within (slN P + 32) 16 p → Within (slN P) 48 p := fun p h => by unfold Within at *; omega
  have rd : ∀ p, Ssz.Contract.DecodeValue.readable (mcOf base e a P x) (calleeA m a P) p →
      readable m a p ∨ writable m a p ∨ Machine.image e p ∨ Within (slN P) 48 p :=
    fun p h => cread g C hx hS (CF.reads p h)
  refine ⟨board, view, ?_, ?_, mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Placed base ((jalOp rel).step s).mem
    rw [show ((jalOp rel).step s).mem = s.mem from jal_mem1 rel s]
    refine LocalCallL.placed_of placed auth fun k hk => ?_
    rw [hmem, adm.memory]
    have hi : Machine.image e (base + ofN k) := by
      unfold Machine.image; rw [hb, Ssz.RISCV64.Bytes.offset_toNat base (by have := placed.window.2; omega)]; exact hk
    refine mc_eq g C hx _ (fun hs => (adm.stackApart _ hs).1 hi) (fun hc => adm.dataApart _ ?_ hi)
    exact show writable m a _ from scr_w g C (by unfold Within scratchSize; omega)
  · show ((jalOp rel).step s).mem.canRead base imageSpan = true
    rw [show ((jalOp rel).step s).mem = s.mem from jal_mem1 rel s]; exact auth.read _ _ (hb ▸ adm.imageRead)
  · show ((jalOp rel).step s).pc = routineBase base Image.ssz_decode_value
    rw [show ((jalOp rel).step s).pc = s.pc + rel from jal_pc1 rel s, hpc, BitVec.add_assoc, hrel]
    rfl
  · have r12 : ((jalOp rel).step s).reg 12 = ofN (slN P) := by
      rw [jal_reg' rel s (by decide) (by decide), h12]
      apply BitVec.eq_of_toNat_eq; rw [toNat_of (by unfold slN; exact BitVec.isLt _)]; unfold slN spc; bv_omega
    have r13 : ((jalOp rel).step s).reg 13 = ofN (slN P + 32) := by
      rw [jal_reg' rel s (by decide) (by decide), h13]
      apply BitVec.eq_of_toNat_eq; rw [toNat_of (by rw [sl]; omega)]; rw [sl]; unfold spc; bv_omega
    have r11 : ((jalOp rel).step s).reg 11 =
        ofN ((descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root) := by
      rw [jal_reg' rel s (by decide) (by decide), nodeAddr_eq g C]; exact h11
    exact argRegs4 (by rw [jal_reg' rel s (by decide) (by decide)]; exact h10) r11 r12 r13
  · intro y hy
    have := nd_lt g C
    simp only [ssz_decode_value.args, calleeA, topArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [nodeAddr_eq g C] at hy
    rcases hy with h | h | h | h <;> rw [h] <;> (try rw [sl]) <;> omega
  · show (((jalOp rel).step s).reg 2).toNat % 16 = 0
    rw [jal_reg' rel s (by decide) (by decide), hsp, hspc]; omega
  · show 0x80000000 + cBound ≤ (((jalOp rel).step s).reg 2).toNat ∧ (((jalOp rel).step s).reg 2).toNat ≤ 0x100000000
    rw [jal_reg' rel s (by decide) (by decide), hsp, hspc]; unfold cBound
    have := C.spR; unfold bound at this; omega
  · show (((jalOp rel).step s).reg 1).toNat % 2 = 0
    have h4 : (s.pc + 4#64).toNat = base.toNat + (J + 4) := by
      rw [hpc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
      exact Ssz.RISCV64.Ops.addr_toNat placed hJ
    rw [show ((jalOp rel).step s).reg 1 = _ from jal_reg1 rel s 1, if_neg (by decide), if_pos rfl, h4]
    have := placed.aligned
    omega
  · intro q hq
    obtain ⟨hs, hl⟩ := cstk q hq
    have A := adm.stackApart q hs
    refine ⟨by rw [himg]; exact A.1, fun hr => ?_, fun hw => ?_⟩
    · rcases rd q hr with h | h | h | h
      · exact A.2.1 h
      · exact A.2.2 h
      · exact A.1 h
      · exact hl h
    · exact hl (sw q (CF.writes q hw))
  · intro p hw
    rw [himg]
    exact (loc_apart g C (sw p (CF.writes p hw))).1
  · intro q hq
    obtain ⟨hs, -⟩ := cstk q hq
    obtain ⟨r, w⟩ := adm.stackPerm q hs
    show ((jalOp rel).step s).mem.canRead q 1 = true ∧ ((jalOp rel).step s).mem.canWrite q 1 = true
    rw [show ((jalOp rel).step s).mem = s.mem from jal_mem1 rel s]
    exact ⟨auth.read _ _ r, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact w⟩
  · intro p hr
    show ((jalOp rel).step s).mem.canRead p 1 = true
    rw [show ((jalOp rel).step s).mem = s.mem from jal_mem1 rel s]
    apply auth.read
    rcases rd p hr with h | h | h | h
    · exact adm.readPerm p h
    · exact (adm.writePerm p h).1
    · unfold Machine.image at h; rw [hb] at h
      have := Ssz.RISCV64.Mem.canRead_byte _ base imageSpan (hb ▸ adm.imageRead) _ h
      rwa [show base + ofN (p - base).toNat = p by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega] at this
    · exact (adm.stackPerm p (loc_stack g C h)).1
  · intro p hw
    show ((jalOp rel).step s).mem.canRead p 1 = true ∧ ((jalOp rel).step s).mem.canWrite p 1 = true
    rw [show ((jalOp rel).step s).mem = s.mem from jal_mem1 rel s]
    obtain ⟨r, w⟩ := adm.stackPerm p (loc_stack g C (sw p (CF.writes p hw)))
    exact ⟨auth.read _ _ r, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact w⟩

end

end Ssz.RISCV64.ssz_deserialize_size
