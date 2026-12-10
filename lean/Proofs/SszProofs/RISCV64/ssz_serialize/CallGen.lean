import SszProofs.RISCV64.ssz_serialize.CallAdm

/-! The callee's admissible entry at either call of `ssz_serialize` (`jal` at linked 0x14e2
and 0x1514): the state before the `jal` (`AtJal`) and the callee's footprint in the caller's
terms (`CalleeFoot`), for any call memory `mc`. -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (Op localAt routineBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.CallSite.EncodeTop (encArgs)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- A call instruction with offset `rel`. -/
def jalR (rel : Addr) : Op := .base (.jal 1 rel)

theorem jalR_pc (rel : Addr) (s : CPU) : ((jalR rel).step s).pc = s.pc + rel := jal_pc1 rel s
theorem jalR_mem (rel : Addr) (s : CPU) : ((jalR rel).step s).mem = s.mem := jal_mem1 rel s
theorem jalR_reg (rel : Addr) (s : CPU) (x : Reg) :
    ((jalR rel).step s).reg x = if x = 0 then 0 else if x = 1 then s.pc + 4#64 else s.reg x := jal_reg1 rel s x
theorem jalR_reg' (rel : Addr) (s : CPU) {x : Reg} (h0 : x ≠ 0) (h1 : x ≠ 1) : ((jalR rel).step s).reg x = s.reg x := by
  rw [jalR_reg, if_neg h0, if_neg h1]

/-- The callee's footprint in the caller's terms. -/
structure CalleeFoot (base : Addr) (m : Bytes) (a : Args) (P : Pub) (mc : Bytes) : Prop where
  entry : Ssz.Contract.EncodeValue.entry mc (calleeA m a P)
  reads : ∀ p, Ssz.Contract.EncodeValue.readable mc (calleeA m a P) p →
    descriptorBytes m a.type p ∨ valueBytes m a.type a.value p ∨ Within (a.scratch + scrSha) 152 p ∨
      Within (zv base).toNat 2080 p ∨ Within (slN P) 32 p ∨ Within (slN P + 32) 16 p
  writes : ∀ p, Ssz.Contract.EncodeValue.writable mc (calleeA m a P) p →
    Within (slN P + 32) 8 p ∨ Within a.serialized (outSize m a) p

/-- The state before a `jal` at linked offset `N`, with call memory `mc`. -/
structure AtJal (base : Addr) (e : Env) (m : Bytes) (a : Args) (P : Pub) (mc : Bytes) (N : Nat) (s : CPU) : Prop where
  auth : Auth e.cpu.mem s.mem
  mem : ∀ p, s.mem.read8 p = mc p
  pc : s.pc = base + ofN N
  r2 : s.reg 2 = spc P
  r10 : s.reg 10 = ofN (a.scratch + 96)
  r11 : s.reg 11 = ofN (ndP a P)
  r12 : s.reg 12 = spc P
  r13 : s.reg 13 = spc P + 0x20
  img : ∀ p, Machine.image e p → mc p = m p

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
include g W

/-- The callee's admissible entry, for every Sail state that agrees with the CPU after the `jal`. -/
theorem callee_admG {mc : Bytes} {N : Nat} {rel : Addr} {s : CPU} (hN : N + 4 ≤ 0x15c0) (even : N % 2 = 0)
    (hrel : ofN N + rel = ofN 0x1010) (F : CalleeFoot base m a P mc) (J : AtJal base e m a P mc N s)
    (sail : Crypto.RISCV64.SailPort.Machine)
    (board : Crypto.RISCV64.SailPort.ScalarBoard sail) (view : Crypto.RISCV64.SailPort.StateAgrees sail ((jalR rel).step s)) :
    MachineL.Admissible Image.ssz_encode_value (ssz_encode_value.args (calleeA m a P)) ssz_encode_value.bound
      (Ssz.Contract.EncodeValue.readable mc (calleeA m a P))
      (Ssz.Contract.EncodeValue.writable mc (calleeA m a P)) ⟨sail, (jalR rel).step s, base⟩ mc := by
  have hb := g.base
  have adm := g.adm
  have C := W.C
  have placed : Placed base e.cpu.mem := hb ▸ adm.placed
  have auth := J.auth
  have hsp : s.reg 2 = spc P := J.r2
  have hpc : s.pc = base + ofN N := J.pc
  have sl := slN_eq g W
  have big := spBig W
  have spA := C.spA
  have sF := C.sF
  have sbig := C.big
  unfold scr at sF sbig
  have hspc : (spc P).toNat = P.sp.toNat - 144 := by unfold spc; bv_omega
  have jm : ((jalR rel).step s).mem = s.mem := jalR_mem _ s
  -- the callee's stack region lies in the caller's
  have cstk : ∀ q, Machine.stack ssz_encode_value.bound ⟨sail, (jalR rel).step s, base⟩ q →
      Machine.stack bound e q ∧ ¬Within (slN P) 48 q := by
    intro q hq
    unfold Machine.stack ssz_encode_value.bound at hq
    simp only at hq
    rw [jalR_reg' rel s (by decide) (by decide), hsp] at hq
    refine ⟨?_, ?_⟩
    · rw [stk_iff g W]; unfold spc at hq; generalize P.sp = sp at *; bv_omega
    · unfold Within; rw [sl]; unfold spc at hq; generalize P.sp = sp at *; bv_omega
  have himg : ∀ p, Machine.image ⟨sail, (jalR rel).step s, base⟩ p ↔ Machine.image e p := by
    intro p; unfold Machine.image; rw [hb]
  have mem : ∀ p, ((jalR rel).step s).mem.read8 p = mc p := by
    intro p; rw [jm, J.mem]
  have sw : ∀ p, Within (slN P + 32) 8 p → Within (slN P) 48 p := fun p h => by unfold Within at *; omega
  refine ⟨board, view, ?_, ?_, mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- placement after the stores
    show Placed base ((jalR rel).step s).mem
    rw [jm]
    refine LocalCallL.placed_of placed auth fun k hk => ?_
    have hi : Machine.image e (base + ofN k) := by
      unfold Machine.image; rw [hb, Ssz.RISCV64.Bytes.offset_toNat base (by have := placed.window.2; omega)]; exact hk
    rw [J.mem, J.img _ hi, adm.memory]
  · show ((jalR rel).step s).mem.canRead base imageSpan = true
    rw [jm]; exact auth.read _ _ (hb ▸ adm.imageRead)
  · show ((jalR rel).step s).pc = routineBase base Image.ssz_encode_value
    rw [jalR_pc, hpc, BitVec.add_assoc, hrel]
    unfold routineBase; rw [show Image.ssz_encode_value.offset = 0x1010 from rfl]
  · have r10 : ((jalR rel).step s).reg 10 = ofN (a.scratch + scrCtx) := by
      rw [jalR_reg' rel s (by decide) (by decide)]; exact J.r10
    have r11 : ((jalR rel).step s).reg 11 = ofN ((descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root) := by
      rw [jalR_reg' rel s (by decide) (by decide), nodeAddr_eq g W]; exact J.r11
    have r12 : ((jalR rel).step s).reg 12 = ofN (slN P) := by
      rw [jalR_reg' rel s (by decide) (by decide), J.r12]
      apply BitVec.eq_of_toNat_eq; rw [toNat_of (by unfold slN; exact BitVec.isLt _)]; unfold slN spc; bv_omega
    have r13 : ((jalR rel).step s).reg 13 = ofN (slN P + 32) := by
      rw [jalR_reg' rel s (by decide) (by decide), J.r13]
      apply BitVec.eq_of_toNat_eq; rw [toNat_of (by rw [sl]; omega)]; rw [sl]; unfold spc; bv_omega
    exact argRegs4 r10 r11 r12 r13
  · intro x hx
    have := nd_lt g W
    simp only [ssz_encode_value.args, calleeA, encArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [nodeAddr_eq g W] at hx
    unfold scrCtx at hx
    rcases hx with h | h | h | h <;> rw [h] <;> omega
  · show (((jalR rel).step s).reg 2).toNat % 16 = 0
    rw [jalR_reg' rel s (by decide) (by decide), hsp, hspc]; omega
  · show 0x80000000 + ssz_encode_value.bound ≤ (((jalR rel).step s).reg 2).toNat ∧
      (((jalR rel).step s).reg 2).toNat ≤ 0x100000000
    rw [jalR_reg' rel s (by decide) (by decide), hsp, hspc]; unfold ssz_encode_value.bound
    have := C.spR; unfold bound at this; omega
  · show (((jalR rel).step s).reg 1).toNat % 2 = 0
    have h4 : (s.pc + 4#64).toNat = base.toNat + (N + 4) := by
      rw [hpc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
      exact Ssz.RISCV64.Ops.addr_toNat placed (N := N + 4) (by have := span_ge; omega)
    rw [jalR_reg, if_neg (by decide), if_pos rfl, h4]
    have := placed.aligned
    omega
  · intro q hq
    obtain ⟨hs, hl⟩ := cstk q hq
    have A := adm.stackApart q hs
    refine ⟨by rw [himg]; exact A.1, fun hr => ?_, fun hw => ?_⟩
    · rcases F.reads q hr with h | h | h | h | h | h
      · exact A.2.1 (Or.inl h)
      · exact A.2.1 (Or.inr (Or.inl h))
      · exact A.2.2 (scr_w g W (within_sub g W (by unfold scrSha; omega)
          (by unfold scrSha scratchSize; omega) h))
      · exact A.1 (zt_image g h)
      · exact hl (within_sub g W (by omega) (by omega) h)
      · exact hl (within_sub g W (by omega) (by omega) h)
    · rcases F.writes q hw with h | h
      · exact hl (sw q h)
      · exact A.2.2 (Or.inl h)
  · intro p hw
    rw [himg]
    rcases F.writes p hw with h | h
    · exact (loc_apart g W (sw p h)).1
    · exact adm.dataApart p (Or.inl h)
  · intro q hq
    obtain ⟨hs, -⟩ := cstk q hq
    obtain ⟨r, w⟩ := adm.stackPerm q hs
    show ((jalR rel).step s).mem.canRead q 1 = true ∧ ((jalR rel).step s).mem.canWrite q 1 = true
    rw [jm]
    exact ⟨auth.read _ _ r, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact w⟩
  · intro p hr
    show ((jalR rel).step s).mem.canRead p 1 = true
    rw [jm]
    apply auth.read
    rcases F.reads p hr with h | h | h | h | h | h
    · exact adm.readPerm p (Or.inl h)
    · exact adm.readPerm p (Or.inr (Or.inl h))
    · exact (adm.writePerm p (scr_w g W (within_sub g W (by unfold scrSha; omega)
          (by unfold scrSha scratchSize; omega) h))).1
    · have hi := zt_image g h
      unfold Machine.image at hi; rw [hb] at hi
      have := Ssz.RISCV64.Mem.canRead_byte _ base imageSpan (hb ▸ adm.imageRead) _ hi
      rwa [show base + ofN (p - base).toNat = p by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega] at this
    · exact (adm.stackPerm p (loc_stack g W (within_sub g W (by omega) (by omega) h))).1
    · exact (adm.stackPerm p (loc_stack g W (within_sub g W (by omega) (by omega) h))).1
  · intro p hw
    show ((jalR rel).step s).mem.canRead p 1 = true ∧ ((jalR rel).step s).mem.canWrite p 1 = true
    rw [jm]
    rcases F.writes p hw with h | h
    · obtain ⟨r, w⟩ := adm.stackPerm p (loc_stack g W (sw p h))
      exact ⟨auth.read _ _ r, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact w⟩
    · obtain ⟨r, w⟩ := adm.writePerm p (Or.inl h)
      exact ⟨auth.read _ _ r, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact w⟩

end

end Ssz.RISCV64.ssz_serialize
