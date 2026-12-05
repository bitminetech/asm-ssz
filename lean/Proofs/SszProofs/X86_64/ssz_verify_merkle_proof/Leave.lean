import SszProofs.X86_64.ssz_verify_merkle_proof.Loop

/-! The common end of every path of `ssz_verify_merkle_proof`: LEAVE at offset 386
and `ret` at offset 403, from any state whose ENTER slots and return slot are as
ENTER left them. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.VerifyMerkleProof Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The accesses of LEAVE: six pops above the locals. -/
def leaveAcc (sp : Val) : List DataAccess :=
  [⟨false, sp + 0x88, 8⟩, ⟨false, sp + 0x88 + 8, 8⟩, ⟨false, sp + 0x88 + 16, 8⟩, ⟨false, sp + 0x88 + 24, 8⟩,
   ⟨false, sp + 0x88 + 32, 8⟩, ⟨false, sp + 0x88 + 40, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- `SP + 0x88 + c` as a natural-number address. -/
theorem slot_addr (c : Nat) (hc : c ≤ 48) :
    SP (e := e) + 0x88 + BitVec.ofNat 64 c = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 48 + c) := by
  have room := h.room
  rw [show (0x88 : Val) = BitVec.ofNat 64 136 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

/-- The return address and the saved registers are read from ENTER's bytes. -/
def Saved (e : Env) (M : Mem) : Prop :=
  ∀ p : Val, (e.cpu.regs.get .rsp).toNat - 48 ≤ p.toNat → p.toNat < (e.cpu.regs.get .rsp).toNat + 8 →
    M.read p = (pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu).read p

omit h in
theorem saved_of_keep {M : Mem} (hk : Keep e M) : Saved e M := fun p lo hi => hk p (by omega)

theorem leave_tail (Z : Cpu) (lZ : Z.ms = none) (pZ : Z.rip = pcAt e.link 386) (rZ : Z.regs.get .rsp = SP (e := e))
    (sv : Saved e Z.mem) (tZ : TextLoaded e.link Z.mem) :
    ∃ tr, Piece e Z (runBlock (leaveCode 0x88 7) Z) tr (leaveAcc (SP (e := e))) 7 0 ∧ Safe e m a (leaveAcc (SP (e := e))) ∧
      (runBlock (leaveCode 0x88 7) Z).ms = none ∧ (runBlock (leaveCode 0x88 7) Z).rip = pcAt e.link 403 ∧
      (runBlock (leaveCode 0x88 7) Z).regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ calleeSaved, (runBlock (leaveCode 0x88 7) Z).regs.get g = e.cpu.regs.get g) ∧
      (runBlock (leaveCode 0x88 7) Z).regs.get .rax = Z.regs.get .rax ∧
      (runBlock (leaveCode 0x88 7) Z).mem = Z.mem := by
  have room := h.room
  obtain ⟨lw, pw, rw', w15, w14, w13, w12, wbp, wbx, gw, mw⟩ := leave_final Z lZ 0x88 7
  have sl (k : Nat) (hk : k ≤ 5) : slot Z 0x88 k =
      (pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu).readSize .q (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 48 + 8 * k)) := by
    unfold slot
    rw [rZ, h.slot_addr (8 * k) (by omega)]
    apply load_congr
    intro j hj
    rw [← BitVec.ofNat_add]
    exact sv _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
  obtain ⟨s15, s14, s13, s12, sbp, sbx⟩ := ssz_hash_pair.pushMem_slot e.cpu.mem (e.cpu.regs.get .rsp) e.cpu h.rsp_ge
  have dsp := h.depth_sp
  have rsps := leave_rsp Z lZ 0x88 7
  rw [rZ] at rsps
  obtain ⟨tr, pc⟩ := block_piece e 386 (leaveCode 0x88 7) leave_listed Z pZ (leave_straight Z lZ _ _ _ tZ)
    (leave_plain _ _) (leaveAcc (SP (e := e))) (by rw [leave_access Z lZ, rZ]; rfl)
    (by
      intro x hx
      have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
      rw [rsps] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with c | c | c | c | c | c | c <;> rw [c]
      · exact dsp
      · rw [show SP (e := e) + 0x88 = SP (e := e) + 0x88 + BitVec.ofNat 64 0 by simp, h.slot_addr 0 (by omega)]
        exact depth_of room.1 48 (by omega) (by congr 1)
      all_goals first
        | (rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, h.slot_addr 8 (by omega)]
           exact depth_of room.1 40 (by omega) (congrArg (BitVec.ofNat 64) (by omega)))
        | (rw [show (16 : Val) = BitVec.ofNat 64 16 from rfl, h.slot_addr 16 (by omega)]
           exact depth_of room.1 32 (by omega) (congrArg (BitVec.ofNat 64) (by omega)))
        | (rw [show (24 : Val) = BitVec.ofNat 64 24 from rfl, h.slot_addr 24 (by omega)]
           exact depth_of room.1 24 (by omega) (congrArg (BitVec.ofNat 64) (by omega)))
        | (rw [show (32 : Val) = BitVec.ofNat 64 32 from rfl, h.slot_addr 32 (by omega)]
           exact depth_of room.1 16 (by omega) (congrArg (BitVec.ofNat 64) (by omega)))
        | (rw [show (40 : Val) = BitVec.ofNat 64 40 from rfl, h.slot_addr 40 (by omega)]
           exact depth_of room.1 8 (by omega) (congrArg (BitVec.ofNat 64) (by omega))))
  refine ⟨tr, pc, ?_, lw, by rw [pw, pZ, pc_next], ?_, ?_, by rw [gw .rax (by simp)], mw⟩
  · intro acc hacc j hj
    left
    have st (c : Nat) (hc : c ≤ 40) (hj : j < 8) : stack e (SP (e := e) + 0x88 + BitVec.ofNat 64 c + BitVec.ofNat 64 j) := by
      rw [h.slot_addr c (by omega), ← BitVec.ofNat_add, h.stack_iff, toNat_ofNat_lt (by omega)]; omega
    simp only [leaveAcc, List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
    · have := st 0 (by omega) hj; simpa using this
    · exact st 8 (by omega) hj
    · exact st 16 (by omega) hj
    · exact st 24 (by omega) hj
    · exact st 32 (by omega) hj
    · exact st 40 (by omega) hj
  · rw [rw', rZ, show (0x88 : Val) = BitVec.ofNat 64 136 from rfl, ← BitVec.ofNat_add,
      show (48 : Val) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt (by omega)]; omega
  · intro g hg
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [wbx, sl 5 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 5 = (e.cpu.regs.get .rsp).toNat - 8 by omega, sbx]
    · rw [wbp, sl 4 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 4 = (e.cpu.regs.get .rsp).toNat - 16 by omega, sbp]
    · rw [w12, sl 3 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 3 = (e.cpu.regs.get .rsp).toNat - 24 by omega, s12]
    · rw [w13, sl 2 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 2 = (e.cpu.regs.get .rsp).toNat - 32 by omega, s13]
    · rw [w14, sl 1 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 1 = (e.cpu.regs.get .rsp).toNat - 40 by omega, s14]
    · rw [w15, sl 0 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 0 = (e.cpu.regs.get .rsp).toNat - 48 by omega, s15]

/-- The return address in a memory with ENTER's bytes. -/
theorem return_read {M : Mem} (sv : Saved e M) :
    M.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  have room := h.room
  have r : e.cpu.regs.get .rsp = BitVec.ofNat 64 (e.cpu.regs.get .rsp).toNat := by simp
  rw [r]
  apply load_congr
  intro j hj
  rw [← BitVec.ofNat_add]
  have v : (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat + j)).toNat = (e.cpu.regs.get .rsp).toNat + j :=
    toNat_ofNat_lt (by omega)
  rw [sv _ (by omega) (by omega), pushMem_outside _ _ _ h.rsp_ge _ (by omega)]

/-- `ret` from the state after LEAVE. -/
theorem ret_tail (W : Cpu) (lW : W.ms = none) (pW : W.rip = pcAt e.link 403)
    (rW : W.regs.get .rsp = e.cpu.regs.get .rsp) (sv : Saved e W.mem) (tW : TextLoaded e.link W.mem) :
    Ssz.X86_64.Run e.link W [(W.rip, retI)] (X86.step retI W) ∧
    (X86.step retI W).rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
    (X86.step retI W).regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → (X86.step retI W).regs.get g = W.regs.get g) ∧
    (X86.step retI W).mem = W.mem := by
  have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [rW, h.return_read sv]
  have st : X86.step retI W = _ := ret_step W lW 1 (by rw [ra]; exact h.adm.returnCanonical)
  refine ⟨one_run e.link 403 retI ret_listed W pW lW tW, by rw [st]; exact ra, by rw [st]; simp [rW], ?_,
    by rw [st]⟩
  intro g hg; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]

end Setup

end Ssz.X86_64.ssz_verify_merkle_proof
