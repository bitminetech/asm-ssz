import SszProofs.X86_64.ssz_child_level.CallRun

/-! The end of `ssz_child_level`: the arguments of the call (label 9), the status, LEAVE and
`ret`. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem to_call {u : Cpu} (hr : Ready e m a u) : ∃ tr s, Piece e m a u s tr 3 ∧ AtCall e m a s := by
  have r := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  obtain ⟨l1, rip1, regs1, mem1, fl1⟩ := arg_facts u hr.live
  obtain ⟨tr, p⟩ := block_piece e m a 0x113 argB l_arg u hr.rip (arg_straight u hr.live e.link (h.keep_text hr.keep))
    (plain_of argB (by decide)) (by rw [arg_access u hr.live]; exact safeAcc_nil e m a)
    (fun x hx => by rw [arg_rsp u hr.live x hx, hr.rsp]; exact dsp)
  refine ⟨tr, _, p, ⟨l1, by rw [fl1]; exact hr.df, by rw [rip1, hr.rip, pc_next], hr.gap, ?_, ?_, ?_, ?_, ?_,
    by rw [mem1]; exact hr.keep, by rw [mem1]; exact hr.saved, by rw [mem1]; exact hr.slotP, by rw [mem1]; exact hr.slotB,
    by rw [mem1]; exact hr.slotF, by rw [mem1]; exact hr.walkI, by rw [mem1]; exact hr.walkV⟩⟩
  all_goals rw [regs1]; simp (config := {decide := true}) [Regs.get_set_ne, hr.rsp, hr.rbx, hr.rsi, hr.r14]

/-- `SP + 0x28 + c` as a natural-number address. -/
theorem slot_addr (c : Nat) (hc : c ≤ 48) :
    SP e + 0x28 + BitVec.ofNat 64 c = nv ((e.cpu.regs.get .rsp).toNat - 48 + c) := by
  have room := h.room
  unfold SP
  rw [show (0x28 : Val) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem rsp_ge : 48 ≤ (e.cpu.regs.get .rsp).toNat := by have := h.room; omega

/-- The status, LEAVE: from `After` to the `ret` at 0x131. -/
theorem post {f : Cpu} (hf : After e m a f) :
    ∃ tr W, Piece e m a f W tr 8 ∧ W.ms = none ∧ W.rip = pcAt e.link 0x131 ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = 0 ∧ W.mem = f.mem := by
  have room := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  -- xor %eax, %eax
  have p1 := one_piece e m a 0x121 (zeroD .rax) l289 f hf.rip hf.live hf.text rfl rfl
    (by simp [zeroD, accessOf_binRegReg, safeAcc_nil]) (by rw [hf.rsp]; exact dsp)
  have st := zeroD_step f hf.live .rax 2
  set Z := X86.step (zeroD .rax) f with hZ
  have lZ : Z.ms = none := by rw [hZ, zeroD, st]; exact hf.live
  have pZ : Z.rip = pcAt e.link 0x123 := by rw [hZ, zeroD, st]; show f.rip + _ = _; rw [hf.rip, pc_next]
  have rZ : Z.regs.get .rsp = SP e := by rw [hZ, zeroD, st]; show (f.regs.set .rax 0).get .rsp = _; simp [hf.rsp]
  have aZ : Z.regs.get .rax = 0 := by rw [hZ, zeroD, st]; show (f.regs.set .rax 0).get .rax = _; simp
  have mZ : Z.mem = f.mem := by rw [hZ, zeroD, st]
  -- LEAVE
  obtain ⟨lw, pw, rw', w15, w14, w13, w12, wbp, wbx, gw, mw⟩ := leave_final Z lZ 0x28 4
  have sl (k : Nat) (hk : k ≤ 5) : slot Z 0x28 k = (M1 e).readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 48 + 8 * k)) := by
    unfold slot
    rw [rZ, h.slot_addr (8 * k) (by omega), mZ]
    apply load_congr
    intro j hj
    rw [← BitVec.ofNat_add]
    exact hf.saved _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
  obtain ⟨s15, s14, s13, s12, sbp, sbx⟩ := ssz_hash_pair.pushMem_slot e.cpu.mem (e.cpu.regs.get .rsp) e.cpu h.rsp_ge
  have rsps := leave_rsp Z lZ 0x28 4
  rw [rZ] at rsps
  have safe : SafeAcc e m a (accessList (observe Z (leaveCode 0x28 4))) := by
    rw [leave_access Z lZ, rZ]
    intro acc hacc j hj
    left
    have st' (c : Nat) (hc : c ≤ 40) (hj : j < 8) : stack e (SP e + 0x28 + BitVec.ofNat 64 c + BitVec.ofNat 64 j) := by
      rw [h.slot_addr c (by omega), ← BitVec.ofNat_add, h.stack_iff, toNat_ofNat_lt (by omega)]; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
    · have := st' 0 (by omega) hj; simpa using this
    · exact st' 8 (by omega) hj
    · exact st' 16 (by omega) hj
    · exact st' 24 (by omega) hj
    · exact st' 32 (by omega) hj
    · exact st' 40 (by omega) hj
  have dep : ∀ x ∈ observe Z (leaveCode 0x28 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104 := by
    intro x hx
    have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [rsps] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    have d (c : Nat) (hc : c ≤ 48) : (e.cpu.regs.get .rsp + 8 - (SP e + 0x28 + BitVec.ofNat 64 c)).toNat ≤ 104 := by
      rw [h.slot_addr c hc]
      exact h.depth_le _ (48 - c) (by omega) (by rw [h.rsp_sub (48 - c) (by omega)]; exact congrArg nv (by omega))
    rcases this with c | c | c | c | c | c | c <;> rw [c]
    · exact dsp
    · have := d 0 (by omega); simpa using this
    · exact d 8 (by omega)
    · exact d 16 (by omega)
    · exact d 24 (by omega)
    · exact d 32 (by omega)
    · exact d 40 (by omega)
  obtain ⟨tr2, p2⟩ := block_piece e m a 0x123 (leaveCode 0x28 4) l_leave Z pZ (leave_straight Z lZ _ _ _ (by rw [mZ]; exact hf.text)) (leave_plain _ _) safe dep
  refine ⟨_, _, p1.append p2, lw, by rw [pw, pZ, pc_next], ?_, ?_, by rw [gw .rax (by simp), aZ], by rw [mw, mZ]⟩
  · rw [rw', rZ]; unfold SP
    rw [show (0x28 : Val) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_add,
      show (48 : Val) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt (by omega)]; omega
  · intro g hg
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [wbx, sl 5 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 5 = (e.cpu.regs.get .rsp).toNat - 8 by omega]; exact sbx
    · rw [wbp, sl 4 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 4 = (e.cpu.regs.get .rsp).toNat - 16 by omega]; exact sbp
    · rw [w12, sl 3 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 3 = (e.cpu.regs.get .rsp).toNat - 24 by omega]; exact s12
    · rw [w13, sl 2 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 2 = (e.cpu.regs.get .rsp).toNat - 32 by omega]; exact s13
    · rw [w14, sl 1 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 1 = (e.cpu.regs.get .rsp).toNat - 40 by omega]; exact s14
    · rw [w15, sl 0 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 0 = (e.cpu.regs.get .rsp).toNat - 48 by omega]; exact s15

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
  rw [sv _ (by omega) (by omega), M1, pushMem_outside _ _ _ h.rsp_ge _ (by omega)]

end Setup

end Ssz.X86_64.ssz_child_level
