import SszProofs.X86_64.ssz_decode_value.Entry
import SszProofs.X86_64.ssz_level_root.Final

/-! Label 299 of `ssz_decode_value`: LEAVE 112 (offsets 2122 to 2135), up to the `ret` at
2136. Every path reaches 2122 in a state `Exit`; RAX holds the status. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved leave_df)
open Crypto.ARM64.Imported (DataAccess)

theorem enter_listed : listed dv 0 (enterCode 0x78 4) = true := by decide +kernel
theorem leave_listed : listed dv 2149 (leaveCode 0x78 4) = true := by decide +kernel

/-- A state at label 299 (offset 2122). -/
structure Exit (e : Env) (g : Cpu) : Prop where
  live : g.ms = none
  text : TextLoaded e.link g.mem
  df : g.flags.df = false
  rip : g.rip = pcOf dv e.link 2149
  rsp : g.regs.get .rsp = SP e
  saved : Saved e g.mem

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem slot_addr (c : Nat) (hc : c ≤ 48) :
    SP e + 0x78 + BitVec.ofNat 64 c = nv ((e.cpu.regs.get .rsp).toNat - 48 + c) := by
  have room := h.room; have := h.big
  unfold SP
  rw [show (0x78 : Val) = BitVec.ofNat 64 120 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

/-- From label 299 to the `ret`: 7 instructions; RAX and memory kept. -/
theorem post {f : Cpu} (hf : Exit e f) :
    ∃ tr W, DPiece e m a f W tr 7 ∧ W.ms = none ∧ W.rip = pcOf dv e.link 2163 ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = f.regs.get .rax ∧ W.mem = f.mem := by
  have room := h.room; have := h.big
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ e.bound := by rw [h.depth_sp]; omega
  obtain ⟨lw, pw, rw', w15, w14, w13, w12, wbp, wbx, gw, mw⟩ := leave_final f hf.live 0x78 4
  have sl (k : Nat) (hk : k ≤ 5) : slot f 0x78 k = (M1 e).readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 48 + 8 * k)) := by
    unfold slot
    rw [hf.rsp, h.slot_addr (8 * k) (by omega)]
    apply load_congr
    intro j hj
    rw [← BitVec.ofNat_add]
    exact hf.saved _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
  obtain ⟨s15, s14, s13, s12, sbp, sbx⟩ := ssz_hash_pair.pushMem_slot e.cpu.mem (e.cpu.regs.get .rsp) e.cpu
    (by omega)
  have rsps := leave_rsp f hf.live 0x78 4
  rw [hf.rsp] at rsps
  have safe : SafeAcc e (Allowed m a) (accessList (observe f (leaveCode 0x78 4))) := by
    rw [leave_access f hf.live, hf.rsp]
    intro acc hacc j hj
    left
    have st' (c : Nat) (hc : c ≤ 40) (hj : j < 8) : stack e (SP e + 0x78 + BitVec.ofNat 64 c + BitVec.ofNat 64 j) := by
      rw [h.slot_addr c (by omega), ← BitVec.ofNat_add]
      apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
    · have := st' 0 (by omega) hj; simpa using this
    · exact st' 8 (by omega) hj
    · exact st' 16 (by omega) hj
    · exact st' 24 (by omega) hj
    · exact st' 32 (by omega) hj
    · exact st' 40 (by omega) hj
  have dep : ∀ x ∈ observe f (leaveCode 0x78 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ e.bound := by
    intro x hx
    have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [rsps] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    have d (c : Nat) (hc : c ≤ 48) : (e.cpu.regs.get .rsp + 8 - (SP e + 0x78 + BitVec.ofNat 64 c)).toNat ≤ e.bound := by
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
  obtain ⟨tr2, p2⟩ := block_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2149
    (leaveCode 0x78 4) leave_listed f hf.rip (leave_straight f hf.live _ _ _ hf.text) (leave_plain _ _) safe dep
  refine ⟨_, _, p2, lw, by rw [pw, hf.rip, pcOf_next], by rw [leave_df f hf.live, hf.df], ?_, ?_,
    by rw [gw .rax (by simp)], mw⟩
  · rw [rw', hf.rsp]; unfold SP
    rw [show (0x78 : Val) = BitVec.ofNat 64 120 from rfl, ← BitVec.ofNat_add,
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

theorem return_read {M : Mem} (sv : Saved e M) :
    M.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  have room := h.room; have := h.big
  have r : e.cpu.regs.get .rsp = BitVec.ofNat 64 (e.cpu.regs.get .rsp).toNat := by simp
  rw [r]
  apply load_congr
  intro j hj
  rw [← BitVec.ofNat_add]
  have v : (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat + j)).toNat = (e.cpu.regs.get .rsp).toNat + j :=
    toNat_ofNat_lt (by omega)
  rw [sv _ (by omega) (by omega), M1, pushMem_outside _ _ _ (by omega) _ (by omega)]

end Setup

end Ssz.X86_64.ssz_decode_value
