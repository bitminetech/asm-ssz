import SszProofs.X86_64.ssz_hash_tree_root.Head
import SszProofs.X86_64.ssz_level_leaf.Final

/-! Label 90 of `ssz_hash_tree_root`: LEAVE 32 (offsets 0xe6 to 0xf3), up to the `ret` at
0xf4, and the two ways in: `mov $1, %eax` at 0xe1 (label 80) and `xor %eax, %eax; jmp` at
0xdd. -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

/-- A state at label 90. -/
structure Exit (e : Env) (g : Cpu) : Prop where
  live : g.ms = none
  text : TextLoaded e.link g.mem
  df : g.flags.df = false
  rip : g.rip = pcAt e.link 0xe6
  rsp : g.regs.get .rsp = SP e
  saved : Saved e g.mem

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem slot_addr (c : Nat) (hc : c ≤ 48) :
    SP e + 0x28 + BitVec.ofNat 64 c = nv ((e.cpu.regs.get .rsp).toNat - 48 + c) := by
  have room := h.room
  unfold SP
  rw [show (0x28 : Val) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem rsp_ge : 48 ≤ (e.cpu.regs.get .rsp).toNat := by have := h.room; omega

/-- From label 90 to the `ret`: 7 instructions; RAX kept. -/
theorem post {f : Cpu} (hf : Exit e f) :
    ∃ tr W, HPiece e m a f W tr 7 ∧ W.ms = none ∧ W.rip = pcAt e.link 0xf4 ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = f.regs.get .rax ∧ W.mem = f.mem := by
  have room := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 5792 := by rw [h.depth_sp]; omega
  obtain ⟨lw, pw, rw', w15, w14, w13, w12, wbp, wbx, gw, mw⟩ := leave_final f hf.live 0x28 4
  have sl (k : Nat) (hk : k ≤ 5) : slot f 0x28 k = (M1 e).readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 48 + 8 * k)) := by
    unfold slot
    rw [hf.rsp, h.slot_addr (8 * k) (by omega)]
    apply load_congr
    intro j hj
    rw [← BitVec.ofNat_add]
    exact hf.saved _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
  obtain ⟨s15, s14, s13, s12, sbp, sbx⟩ := ssz_hash_pair.pushMem_slot e.cpu.mem (e.cpu.regs.get .rsp) e.cpu h.rsp_ge
  have rsps := leave_rsp f hf.live 0x28 4
  rw [hf.rsp] at rsps
  have safe : SafeAcc e (Allowed e m a) (accessList (observe f (leaveCode 0x28 4))) := by
    rw [leave_access f hf.live, hf.rsp]
    intro acc hacc j hj
    left
    have st' (c : Nat) (hc : c ≤ 40) (hj : j < 8) : stack e (SP e + 0x28 + BitVec.ofNat 64 c + BitVec.ofNat 64 j) := by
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
  have dep : ∀ x ∈ observe f (leaveCode 0x28 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 5792 := by
    intro x hx
    have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [rsps] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    have d (c : Nat) (hc : c ≤ 48) : (e.cpu.regs.get .rsp + 8 - (SP e + 0x28 + BitVec.ofNat 64 c)).toNat ≤ 5792 := by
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
  obtain ⟨tr2, p2⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) htr member 0xe6 (leaveCode 0x28 4)
    l_leave f hf.rip (leave_straight f hf.live _ _ _ hf.text) (leave_plain _ _) safe dep
  refine ⟨_, _, p2, lw, by rw [pw, hf.rip, pcOf_next], by rw [ssz_level_leaf.leave_df f hf.live, hf.df], ?_, ?_,
    gw .rax (by simp), mw⟩
  · rw [rw', hf.rsp]; unfold SP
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

/-- Label 80: `mov $1, %eax` from the head state at 0xe1. -/
theorem err {u : Cpu} (hu : Mid e m a 0xe1 u) :
    ∃ tr g, HPiece e m a u g tr 1 ∧ Exit e g ∧ g.regs.get .rax = 1 ∧ g.mem = M1 e := by
  have room := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 5792 := by rw [h.depth_sp]; omega
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  have p := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) htr member 0xe1 movE l_err u hu.rip hu.live text
    rfl rfl (by simp [movE, accessOf_movImmD, safeAcc_nil]) (by rw [hu.rsp]; exact dsp)
  have st : X86.step movE u = {u with regs := u.regs.set .rax ((1 : Val) &&& Size.d.mask &&& Size.d.mask), rip := u.rip + BitVec.ofNat 64 5} :=
    movImmD_step u hu.live 1 5
  rw [st] at p
  have one : ((1 : Val) &&& Size.d.mask &&& Size.d.mask) = 1 := by decide
  generalize hg : ({u with regs := u.regs.set .rax ((1 : Val) &&& Size.d.mask &&& Size.d.mask), rip := u.rip + BitVec.ofNat 64 5} : Cpu) = g at p
  have gl : g.ms = none := by rw [← hg]; exact hu.live
  have gm : g.mem = u.mem := by rw [← hg]
  have gd : g.flags.df = false := by rw [← hg]; exact hu.df
  have gp : g.rip = pcAt e.link 0xe6 := by rw [← hg]; show u.rip + _ = _; rw [hu.rip, pcOf_next]
  have gs : g.regs.get .rsp = SP e := by
    rw [← hg]; show (u.regs.set .rax _).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rsp
  have ga : g.regs.get .rax = 1 := by rw [← hg]; show (u.regs.set .rax _).get .rax = _; rw [Regs.get_set_same, one]
  refine ⟨_, g, p, ⟨gl, by rw [gm, hu.mem]; exact h.keep0_text h.keep0_M1, gd, gp, gs,
    by rw [gm, hu.mem]; exact fun _ _ _ => rfl⟩, ga, by rw [gm, hu.mem]⟩

end Setup

end Ssz.X86_64.ssz_hash_tree_root
