import SszProofs.X86_64.ssz_progressive_root.Head
import SszProofs.X86_64.ssz_level_leaf.Final

/-! Label 90 of `ssz_subtree_root`: `xor %eax, %eax`, LEAVE 0x48 (offsets 0xc6 to 0x242), up
to the `ret` at 0xd6. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

/-- A state at label 90. -/
structure Exit (e : Env) (g : Cpu) : Prop where
  live : g.ms = none
  text : TextLoaded e.link g.mem
  df : g.flags.df = false
  rip : g.rip = pcAt e.link 0xc6
  rsp : g.regs.get .rsp = SP e
  saved : Saved e g.mem


/-- The accesses of the end: the six pops of LEAVE. -/
def postAcc (e : Env) : List DataAccess :=
  [⟨false, SP e + 0x48, 8⟩, ⟨false, SP e + 0x48 + 8, 8⟩, ⟨false, SP e + 0x48 + 16, 8⟩,
   ⟨false, SP e + 0x48 + 24, 8⟩, ⟨false, SP e + 0x48 + 32, 8⟩, ⟨false, SP e + 0x48 + 40, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem slot_addr (c : Nat) (hc : c ≤ 48) :
    SP e + 0x48 + BitVec.ofNat 64 c = nv ((e.cpu.regs.get .rsp).toNat - 48 + c) := by
  have room := h.room; have := h.big
  unfold SP
  rw [show (0x48 : Val) = BitVec.ofNat 64 72 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem rsp_ge : 48 ≤ (e.cpu.regs.get .rsp).toNat := by have := h.room; have := h.big; omega

/-- From label 90 to the `ret`: 8 instructions. -/
theorem post {f : Cpu} (hf : Exit e f) :
    ∃ tr W, AP e m a N f W tr 8 (postAcc e) ∧ W.ms = none ∧ W.rip = pcAt e.link 0xd6 ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = 0 ∧ W.mem = f.mem := by
  have room := h.room; have := h.big
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := h.dsp
  have p1 := one_ap (e := e) (m := m) (a := a) (N := N) 0xc6 zeroD l_zeroE f hf.rip hf.live hf.text
    rfl rfl (by simp [zeroD, accessOf_binRegReg]) (by rw [hf.rsp]; exact dsp)
  have stZ := zeroEax_step f hf.live 2
  set Z := X86.step zeroD f with hZ
  have lZ : Z.ms = none := by rw [hZ, zeroD, stZ]; exact hf.live
  have pZ : Z.rip = pcAt e.link 0xc8 := by rw [hZ, zeroD, stZ]; show f.rip + _ = _; rw [hf.rip, pcOf_next]
  have rZ : Z.regs.get .rsp = SP e := by rw [hZ, zeroD, stZ]; show (f.regs.set .rax 0).get .rsp = _; simp [hf.rsp]
  have aZ : Z.regs.get .rax = 0 := by rw [hZ, zeroD, stZ]; show (f.regs.set .rax 0).get .rax = _; simp
  have mZ : Z.mem = f.mem := by rw [hZ, zeroD, stZ]
  have dZ : Z.flags.df = false := by
    rw [hZ, zeroD, stZ]; show (Flags.logic .d 0 _ f.flags).df = false; rw [df_logic]; exact hf.df
  obtain ⟨lw, pw, rw', w15, w14, w13, w12, wbp, wbx, gw, mw⟩ := leave_final Z lZ 0x48 4
  have sl (k : Nat) (hk : k ≤ 5) : slot Z 0x48 k = (M1 e).readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 48 + 8 * k)) := by
    unfold slot
    rw [rZ, h.slot_addr (8 * k) (by omega), mZ]
    apply load_congr
    intro j hj
    rw [← BitVec.ofNat_add]
    exact hf.saved _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
  obtain ⟨s15, s14, s13, s12, sbp, sbx⟩ := ssz_hash_pair.pushMem_slot e.cpu.mem (e.cpu.regs.get .rsp) e.cpu h.rsp_ge
  have rsps := leave_rsp Z lZ 0x48 4
  rw [rZ] at rsps
  have safe : SafeAcc e (Allowed m a) (accessList (observe Z (leaveCode 0x48 4))) := by
    rw [leave_access Z lZ, rZ]
    intro acc hacc j hj
    left
    have st' (c : Nat) (hc : c ≤ 40) (hj : j < 8) : stack e (SP e + 0x48 + BitVec.ofNat 64 c + BitVec.ofNat 64 j) := by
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
  have dep : ∀ x ∈ observe Z (leaveCode 0x48 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ N := by
    intro x hx
    have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [rsps] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    have d (c : Nat) (hc : c ≤ 48) : (e.cpu.regs.get .rsp + 8 - (SP e + 0x48 + BitVec.ofNat 64 c)).toNat ≤ N := by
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
  obtain ⟨tr2, p2⟩ := block_ap (e := e) (m := m) (a := a) (N := N) 0xc8 (leaveCode 0x48 4) l_leave
    Z pZ (leave_straight Z lZ _ _ _ (by rw [mZ]; exact hf.text)) (leave_plain _ _) safe dep
  have q2 := p2.congr (A' := postAcc e) (by rw [leave_access Z lZ, rZ] <;> rfl)
  refine ⟨_, _, p1.append q2, lw, by rw [pw, pZ, pcOf_next], by rw [ssz_level_leaf.leave_df Z lZ, dZ], ?_, ?_,
    by rw [gw .rax (by simp), aZ], by rw [mw, mZ]⟩
  · rw [rw', rZ]; unfold SP
    rw [show (0x48 : Val) = BitVec.ofNat 64 72 from rfl, ← BitVec.ofNat_add,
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

end Setup

end Ssz.X86_64.ssz_progressive_root
