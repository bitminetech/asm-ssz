import SszProofs.X86_64.ssz_progressive_root.Blocks

/-! The jump targets and the conditional and unconditional jumps of `ssz_progressive_root` as pieces. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine MerkleRec

/-- A jump from offset `j` (length `len`) to `t`. -/
theorem pr_jump (link : Link) (j len t : Nat) (d : Val)
    (h : BitVec.ofNat 64 (pr.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (pr.offset + t)) :
    pcAt link j + BitVec.ofNat 64 len + d = pcAt link t := pcOf_jump pr link j len t d h

theorem pr_canonical (link : Link) (valid : link.Valid) (t : Nat) (ht : t < 0xd7) :
    canonical (pcAt link t) = true :=
  pcOf_canonical pr member link valid t (by rw [size_eq]; exact ht)

theorem t_jae0 (link : Link) : pcAt link 0x4d + BitVec.ofNat 64 2 + 0x77 = pcAt link 0xc6 := pr_jump link _ _ _ _ (by decide)
theorem t_jae1 (link : Link) : pcAt link 0x53 + BitVec.ofNat 64 2 + 0x1c = pcAt link 0x71 := pr_jump link _ _ _ _ (by decide)
theorem t_jbe (link : Link) : pcAt link 0x66 + BitVec.ofNat 64 2 + 9 = pcAt link 0x71 := pr_jump link _ _ _ _ (by decide)
theorem t_jmp1 (link : Link) : pcAt link 0x6f + BitVec.ofNat 64 2 + 0xffffffffffffffde = pcAt link 0x4f :=
  pr_jump link _ _ _ _ (by decide)
theorem t_je (link : Link) : pcAt link 0xad + BitVec.ofNat 64 2 + 0x17 = pcAt link 0xc6 := pr_jump link _ _ _ _ (by decide)
theorem t_jmp2 (link : Link) : pcAt link 0xc4 + BitVec.ofNat 64 2 + 0xffffffffffffffb4 = pcAt link 0x7a :=
  pr_jump link _ _ _ _ (by decide)

section
variable {e : Env} {N : Nat} {Al : Bool → Address → Prop} {C : String → Prop}

theorem jcc_piece (j t : Nat) (c : Cc) (d : Val) (ok : listed pr j [jcc c d] = true)
    (tgt : pcAt e.link j + BitVec.ofNat 64 2 + d = pcAt e.link t) (ht : t < 0xd7) (valid : e.link.Valid)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ N) :
    Piece e N Al C s {s with rip := if c.eval s.flags then pcAt e.link t else pcAt e.link (j + 2)}
      [(s.rip, jcc c d)] 1 := by
  have p := one_piece (N := N) (Al := Al) (C := C) pr member j (jcc c d) ok s pc live text rfl rfl
    (by simp [jcc, accessOf_jcc, safeAcc_nil]) dep
  have st' : X86.step (jcc c d) s =
      {s with rip := if c.eval s.flags then pcAt e.link t else pcAt e.link (j + 2)} := by
    cases hc : c.eval s.flags
    · rw [jcc, jcc_not s live c d 2 hc, pc, pcOf_next]; rfl
    · rw [jcc, jcc_taken s live c d 2 hc (by rw [pc, tgt]; exact pr_canonical e.link valid t ht), pc, tgt]; rfl
  rw [st'] at p; exact p

theorem jmp_piece (j t : Nat) (d : Val) (ok : listed pr j [jmp d] = true)
    (tgt : pcAt e.link j + BitVec.ofNat 64 2 + d = pcAt e.link t) (ht : t < 0xd7) (valid : e.link.Valid)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ N) :
    Piece e N Al C s {s with rip := pcAt e.link t} [(s.rip, jmp d)] 1 := by
  have p := one_piece (N := N) (Al := Al) (C := C) pr member j (jmp d) ok s pc live text rfl rfl
    (by simp [jmp, accessOf_jmp, safeAcc_nil]) dep
  have st' : X86.step (jmp d) s = {s with rip := pcAt e.link t} := by
    rw [jmp, jmp_step s live d 2 (by rw [pc, tgt]; exact pr_canonical e.link valid t ht), pc, tgt]
  rw [st'] at p; exact p

end

end Ssz.X86_64.ssz_progressive_root
