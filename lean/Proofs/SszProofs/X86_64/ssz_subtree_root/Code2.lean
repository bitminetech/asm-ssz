import SszProofs.X86_64.ssz_subtree_root.Steps
import SszProofs.X86_64.ssz_verify_merkle_proof.Steps

/-! Parts of the blocks of `ssz_subtree_root` as listed pieces (the `copy32` tails), the jump
targets, and the conditional and unconditional jumps as pieces. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine MerkleRec Ssz.Contract.SubtreeRoot
open Ssz.X86_64.ssz_level_root (ld stR stI movR leaI cmpMI zeroD retI nv)

def zeroH : List Instr := [ld .rcx .rsp 8 5, shlI .rcx, binM .add .rcx .rbx 0x28 4, ld .rdx .rsp 0x10 5]
def storeH : List Instr := [ld .rcx .rsp 0x38 5, shlI .rcx, leaX .rdx .r14 .rcx]
def outH : List Instr := [ld .rcx .rsp 8 5, shlI .rcx, bin .add .rcx .r14]

theorem l_zeroH : listed st 0x3a zeroH = true := by decide +kernel
theorem l_zeroC : listed st 0x4c (copy32 .rcx .rdx 3) = true := by decide +kernel
theorem l_storeH : listed st 0x12b storeH = true := by decide +kernel
theorem l_storeC : listed st 0x138 (copy32 .r15 .rdx 3) = true := by decide +kernel
theorem l_incB : listed st 0x156 [incR .rbp] = true := by decide +kernel
theorem l_outH1 : listed st 0x1e9 outH = true := by decide +kernel
theorem l_outC : listed st 0x1f5 (copy32 .rcx .rdx 3) = true := by decide +kernel
theorem l_pend1 : listed st 0x15e [stI .rsp 0x28 0 9] = true := by decide +kernel
theorem l_pend2 : listed st 0x167 [xorD .rbp] = true := by decide +kernel
theorem l_fin1 : listed st 0x1dc [ld .rdx .rsp 0x10 5] = true := by decide +kernel
theorem l_fin2 : listed st 0x1e1 [cmpMI .rsp 0x28 0 6] = true := by decide +kernel
theorem l_leaf1 : listed st 0xd2 [ld .rax .rsp 0 4] = true := by decide +kernel
theorem l_m21a : listed st 0xff [ld .rcx .rsp 0x38 5] = true := by decide +kernel
theorem l_c41a : listed st 0x170 [ld .rax .rsp 0x18 5] = true := by decide +kernel
theorem l_inc41' : listed st 0x1d7 [incR .rbp] = true := l_inc41
theorem l_jmpP2' : listed st 0x1b4 [jmp 0x21 2] = true := l_jmpP2

/-- A jump from offset `j` (length `len`) to `t`. -/
theorem st_jump (link : Link) (j len t : Nat) (d : Val)
    (h : BitVec.ofNat 64 (st.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (st.offset + t)) :
    pcAt link j + BitVec.ofNat 64 len + d = pcAt link t := pcOf_jump st link j len t d h

theorem st_canonical (link : Link) (valid : link.Valid) (t : Nat) (ht : t < 0x244) :
    canonical (pcAt link t) = true :=
  pcOf_canonical st member link valid t (by rw [size_eq]; exact ht)

section
variable {e : Env} {N : Nat} {Al : Bool → Address → Prop} {C : String → Prop}

/-- A conditional jump at `j` to `t` as a piece: the next RIP is `t` when the condition holds,
else `j + len`. -/
theorem jcc_piece (j len t : Nat) (c : Cc) (d : Val) (ok : listed st j [jcc c d len] = true)
    (tgt : pcAt e.link j + BitVec.ofNat 64 len + d = pcAt e.link t) (ht : t < 0x244) (valid : e.link.Valid)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ N) :
    Piece e N Al C s {s with rip := if c.eval s.flags then pcAt e.link t else pcAt e.link (j + len)}
      [(s.rip, jcc c d len)] 1 := by
  have p := one_piece (N := N) (Al := Al) (C := C) st member j (jcc c d len) ok s pc live text rfl rfl
    (by simp [jcc, accessOf_jcc, safeAcc_nil]) dep
  have st' : X86.step (jcc c d len) s =
      {s with rip := if c.eval s.flags then pcAt e.link t else pcAt e.link (j + len)} := by
    cases hc : c.eval s.flags
    · rw [jcc, jcc_not s live c d len hc, pc, pcOf_next]; rfl
    · rw [jcc, jcc_taken s live c d len hc (by rw [pc, tgt]; exact st_canonical e.link valid t ht), pc, tgt]; rfl
  rw [st'] at p; exact p

theorem jmp_piece (j len t : Nat) (d : Val) (ok : listed st j [jmp d len] = true)
    (tgt : pcAt e.link j + BitVec.ofNat 64 len + d = pcAt e.link t) (ht : t < 0x244) (valid : e.link.Valid)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ N) :
    Piece e N Al C s {s with rip := pcAt e.link t} [(s.rip, jmp d len)] 1 := by
  have p := one_piece (N := N) (Al := Al) (C := C) st member j (jmp d len) ok s pc live text rfl rfl
    (by simp [jmp, accessOf_jmp, safeAcc_nil]) dep
  have st' : X86.step (jmp d len) s = {s with rip := pcAt e.link t} := by
    rw [jmp, jmp_step s live d len (by rw [pc, tgt]; exact st_canonical e.link valid t ht), pc, tgt]
  rw [st'] at p; exact p

end

theorem t_jb (link : Link) : pcAt link 0x38 + BitVec.ofNat 64 2 + 0x35 = pcAt link 0x6f := st_jump link _ _ _ _ (by decide)
theorem t_jmpZ (link : Link) : pcAt link 0x6a + BitVec.ofNat 64 5 + 0x1c4 = pcAt link 0x233 :=
  st_jump link _ _ _ _ (by decide)
theorem t_jae (link : Link) : pcAt link 0x7b + BitVec.ofNat 64 2 + 0xf = pcAt link 0x8c := st_jump link _ _ _ _ (by decide)
theorem t_je0 (link : Link) : pcAt link 0xb3 + BitVec.ofNat 64 2 + 0x10 = pcAt link 0xc5 := st_jump link _ _ _ _ (by decide)
theorem t_jae20 (link : Link) : pcAt link 0xcc + BitVec.ofNat 64 6 + 0x8c = pcAt link 0x15e :=
  st_jump link _ _ _ _ (by decide)
theorem t_je21 (link : Link) : pcAt link 0x10c + BitVec.ofNat 64 2 + 0x1d = pcAt link 0x12b :=
  st_jump link _ _ _ _ (by decide)
theorem t_jmp21 (link : Link) : pcAt link 0x129 + BitVec.ofNat 64 2 + 0xffffffffffffffd4 = pcAt link 0xff :=
  st_jump link _ _ _ _ (by decide)
theorem t_jmp20 (link : Link) : pcAt link 0x159 + BitVec.ofNat 64 5 + 0xffffffffffffff69 = pcAt link 0xc7 :=
  st_jump link _ _ _ _ (by decide)
theorem t_jae41 (link : Link) : pcAt link 0x16e + BitVec.ofNat 64 2 + 0x6c = pcAt link 0x1dc :=
  st_jump link _ _ _ _ (by decide)
theorem t_je41 (link : Link) : pcAt link 0x17c + BitVec.ofNat 64 2 + 0x38 = pcAt link 0x1b6 :=
  st_jump link _ _ _ _ (by decide)
theorem t_jneP (link : Link) : pcAt link 0x18e + BitVec.ofNat 64 2 + 0x16 = pcAt link 0x1a6 :=
  st_jump link _ _ _ _ (by decide)
theorem t_jmpP (link : Link) : pcAt link 0x1a4 + BitVec.ofNat 64 2 + 3 = pcAt link 0x1a9 := st_jump link _ _ _ _ (by decide)
theorem t_jmpP2 (link : Link) : pcAt link 0x1b4 + BitVec.ofNat 64 2 + 0x21 = pcAt link 0x1d7 :=
  st_jump link _ _ _ _ (by decide)
theorem t_jeQ (link : Link) : pcAt link 0x1bc + BitVec.ofNat 64 2 + 0x19 = pcAt link 0x1d7 :=
  st_jump link _ _ _ _ (by decide)
theorem t_jmp41 (link : Link) : pcAt link 0x1da + BitVec.ofNat 64 2 + 0xffffffffffffff8d = pcAt link 0x169 :=
  st_jump link _ _ _ _ (by decide)
theorem t_jneF (link : Link) : pcAt link 0x1e7 + BitVec.ofNat 64 2 + 0x2c = pcAt link 0x215 :=
  st_jump link _ _ _ _ (by decide)
theorem t_jmpF (link : Link) : pcAt link 0x213 + BitVec.ofNat 64 2 + 0x1e = pcAt link 0x233 :=
  st_jump link _ _ _ _ (by decide)

end Ssz.X86_64.ssz_subtree_root
