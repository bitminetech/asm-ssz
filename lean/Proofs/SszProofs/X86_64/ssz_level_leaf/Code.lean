import SszProofs.X86_64.ssz_level_root.Code

/-! The instructions of `ssz_level_leaf` as decoded from the image (routine start `0x390`
in `.text`), by straight block. Label 90 is at offset 0xc5. A non zero status of the child call (a gap) takes the `je` at 0x86 not, zeroes `out` at 0x88 and jumps from 0xa7 to 0xc5. The packed path copies at most
32 bytes with `rep movsb` at offset 0x6a; the value path calls `ssz_child_level`
(`0x250`) at 0x7e and `ssz_level_root` (`0x470`) at 0xc0. -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (ld stR stI movR leaI cmpMI zeroD retI)

abbrev ll : Routine := level_leaf

def jneI : Instr := ⟨.jcc .ne 0x4a, 2⟩
def shlI : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 5), 4⟩
def addRR : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdx), 3⟩
def subRR : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rdx), 3⟩
def movC : Instr := ⟨.mov .d (.reg .rcx) (.imm 0x20), 5⟩
def cmpRR : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
def cmovI : Instr := ⟨.cmov .b .q .rcx (.reg .rax), 4⟩
def movsbI : Instr := ⟨.repstrop .rep .movs .b, 2⟩
def jmpI : Instr := ⟨.jmp (.rel 0x57), 2⟩
def jmpG : Instr := ⟨.jmp (.rel 0x1c), 2⟩
def jeG : Instr := ⟨.jcc .e 0x21, 2⟩
def testRax : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def subI : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 0x68), 4⟩
def callC : Instr := ⟨.call (.rel 0xfffffffffffffe3d), 5⟩
def callR : Instr := ⟨.call (.rel 0x1b), 5⟩

/-- Offsets 0x0e to 0x1d: the five arguments into RBX, R12, R13, R14, R15. -/
def preB : List Instr := [movR .rbx .rdi, movR .r12 .rsi, movR .r13 .rdx, movR .r14 .rcx, movR .r15 .r8]
/-- Offsets 0x24 to 0x6a: zero `out`, the source, the count, `rdi = out`. -/
def packB : List Instr :=
  [stI .r15 0 0 7, stI .r15 8 0 8, stI .r15 0x10 0 8, stI .r15 0x18 0 8, ld .rsi .r12 0x10 5,
   ld .rax .r12 0x18 5, ld .rdx .r13 0 4, shlI, addRR, subRR, movC, cmpRR, cmovI, movR .rdi .r15]
/-- Offsets 0x6e to 0x7e: the arguments of `ssz_child_level`. -/
def childB : List Instr := [leaI .rbp .r14 8 4, movR .rdi .rbx, movR .rsi .r12, movR .rdx .r13, movR .rcx .rbp]
/-- Offsets 0x88 to 0xa7: a gap, `out` := 0. -/
def gapB : List Instr := [stI .r15 0 0 7, stI .r15 8 0 8, stI .r15 0x10 0 8, stI .r15 0x18 0 8]
/-- Offsets 0xa9 to 0xc0: the child work size, the arguments of `ssz_level_root`. -/
def rootB : List Instr :=
  [leaI .rdx .rbp 0x60 4, ld .rax .r14 0 3, subI, stR .rdx .rax 0 3, movR .rdi .rbx, movR .rsi .rbp,
   movR .rcx .r15]

theorem l_enter : listed ll 0 (enterCode 0x8 4) = true := by decide +kernel
theorem l_pre : listed ll 0x0e preB = true := by decide +kernel
theorem l_cmp : listed ll 0x1d [cmpMI .r12 0 0 5] = true := by decide +kernel
theorem l_jne : listed ll 0x22 [jneI] = true := by decide +kernel
theorem l_pack : listed ll 0x24 packB = true := by decide +kernel
theorem l_movsb : listed ll 0x6a [movsbI] = true := by decide +kernel
theorem l_jmp : listed ll 0x6c [jmpI] = true := by decide +kernel
theorem l_child : listed ll 0x6e childB = true := by decide +kernel
theorem l_callC : listed ll 0x7e [callC] = true := by decide +kernel
theorem l_test : listed ll 0x83 [testRax] = true := by decide +kernel
theorem l_jeG : listed ll 0x86 [jeG] = true := by decide +kernel
theorem l_gap : listed ll 0x88 gapB = true := by decide +kernel
theorem l_jmpG : listed ll 0xa7 [jmpG] = true := by decide +kernel
theorem l_root : listed ll 0xa9 rootB = true := by decide +kernel
theorem l_callR : listed ll 0xc0 [callR] = true := by decide +kernel
theorem l_zero : listed ll 0xc5 [zeroD] = true := by decide +kernel
theorem l_leave : listed ll 0xc7 (leaveCode 0x8 4) = true := by decide +kernel
theorem l_ret : listed ll 0xd5 [retI] = true := by decide +kernel

theorem member : ll ∈ routines := by simp [routines]

theorem size_eq : ll.bytes.size = 0xd6 := by decide +kernel

abbrev pcAt (link : Link) (j : Nat) : Val := pcOf ll link j

theorem callC_target (link : Link) :
    pcAt link 0x7e + BitVec.ofNat 64 5 + 0xfffffffffffffe3d = link.base + BitVec.ofNat 64 child_level.offset := by
  unfold pcAt pcOf
  rw [show ll.offset = 0x390 from rfl, show child_level.offset = 0x250 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem callR_target (link : Link) :
    pcAt link 0xc0 + BitVec.ofNat 64 5 + 0x1b = link.base + BitVec.ofNat 64 level_root.offset := by
  unfold pcAt pcOf
  rw [show ll.offset = 0x390 from rfl, show level_root.offset = 0x470 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem jne_target (link : Link) : pcAt link 0x22 + BitVec.ofNat 64 2 + 0x4a = pcAt link 0x6e :=
  pcOf_jump ll link 0x22 2 0x6e 0x4a (by decide)

theorem jmp_target (link : Link) : pcAt link 0x6c + BitVec.ofNat 64 2 + 0x57 = pcAt link 0xc5 :=
  pcOf_jump ll link 0x6c 2 0xc5 0x57 (by decide)

theorem jeG_target (link : Link) : pcAt link 0x86 + BitVec.ofNat 64 2 + 0x21 = pcAt link 0xa9 :=
  pcOf_jump ll link 0x86 2 0xa9 0x21 (by decide)

theorem jmpG_target (link : Link) : pcAt link 0xa7 + BitVec.ofNat 64 2 + 0x1c = pcAt link 0xc5 :=
  pcOf_jump ll link 0xa7 2 0xc5 0x1c (by decide)

/-! ## Jump pieces -/

open Crypto.ARM64.Imported (DataAccess)

theorem jccL {e : Env} {N : Nat} {Al : Bool → Address → Prop} {C : String → Prop} (j len t : Nat) (c : Cc) (d : Val)
    (ok : listed ll j [⟨.jcc c d, len⟩] = true)
    (tgt : pcAt e.link j + BitVec.ofNat 64 len + d = pcAt e.link t) (ht : t < ll.bytes.size) (valid : e.link.Valid)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ N) :
    Piece e N Al C s {s with rip := if c.eval s.flags then pcAt e.link t else pcAt e.link (j + len)}
      [(s.rip, ⟨.jcc c d, len⟩)] 1 := by
  have p := one_piece (N := N) (Al := Al) (C := C) ll member j ⟨.jcc c d, len⟩ ok s pc live text rfl rfl
    (by simp [accessOf_jcc, safeAcc_nil]) dep
  have st' : X86.step ⟨.jcc c d, len⟩ s =
      {s with rip := if c.eval s.flags then pcAt e.link t else pcAt e.link (j + len)} := by
    cases hc : c.eval s.flags
    · rw [jcc_not s live c d len hc, pc, pcOf_next]; rfl
    · rw [jcc_taken s live c d len hc (by rw [pc, tgt]; exact pcOf_canonical ll member e.link valid t ht), pc, tgt]; rfl
  rw [st'] at p; exact p

theorem jmpL {e : Env} {N : Nat} {Al : Bool → Address → Prop} {C : String → Prop} (j len t : Nat) (d : Val)
    (ok : listed ll j [⟨.jmp (.rel d), len⟩] = true)
    (tgt : pcAt e.link j + BitVec.ofNat 64 len + d = pcAt e.link t) (ht : t < ll.bytes.size) (valid : e.link.Valid)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ N) :
    Piece e N Al C s {s with rip := pcAt e.link t} [(s.rip, ⟨.jmp (.rel d), len⟩)] 1 := by
  have p := one_piece (N := N) (Al := Al) (C := C) ll member j ⟨.jmp (.rel d), len⟩ ok s pc live text rfl rfl
    (by simp [accessOf_jmp, safeAcc_nil]) dep
  have st' : X86.step ⟨.jmp (.rel d), len⟩ s = {s with rip := pcAt e.link t} := by
    rw [jmp_step s live d len (by rw [pc, tgt]; exact pcOf_canonical ll member e.link valid t ht), pc, tgt]
  rw [st'] at p; exact p

end Ssz.X86_64.ssz_level_leaf
