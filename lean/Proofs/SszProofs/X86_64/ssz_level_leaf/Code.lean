import SszProofs.X86_64.ssz_level_root.Code

/-! The instructions of `ssz_level_leaf` as decoded from the image (routine start `0x1570`
in `.text`), by straight block. Label 90 is at offset 0x9f. The packed path copies at most
32 bytes with `rep movsb` at offset 0x6a; the value path calls `ssz_child_level`
(`0x1470`) at 0x7e and `ssz_level_root` (`0x1620`) at 0x9a. -/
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
def jmpI : Instr := ⟨.jmp (.rel 0x31), 2⟩
def subI : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 0x68), 4⟩
def callC : Instr := ⟨.call (.rel 0xfffffffffffffe7d), 5⟩
def callR : Instr := ⟨.call (.rel 0x11), 5⟩

/-- Offsets 0x0e to 0x1d: the five arguments into RBX, R12, R13, R14, R15. -/
def preB : List Instr := [movR .rbx .rdi, movR .r12 .rsi, movR .r13 .rdx, movR .r14 .rcx, movR .r15 .r8]
/-- Offsets 0x24 to 0x6a: zero `out`, the source, the count, `rdi = out`. -/
def packB : List Instr :=
  [stI .r15 0 0 7, stI .r15 8 0 8, stI .r15 0x10 0 8, stI .r15 0x18 0 8, ld .rsi .r12 0x10 5,
   ld .rax .r12 0x18 5, ld .rdx .r13 0 4, shlI, addRR, subRR, movC, cmpRR, cmovI, movR .rdi .r15]
/-- Offsets 0x6e to 0x7e: the arguments of `ssz_child_level`. -/
def childB : List Instr := [leaI .rbp .r14 8 4, movR .rdi .rbx, movR .rsi .r12, movR .rdx .r13, movR .rcx .rbp]
/-- Offsets 0x83 to 0x9a: the child work size, the arguments of `ssz_level_root`. -/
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
theorem l_root : listed ll 0x83 rootB = true := by decide +kernel
theorem l_callR : listed ll 0x9a [callR] = true := by decide +kernel
theorem l_zero : listed ll 0x9f [zeroD] = true := by decide +kernel
theorem l_leave : listed ll 0xa1 (leaveCode 0x8 4) = true := by decide +kernel
theorem l_ret : listed ll 0xaf [retI] = true := by decide +kernel

theorem member : ll ∈ routines := by simp [routines]

theorem size_eq : ll.bytes.size = 0xb0 := by decide +kernel

abbrev pcAt (link : Link) (j : Nat) : Val := pcOf ll link j

theorem callC_target (link : Link) :
    pcAt link 0x7e + BitVec.ofNat 64 5 + 0xfffffffffffffe7d = link.base + BitVec.ofNat 64 child_level.offset := by
  unfold pcAt pcOf
  rw [show ll.offset = 0x1570 from rfl, show child_level.offset = 0x1470 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem callR_target (link : Link) :
    pcAt link 0x9a + BitVec.ofNat 64 5 + 0x11 = link.base + BitVec.ofNat 64 level_root.offset := by
  unfold pcAt pcOf
  rw [show ll.offset = 0x1570 from rfl, show level_root.offset = 0x1620 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem jne_target (link : Link) : pcAt link 0x22 + BitVec.ofNat 64 2 + 0x4a = pcAt link 0x6e :=
  pcOf_jump ll link 0x22 2 0x6e 0x4a (by decide)

theorem jmp_target (link : Link) : pcAt link 0x6c + BitVec.ofNat 64 2 + 0x31 = pcAt link 0x9f :=
  pcOf_jump ll link 0x6c 2 0x9f 0x31 (by decide)

end Ssz.X86_64.ssz_level_leaf
