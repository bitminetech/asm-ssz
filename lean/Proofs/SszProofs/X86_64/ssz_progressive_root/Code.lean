import SszProofs.X86_64.ssz_level_root.Code

/-! The instructions of `ssz_progressive_root` as decoded from the image (routine start `0x790`
in `.text`), by straight block:
- 0x00 ENTER 0x48; 0x0e arguments and the range words (lo in RAX, depth in RCX, first depth at RSP + 0x10);
  0x26 the zero node into `out`; 0x45 the leaf count, `jae` at 0x4d to label 90 (0xc6);
- 0x4f the first loop (`cmp` with 64, `jae` at 0x53 to 0x71; 0x55 the level size and the leaves with
  data, `jbe` at 0x66 to 0x71; 0x68 the step, `jmp` at 0x6f to 0x4f);
- 0x71 lo and depth to RSP and RSP + 8; 0x7a the arguments of `ssz_subtree_root` (call at 0x8b, subtree
  root at RSP + 0x20); 0x90 the arguments of `ssz_hash_pair` (call at 0x9e);
- 0xa3 the depth, `cmp` with the first depth, `je` at 0xad to 0xc6; 0xaf one spine level up, `jmp` at
  0xc4 to 0x7a; 0xc6 zero, LEAVE 0x48, `ret` at 0xd6. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (ld stR stI movR leaI cmpMI zeroD retI)

abbrev pr : Routine := progressive_root

def bin (k : BinKind) (d s : GPR) : Instr := ⟨.bin k .q (.reg d) (.reg s), 3⟩
def cmpRI (r : GPR) (v : Val) : Instr := ⟨.bin .cmp .q (.reg r) (.imm v), 4⟩
def addRI (r : GPR) (v : Val) : Instr := ⟨.bin .add .q (.reg r) (.imm v), 4⟩
def subRI (r : GPR) (v : Val) : Instr := ⟨.bin .sub .q (.reg r) (.imm v), 4⟩
def binM (k : BinKind) (d b : GPR) (disp : Val) (len : Nat) : Instr :=
  ⟨.bin k .q (.reg d) (.mem {base := some b, disp := disp}), len⟩
def subMR (b : GPR) (s : GPR) : Instr := ⟨.bin .sub .q (.mem {base := some b}) (.reg s), 4⟩
def shlCl (r : GPR) : Instr := ⟨.shift .shl .q (.reg r) .cl, 3⟩
def movD (dst : GPR) (v : Val) : Instr := ⟨.mov .d (.reg dst) (.imm v), 5⟩
def jcc (c : Cc) (d : Val) : Instr := ⟨.jcc c d, 2⟩
def jmp (d : Val) : Instr := ⟨.jmp (.rel d), 2⟩
def callSub : Instr := ⟨.call (.rel 0xfffffffffffffd20), 5⟩
def callHash : Instr := ⟨.call (.rel 0xfffffffffffff7cd), 5⟩

def argB : List Instr :=
  [movR .rbx .rdi, movR .r12 .rsi, movR .r13 .rcx, movR .r14 .r8, ld .rax .rdx 0 3, ld .rcx .rdx 8 4,
   stR .rsp .rcx 0x10 5]
def zeroB : List Instr := [stI .r14 0 0 7, stI .r14 8 0 8, stI .r14 0x10 0 8, stI .r14 0x18 0 8]
def cntB : List Instr := [ld .rsi .r12 8 5, bin .cmp .rax .rsi]
def levB : List Instr := [movD .rdx 1, shlCl .rdx, movR .r8 .rsi, bin .sub .r8 .rax, bin .cmp .r8 .rdx]
def stepB : List Instr := [bin .add .rax .rdx, addRI .rcx 2]
def slotB : List Instr := [stR .rsp .rax 0 4, stR .rsp .rcx 8 5]
def subArgB : List Instr :=
  [movR .rdi .rbx, movR .rsi .r12, movR .rdx .rsp, movR .rcx .r13, leaI .r8 .rsp 0x20 5]
def hashArgB : List Instr := [movR .rdi .rbx, leaI .rsi .rsp 0x20 5, movR .rdx .r14, movR .rcx .r14]
def dB : List Instr := [ld .rcx .rsp 8 5, binM .cmp .rcx .rsp 0x10 5]
def upB : List Instr := [subRI .rcx 2, stR .rsp .rcx 8 5, movD .rdx 1, shlCl .rdx, subMR .rsp .rdx]

theorem l_enter : listed pr 0 (enterCode 0x48 4) = true := by decide +kernel
theorem l_arg : listed pr 0x0e argB = true := by decide +kernel
theorem l_zero : listed pr 0x26 zeroB = true := by decide +kernel
theorem l_cnt : listed pr 0x45 cntB = true := by decide +kernel
theorem l_jae0 : listed pr 0x4d [jcc .ae 0x77] = true := by decide +kernel
theorem l_cmp : listed pr 0x4f [cmpRI .rcx 0x40] = true := by decide +kernel
theorem l_jae1 : listed pr 0x53 [jcc .ae 0x1c] = true := by decide +kernel
theorem l_lev : listed pr 0x55 levB = true := by decide +kernel
theorem l_jbe : listed pr 0x66 [jcc .be 9] = true := by decide +kernel
theorem l_step : listed pr 0x68 stepB = true := by decide +kernel
theorem l_jmp1 : listed pr 0x6f [jmp 0xffffffffffffffde] = true := by decide +kernel
theorem l_slot : listed pr 0x71 slotB = true := by decide +kernel
theorem l_subArg : listed pr 0x7a subArgB = true := by decide +kernel
theorem l_callS : listed pr 0x8b [callSub] = true := by decide +kernel
theorem l_hashArg : listed pr 0x90 hashArgB = true := by decide +kernel
theorem l_callH : listed pr 0x9e [callHash] = true := by decide +kernel
theorem l_d : listed pr 0xa3 dB = true := by decide +kernel
theorem l_je : listed pr 0xad [jcc .e 0x17] = true := by decide +kernel
theorem l_up : listed pr 0xaf upB = true := by decide +kernel
theorem l_jmp2 : listed pr 0xc4 [jmp 0xffffffffffffffb4] = true := by decide +kernel
theorem l_zeroE : listed pr 0xc6 [zeroD] = true := by decide +kernel
theorem l_leave : listed pr 0xc8 (leaveCode 0x48 4) = true := by decide +kernel
theorem l_ret : listed pr 0xd6 [retI] = true := by decide +kernel

theorem member : pr ∈ routines := by simp [routines]

theorem size_eq : pr.bytes.size = 0xd7 := by decide +kernel

abbrev pcAt (link : Link) (j : Nat) : Val := pcOf pr link j

end Ssz.X86_64.ssz_progressive_root
