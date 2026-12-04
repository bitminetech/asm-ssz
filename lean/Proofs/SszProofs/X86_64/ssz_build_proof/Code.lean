import SszProofs.X86_64.MerkleRecPiece
import SszProofs.X86_64.MerkleRecMachines
import SszProofs.X86_64.ssz_level_root.Code
import SszReference.Contract.ssz_build_proof

/-! The instructions of `ssz_build_proof` as decoded from the image (routine start `0x1c20`
in `.text`, size `0x33e`), by straight block, with offsets from the routine start.

Labels: 30 = 184, 31 = 275, 33 = 376, 35 = 443, 36 = 482, 38 = 621, 70 = 713, 79 = 768,
80 = 772, 81 = 779, 82 = 786, 83 = 793, 84 = 800, 85 = 807, 99 = 812 (LEAVE 128), `ret` at 829.
Calls: `ssz_value_level` at 241, `ssz_subtree_root` at 433 and 611, `ssz_child_level` at 680.
The `lea` at 160 is RIP-relative: it names the zero hash table at text offset `0x20f8`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine MerkleRec

abbrev bp : Routine := build_proof

/-- Offsets 17 to 58. -/
def argB : List Instr := [
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x60}) (.reg .rsi), 5⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x68}) (.reg .r8), 5⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x70}) (.reg .rcx), 5⟩,
  ⟨.mov .q (.reg .r15) (.mem {base := some .rdx, disp := 0x0}), 3⟩,
  ⟨.mov .q (.reg .r12) (.mem {base := some .rdi, disp := 0x28}), 4⟩,
  ⟨.imulr .q .r12 (.reg .r12) (some 0x48), 4⟩,
  ⟨.bin .add .q (.reg .r12) (.mem {base := some .rdi, disp := 0x8}), 4⟩,
  ⟨.bin .add .q (.reg .r12) (.reg .rdi), 3⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x78}) (.reg .r12), 5⟩,
  ⟨.bin .test .q (.reg .r15) (.reg .r15), 3⟩]
def jz82 : Instr := ⟨.jcc .e 0x2d2, 6⟩
def cmp1 : Instr := ⟨.bin .cmp .q (.reg .r15) (.imm 0x1), 4⟩
def je81 : Instr := ⟨.jcc .e 0x2c1, 6⟩
/-- Offsets 74 to 82. -/
def sizeB : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 0x0}), 3⟩,
  ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r12, disp := 0x40}), 5⟩]
def jb80 : Instr := ⟨.jcc .b 0x2ac, 6⟩
/-- Offsets 88 to 184. -/
def ctxB : List Instr := [
  ⟨.lea .q .rbx {base := some .rcx, disp := 0x60}, 4⟩,
  ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0x8}), 4⟩,
  ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩,
  ⟨.mov .q (.mem {base := some .rbx, disp := 0x0}) (.reg .rax), 3⟩,
  ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0x18}), 4⟩,
  ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩,
  ⟨.mov .q (.mem {base := some .rbx, disp := 0x8}) (.reg .rax), 4⟩,
  ⟨.mov .q (.mem {base := some .rbx, disp := 0x10}) (.imm 0x0), 8⟩,
  ⟨.mov .q (.mem {base := some .rbx, disp := 0x18}) (.imm 0x0), 8⟩,
  ⟨.lea .q .rax {base := some .rcx, disp := 0x8}, 4⟩,
  ⟨.mov .q (.mem {base := some .rbx, disp := 0x20}) (.reg .rax), 4⟩,
  ⟨.mov .q (.mem {base := some .rax, disp := 0x0}) (.imm 0x58), 7⟩,
  ⟨.mov .q (.mem {base := some .rax, disp := 0x8}) (.imm 0x18), 8⟩,
  ⟨.mov .q (.mem {base := some .rax, disp := 0x10}) (.imm 0x40), 8⟩,
  ⟨.lea .q .rax {disp := 0x431, ripRel := true}, 7⟩,
  ⟨.mov .q (.mem {base := some .rbx, disp := 0x28}) (.reg .rax), 4⟩,
  ⟨.bitcnt .bsr .q .rbp (.reg .r15), 4⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 9⟩]
/-- Offsets 184 to 241. -/
def slotB : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x60}), 5⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x0}) (.reg .rax), 4⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x8}) (.reg .rax), 5⟩,
  ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 0x78}), 5⟩,
  ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
  ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 0x18}) (.imm 0x0), 5⟩,
  ⟨.setcc .e (.reg .rax), 3⟩,
  ⟨.shift .shl .d (.reg .rax) (.imm8 0x1), 2⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x10}) (.reg .rax), 5⟩,
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x70}), 5⟩,
  ⟨.lea .q .r12 {base := some .rax, disp := 0xa0}, 7⟩,
  ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
  ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩,
  ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩]
def callV : Instr := ⟨.call (.rel 0xfffffffffffff5ca), 5⟩
/-- Offsets 246 to 275. -/
def workB : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x70}), 5⟩,
  ⟨.lea .q .r13 {base := some .rax, disp := 0x100}, 7⟩,
  ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 0x0}), 3⟩,
  ⟨.bin .sub .q (.reg .rcx) (.imm 0x100), 7⟩,
  ⟨.mov .q (.mem {base := some .r13, disp := 0x0}) (.reg .rcx), 4⟩,
  ⟨.bin .xor .d (.reg .r14) (.reg .r14), 3⟩]
/-- Offsets 275 to 281. -/
def tB : List Instr := [
  ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩,
  ⟨.bin .sub .q (.reg .rcx) (.reg .r14), 3⟩]
def je70a : Instr := ⟨.jcc .e 0x1aa, 6⟩
def mixT : Instr := ⟨.bin .cmp .q (.mem {base := some .r12, disp := 0x30}) (.imm 0x0), 6⟩
def je35a : Instr := ⟨.jcc .e 0x90, 6⟩
/-- Offsets 299 to 330. -/
def mixB : List Instr := [
  ⟨.un .dec .q (.reg .rcx), 3⟩,
  ⟨.mov .q (.reg .rax) (.reg .r15), 3⟩,
  ⟨.shift .shr .q (.reg .rax) (.cl), 3⟩,
  ⟨.un .inc .q (.reg .r14), 3⟩,
  ⟨.mov .q (.reg .rdx) (.reg .rbp), 3⟩,
  ⟨.bin .sub .q (.reg .rdx) (.reg .r14), 3⟩,
  ⟨.shift .shl .q (.reg .rdx) (.imm8 0x5), 4⟩,
  ⟨.bin .add .q (.reg .rdx) (.mem {base := some .rsp, disp := 0x68}), 5⟩,
  ⟨.bin .add .q (.reg .rdx) (.imm 0x18), 4⟩]
def testA : Instr := ⟨.bin .test .b (.reg .rax) (.imm 0x1), 2⟩
def jne33 : Instr := ⟨.jcc .ne 0x2a, 2⟩
def passA : Instr := ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 6⟩
def je35b : Instr := ⟨.jcc .e 0x65, 2⟩
/-- Offsets 342 to 374. -/
def lenB : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 0x38}), 5⟩,
  ⟨.mov .q (.mem {base := some .rdx, disp := 0x0}) (.reg .rax), 3⟩,
  ⟨.mov .q (.mem {base := some .rdx, disp := 0x8}) (.imm 0x0), 8⟩,
  ⟨.mov .q (.mem {base := some .rdx, disp := 0x10}) (.imm 0x0), 8⟩,
  ⟨.mov .q (.mem {base := some .rdx, disp := 0x18}) (.imm 0x0), 8⟩]
def jmp35 : Instr := ⟨.jmp (.rel 0x43), 2⟩
def testC : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
def jne83 : Instr := ⟨.jcc .ne 0x198, 6⟩
def passB : Instr := ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 6⟩
def je70b : Instr := ⟨.jcc .e 0x13c, 6⟩
/-- Offsets 397 to 433. -/
def rightB : List Instr := [
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x20}) (.imm 0x0), 9⟩,
  ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 0x28}), 5⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x28}) (.reg .rax), 5⟩,
  ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩,
  ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
  ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩,
  ⟨.lea .q .rdx {base := some .rsp, disp := 0x20}, 5⟩,
  ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩]
def callS1 : Instr := ⟨.call (.rel 0xfffffffffffff8ea), 5⟩
def jmp70 : Instr := ⟨.jmp (.rel 0x10e), 5⟩
/-- Offsets 443 to 482. -/
def treeB : List Instr := [
  ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩,
  ⟨.bin .sub .q (.reg .rax) (.reg .r14), 3⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x50}) (.reg .rax), 5⟩,
  ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 0x28}), 5⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x58}) (.reg .rax), 5⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x40}) (.imm 0x0), 9⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x48}) (.imm 0x0), 9⟩]
/-- Offsets 482 to 492. -/
def cmpT : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x48}), 5⟩,
  ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 0x50}), 5⟩]
def jae38a : Instr := ⟨.jcc .ae 0x7f, 2⟩
def cmpD : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 0x58}), 5⟩
def jae38b : Instr := ⟨.jcc .ae 0x78, 2⟩
/-- Offsets 501 to 543. -/
def turnB : List Instr := [
  ⟨.un .inc .q (.reg .rax), 3⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x48}) (.reg .rax), 5⟩,
  ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 0x50}), 5⟩,
  ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩,
  ⟨.mov .q (.reg .rdx) (.reg .r15), 3⟩,
  ⟨.shift .shr .q (.reg .rdx) (.cl), 3⟩,
  ⟨.bin .and .d (.reg .rdx) (.imm 0x1), 3⟩,
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x40}), 5⟩,
  ⟨.lea .q .rax {base := some .rdx, index := some .rax, scale := .s2, disp := 0x0}, 4⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x40}) (.reg .rax), 5⟩,
  ⟨.un .inc .q (.reg .r14), 3⟩]
def passC : Instr := ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 6⟩
def je36 : Instr := ⟨.jcc .e 0xffffffffffffffbb, 2⟩
/-- Offsets 551 to 611. -/
def sibB : List Instr := [
  ⟨.bin .xor .q (.reg .rax) (.imm 0x1), 4⟩,
  ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 0x58}), 5⟩,
  ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rsp, disp := 0x48}), 5⟩,
  ⟨.shift .shl .q (.reg .rax) (.cl), 3⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x20}) (.reg .rax), 5⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x28}) (.reg .rcx), 5⟩,
  ⟨.mov .q (.reg .r8) (.reg .rbp), 3⟩,
  ⟨.bin .sub .q (.reg .r8) (.reg .r14), 3⟩,
  ⟨.shift .shl .q (.reg .r8) (.imm8 0x5), 4⟩,
  ⟨.bin .add .q (.reg .r8) (.mem {base := some .rsp, disp := 0x68}), 5⟩,
  ⟨.bin .add .q (.reg .r8) (.imm 0x18), 4⟩,
  ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
  ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩,
  ⟨.lea .q .rdx {base := some .rsp, disp := 0x20}, 5⟩,
  ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩]
def callS2 : Instr := ⟨.call (.rel 0xfffffffffffff838), 5⟩
def jmp36 : Instr := ⟨.jmp (.rel 0xffffffffffffff75), 5⟩
/-- Offsets 621 to 631. -/
def leafB : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x50}), 5⟩,
  ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 0x58}), 5⟩]
def jbe70 : Instr := ⟨.jcc .be 0x50, 2⟩
def packT : Instr := ⟨.bin .cmp .q (.mem {base := some .r12, disp := 0x0}) (.imm 0x0), 5⟩
def je84 : Instr := ⟨.jcc .e 0x9c, 6⟩
/-- Offsets 644 to 654. -/
def gapB : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x40}), 5⟩,
  ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r12, disp := 0x8}), 5⟩]
def jae85 : Instr := ⟨.jcc .ae 0x93, 6⟩
/-- Offsets 660 to 680. -/
def childB : List Instr := [
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x30}) (.reg .rax), 5⟩,
  ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
  ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩,
  ⟨.lea .q .rdx {base := some .rsp, disp := 0x30}, 5⟩,
  ⟨.lea .q .rcx {base := some .r13, disp := 0x8}, 4⟩]
def callC : Instr := ⟨.call (.rel 0xfffffffffffff5a3), 5⟩
/-- Offsets 685 to 708. -/
def nextB : List Instr := [
  ⟨.lea .q .r12 {base := some .r13, disp := 0x8}, 4⟩,
  ⟨.lea .q .rax {base := some .r12, disp := 0x60}, 5⟩,
  ⟨.mov .q (.reg .rcx) (.mem {base := some .r13, disp := 0x0}), 4⟩,
  ⟨.bin .sub .q (.reg .rcx) (.imm 0x68), 4⟩,
  ⟨.mov .q (.mem {base := some .rax, disp := 0x0}) (.reg .rcx), 3⟩,
  ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩]
def jmp31 : Instr := ⟨.jmp (.rel 0xfffffffffffffe4a), 5⟩
def endT : Instr := ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 6⟩
def jne79 : Instr := ⟨.jcc .ne 0x2f, 2⟩
/-- Offsets 721 to 740. -/
def sizeE : List Instr := [
  ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 0x68}), 5⟩,
  ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩,
  ⟨.shift .shl .q (.reg .rax) (.imm8 0x5), 4⟩,
  ⟨.bin .add .q (.reg .rax) (.imm 0x18), 4⟩,
  ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdx, disp := 0x0}), 3⟩]
def ja80 : Instr := ⟨.jcc .a 0x1e, 2⟩
/-- Offsets 742 to 763. -/
def headB : List Instr := [
  ⟨.mov .q (.mem {base := some .rdx, disp := 0x8}) (.imm 0x18), 8⟩,
  ⟨.mov .q (.mem {base := some .rdx, disp := 0x10}) (.reg .rbp), 4⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x1), 9⟩]
def jmp30 : Instr := ⟨.jmp (.rel 0xfffffffffffffdb8), 5⟩
def ok0 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def j99a : Instr := ⟨.jmp (.rel 0x28), 2⟩
def e80 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x1), 5⟩
def j80 : Instr := ⟨.jmp (.rel 0x21), 2⟩
def e81 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x1d), 5⟩
def j81 : Instr := ⟨.jmp (.rel 0x1a), 2⟩
def e82 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x18), 5⟩
def j82 : Instr := ⟨.jmp (.rel 0x13), 2⟩
def e83 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x19), 5⟩
def j83 : Instr := ⟨.jmp (.rel 0xc), 2⟩
def e84 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x1a), 5⟩
def j84 : Instr := ⟨.jmp (.rel 0x5), 2⟩
def e85 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x1b), 5⟩

def retI : Instr := ⟨.ret, 1⟩

theorem l_enter : listed bp 0 (enterCode 0x88 7) = true := by decide +kernel
theorem l_argB : listed bp 17 argB = true := by decide +kernel
theorem l_jz82 : listed bp 58 [jz82] = true := by decide +kernel
theorem l_cmp1 : listed bp 64 [cmp1] = true := by decide +kernel
theorem l_je81 : listed bp 68 [je81] = true := by decide +kernel
theorem l_sizeB : listed bp 74 sizeB = true := by decide +kernel
theorem l_jb80 : listed bp 82 [jb80] = true := by decide +kernel
theorem l_ctxB : listed bp 88 ctxB = true := by decide +kernel
theorem l_slotB : listed bp 184 slotB = true := by decide +kernel
theorem l_callV : listed bp 241 [callV] = true := by decide +kernel
theorem l_workB : listed bp 246 workB = true := by decide +kernel
theorem l_tB : listed bp 275 tB = true := by decide +kernel
theorem l_je70a : listed bp 281 [je70a] = true := by decide +kernel
theorem l_mixT : listed bp 287 [mixT] = true := by decide +kernel
theorem l_je35a : listed bp 293 [je35a] = true := by decide +kernel
theorem l_mixB : listed bp 299 mixB = true := by decide +kernel
theorem l_testA : listed bp 330 [testA] = true := by decide +kernel
theorem l_jne33 : listed bp 332 [jne33] = true := by decide +kernel
theorem l_passA : listed bp 334 [passA] = true := by decide +kernel
theorem l_je35b : listed bp 340 [je35b] = true := by decide +kernel
theorem l_lenB : listed bp 342 lenB = true := by decide +kernel
theorem l_jmp35 : listed bp 374 [jmp35] = true := by decide +kernel
theorem l_testC : listed bp 376 [testC] = true := by decide +kernel
theorem l_jne83 : listed bp 379 [jne83] = true := by decide +kernel
theorem l_passB : listed bp 385 [passB] = true := by decide +kernel
theorem l_je70b : listed bp 391 [je70b] = true := by decide +kernel
theorem l_rightB : listed bp 397 rightB = true := by decide +kernel
theorem l_callS1 : listed bp 433 [callS1] = true := by decide +kernel
theorem l_jmp70 : listed bp 438 [jmp70] = true := by decide +kernel
theorem l_treeB : listed bp 443 treeB = true := by decide +kernel
theorem l_cmpT : listed bp 482 cmpT = true := by decide +kernel
theorem l_jae38a : listed bp 492 [jae38a] = true := by decide +kernel
theorem l_cmpD : listed bp 494 [cmpD] = true := by decide +kernel
theorem l_jae38b : listed bp 499 [jae38b] = true := by decide +kernel
theorem l_turnB : listed bp 501 turnB = true := by decide +kernel
theorem l_passC : listed bp 543 [passC] = true := by decide +kernel
theorem l_je36 : listed bp 549 [je36] = true := by decide +kernel
theorem l_sibB : listed bp 551 sibB = true := by decide +kernel
theorem l_callS2 : listed bp 611 [callS2] = true := by decide +kernel
theorem l_jmp36 : listed bp 616 [jmp36] = true := by decide +kernel
theorem l_leafB : listed bp 621 leafB = true := by decide +kernel
theorem l_jbe70 : listed bp 631 [jbe70] = true := by decide +kernel
theorem l_packT : listed bp 633 [packT] = true := by decide +kernel
theorem l_je84 : listed bp 638 [je84] = true := by decide +kernel
theorem l_gapB : listed bp 644 gapB = true := by decide +kernel
theorem l_jae85 : listed bp 654 [jae85] = true := by decide +kernel
theorem l_childB : listed bp 660 childB = true := by decide +kernel
theorem l_callC : listed bp 680 [callC] = true := by decide +kernel
theorem l_nextB : listed bp 685 nextB = true := by decide +kernel
theorem l_jmp31 : listed bp 708 [jmp31] = true := by decide +kernel
theorem l_endT : listed bp 713 [endT] = true := by decide +kernel
theorem l_jne79 : listed bp 719 [jne79] = true := by decide +kernel
theorem l_sizeE : listed bp 721 sizeE = true := by decide +kernel
theorem l_ja80 : listed bp 740 [ja80] = true := by decide +kernel
theorem l_headB : listed bp 742 headB = true := by decide +kernel
theorem l_jmp30 : listed bp 763 [jmp30] = true := by decide +kernel
theorem l_ok0 : listed bp 768 [ok0] = true := by decide +kernel
theorem l_j99a : listed bp 770 [j99a] = true := by decide +kernel
theorem l_e80 : listed bp 772 [e80] = true := by decide +kernel
theorem l_j80 : listed bp 777 [j80] = true := by decide +kernel
theorem l_e81 : listed bp 779 [e81] = true := by decide +kernel
theorem l_j81 : listed bp 784 [j81] = true := by decide +kernel
theorem l_e82 : listed bp 786 [e82] = true := by decide +kernel
theorem l_j82 : listed bp 791 [j82] = true := by decide +kernel
theorem l_e83 : listed bp 793 [e83] = true := by decide +kernel
theorem l_j83 : listed bp 798 [j83] = true := by decide +kernel
theorem l_e84 : listed bp 800 [e84] = true := by decide +kernel
theorem l_j84 : listed bp 805 [j84] = true := by decide +kernel
theorem l_e85 : listed bp 807 [e85] = true := by decide +kernel
theorem l_leave : listed bp 812 (leaveCode 0x88 7) = true := by decide +kernel
theorem l_ret : listed bp 829 [retI] = true := by decide +kernel

theorem member : bp ∈ routines := by simp [routines]

theorem size_eq : bp.bytes.size = 830 := by decide +kernel

abbrev pcAt (link : Link) (j : Nat) : Val := pcOf bp link j

theorem jz82_target (link : Link) : pcAt link 58 + BitVec.ofNat 64 6 + 0x2d2 = pcAt link 786 :=
  pcOf_jump bp link 58 6 786 0x2d2 (by decide)
theorem je81_target (link : Link) : pcAt link 68 + BitVec.ofNat 64 6 + 0x2c1 = pcAt link 779 :=
  pcOf_jump bp link 68 6 779 0x2c1 (by decide)
theorem jb80_target (link : Link) : pcAt link 82 + BitVec.ofNat 64 6 + 0x2ac = pcAt link 772 :=
  pcOf_jump bp link 82 6 772 0x2ac (by decide)
theorem je70a_target (link : Link) : pcAt link 281 + BitVec.ofNat 64 6 + 0x1aa = pcAt link 713 :=
  pcOf_jump bp link 281 6 713 0x1aa (by decide)
theorem je35a_target (link : Link) : pcAt link 293 + BitVec.ofNat 64 6 + 0x90 = pcAt link 443 :=
  pcOf_jump bp link 293 6 443 0x90 (by decide)
theorem jne33_target (link : Link) : pcAt link 332 + BitVec.ofNat 64 2 + 0x2a = pcAt link 376 :=
  pcOf_jump bp link 332 2 376 0x2a (by decide)
theorem je35b_target (link : Link) : pcAt link 340 + BitVec.ofNat 64 2 + 0x65 = pcAt link 443 :=
  pcOf_jump bp link 340 2 443 0x65 (by decide)
theorem jmp35_target (link : Link) : pcAt link 374 + BitVec.ofNat 64 2 + 0x43 = pcAt link 443 :=
  pcOf_jump bp link 374 2 443 0x43 (by decide)
theorem jne83_target (link : Link) : pcAt link 379 + BitVec.ofNat 64 6 + 0x198 = pcAt link 793 :=
  pcOf_jump bp link 379 6 793 0x198 (by decide)
theorem je70b_target (link : Link) : pcAt link 391 + BitVec.ofNat 64 6 + 0x13c = pcAt link 713 :=
  pcOf_jump bp link 391 6 713 0x13c (by decide)
theorem jmp70_target (link : Link) : pcAt link 438 + BitVec.ofNat 64 5 + 0x10e = pcAt link 713 :=
  pcOf_jump bp link 438 5 713 0x10e (by decide)
theorem jae38a_target (link : Link) : pcAt link 492 + BitVec.ofNat 64 2 + 0x7f = pcAt link 621 :=
  pcOf_jump bp link 492 2 621 0x7f (by decide)
theorem jae38b_target (link : Link) : pcAt link 499 + BitVec.ofNat 64 2 + 0x78 = pcAt link 621 :=
  pcOf_jump bp link 499 2 621 0x78 (by decide)
theorem je36_target (link : Link) : pcAt link 549 + BitVec.ofNat 64 2 + 0xffffffffffffffbb = pcAt link 482 :=
  pcOf_jump bp link 549 2 482 0xffffffffffffffbb (by decide)
theorem jmp36_target (link : Link) : pcAt link 616 + BitVec.ofNat 64 5 + 0xffffffffffffff75 = pcAt link 482 :=
  pcOf_jump bp link 616 5 482 0xffffffffffffff75 (by decide)
theorem jbe70_target (link : Link) : pcAt link 631 + BitVec.ofNat 64 2 + 0x50 = pcAt link 713 :=
  pcOf_jump bp link 631 2 713 0x50 (by decide)
theorem je84_target (link : Link) : pcAt link 638 + BitVec.ofNat 64 6 + 0x9c = pcAt link 800 :=
  pcOf_jump bp link 638 6 800 0x9c (by decide)
theorem jae85_target (link : Link) : pcAt link 654 + BitVec.ofNat 64 6 + 0x93 = pcAt link 807 :=
  pcOf_jump bp link 654 6 807 0x93 (by decide)
theorem jmp31_target (link : Link) : pcAt link 708 + BitVec.ofNat 64 5 + 0xfffffffffffffe4a = pcAt link 275 :=
  pcOf_jump bp link 708 5 275 0xfffffffffffffe4a (by decide)
theorem jne79_target (link : Link) : pcAt link 719 + BitVec.ofNat 64 2 + 0x2f = pcAt link 768 :=
  pcOf_jump bp link 719 2 768 0x2f (by decide)
theorem ja80_target (link : Link) : pcAt link 740 + BitVec.ofNat 64 2 + 0x1e = pcAt link 772 :=
  pcOf_jump bp link 740 2 772 0x1e (by decide)
theorem jmp30_target (link : Link) : pcAt link 763 + BitVec.ofNat 64 5 + 0xfffffffffffffdb8 = pcAt link 184 :=
  pcOf_jump bp link 763 5 184 0xfffffffffffffdb8 (by decide)
theorem j99a_target (link : Link) : pcAt link 770 + BitVec.ofNat 64 2 + 0x28 = pcAt link 812 :=
  pcOf_jump bp link 770 2 812 0x28 (by decide)
theorem j80_target (link : Link) : pcAt link 777 + BitVec.ofNat 64 2 + 0x21 = pcAt link 812 :=
  pcOf_jump bp link 777 2 812 0x21 (by decide)
theorem j81_target (link : Link) : pcAt link 784 + BitVec.ofNat 64 2 + 0x1a = pcAt link 812 :=
  pcOf_jump bp link 784 2 812 0x1a (by decide)
theorem j82_target (link : Link) : pcAt link 791 + BitVec.ofNat 64 2 + 0x13 = pcAt link 812 :=
  pcOf_jump bp link 791 2 812 0x13 (by decide)
theorem j83_target (link : Link) : pcAt link 798 + BitVec.ofNat 64 2 + 0xc = pcAt link 812 :=
  pcOf_jump bp link 798 2 812 0xc (by decide)
theorem j84_target (link : Link) : pcAt link 805 + BitVec.ofNat 64 2 + 0x5 = pcAt link 812 :=
  pcOf_jump bp link 805 2 812 0x5 (by decide)

theorem callV_target (link : Link) :
    pcAt link 241 + BitVec.ofNat 64 5 + 0xfffffffffffff5ca = link.base + BitVec.ofNat 64 value_level.offset := by
  unfold pcAt pcOf
  rw [show bp.offset = 0x1c20 from rfl, show value_level.offset = 0x12e0 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem callS1_target (link : Link) :
    pcAt link 433 + BitVec.ofNat 64 5 + 0xfffffffffffff8ea = link.base + BitVec.ofNat 64 subtree_root.offset := by
  unfold pcAt pcOf
  rw [show bp.offset = 0x1c20 from rfl, show subtree_root.offset = 0x16c0 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem callS2_target (link : Link) :
    pcAt link 611 + BitVec.ofNat 64 5 + 0xfffffffffffff838 = link.base + BitVec.ofNat 64 subtree_root.offset := by
  unfold pcAt pcOf
  rw [show bp.offset = 0x1c20 from rfl, show subtree_root.offset = 0x16c0 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem callC_target (link : Link) :
    pcAt link 680 + BitVec.ofNat 64 5 + 0xfffffffffffff5a3 = link.base + BitVec.ofNat 64 child_level.offset := by
  unfold pcAt pcOf
  rw [show bp.offset = 0x1c20 from rfl, show child_level.offset = 0x1470 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

/-- The RIP-relative `lea` at 160 names the zero hash table. -/
theorem zero_addr (link : Link) :
    pcAt link 160 + BitVec.ofNat 64 7 + 0x431 = link.base + BitVec.ofNat 64 zeroHashesOffset := by
  unfold pcAt pcOf
  rw [show bp.offset = 0x1c20 from rfl, show zeroHashesOffset = 0x20f8 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

end Ssz.X86_64.ssz_build_proof
