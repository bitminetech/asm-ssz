import SszProofs.X86_64.MerkleRecPiece
import SszProofs.X86_64.MerkleRecMachines
import SszReference.Contract.ssz_build_proof

/-! The instructions of `ssz_build_proof` as decoded from the image (routine start `0xc90`
in `.text`, size `0x51d`), cut into straight blocks and the jumps and calls between them.
Each name gives the offset of its first byte (`b<off>` block, `j<off>` jump, `c<off>` call);
offsets are from the routine start. Generated from the object file by a script, then checked
by `listed` (decoding the image bytes) below.

Labels: 30 = 184, 31 = 275, 32 = 388, 33 = 403, 34 = 478, 35 = 497, 36 = 529, 37 = 558,
38 = 780, 67 = 715 ... (use the jump target theorems below for the exact numbers).
Calls: `ssz_value_level` at 241, `ssz_active_fields_word` at 396, `ssz_subtree_root` at 468, 709, 1071 and 1121,
`ssz_progressive_root` at 487 and 1132 (see the call target theorems), `ssz_child_level` at 853.
The `lea` at 160 is RIP-relative: it names the zero hash table at text offset `0x2620`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine MerkleRec

abbrev bp : Routine := build_proof

/-- Offsets 17 to 58. -/
def b17 : List Instr := [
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
/-- Offset 58. -/
def j58 : Instr := ⟨.jcc .e 0x4aa, 6⟩
/-- Offset 64. -/
def b64 : Instr := ⟨.bin .cmp .q (.reg .r15) (.imm 0x1), 4⟩
/-- Offset 68. -/
def j68 : Instr := ⟨.jcc .e 0x499, 6⟩
/-- Offsets 74 to 82. -/
def b74 : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 0x0}), 3⟩,
  ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r12, disp := 0x40}), 5⟩]
/-- Offset 82. -/
def j82 : Instr := ⟨.jcc .b 0x484, 6⟩
/-- Offsets 88 to 184. -/
def b88 : List Instr := [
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
  ⟨.lea .q .rax {disp := 0x18e9, ripRel := true}, 7⟩,
  ⟨.mov .q (.mem {base := some .rbx, disp := 0x28}) (.reg .rax), 4⟩,
  ⟨.bitcnt .bsr .q .rbp (.reg .r15), 4⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 9⟩]
/-- Offsets 184 to 241. -/
def b184 : List Instr := [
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
/-- Offset 241. -/
def c241 : Instr := ⟨.call (.rel 0xfffffffffffff2fa), 5⟩
/-- Offsets 246 to 275. -/
def b246 : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x70}), 5⟩,
  ⟨.lea .q .r13 {base := some .rax, disp := 0x100}, 7⟩,
  ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 0x0}), 3⟩,
  ⟨.bin .sub .q (.reg .rcx) (.imm 0x100), 7⟩,
  ⟨.mov .q (.mem {base := some .r13, disp := 0x0}) (.reg .rcx), 4⟩,
  ⟨.bin .xor .d (.reg .r14) (.reg .r14), 3⟩]
/-- Offsets 275 to 281. -/
def b275 : List Instr := [
  ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩,
  ⟨.bin .sub .q (.reg .rcx) (.reg .r14), 3⟩]
/-- Offset 281. -/
def j281 : Instr := ⟨.jcc .e 0x260, 6⟩
/-- Offset 287. -/
def b287 : Instr := ⟨.bin .cmp .q (.mem {base := some .r12, disp := 0x30}) (.imm 0x0), 6⟩
/-- Offset 293. -/
def j293 : Instr := ⟨.jcc .e 0xc6, 6⟩
/-- Offsets 299 to 332. -/
def b299 : List Instr := [
  ⟨.un .dec .q (.reg .rcx), 3⟩,
  ⟨.mov .q (.reg .rax) (.reg .r15), 3⟩,
  ⟨.shift .shr .q (.reg .rax) (.cl), 3⟩,
  ⟨.un .inc .q (.reg .r14), 3⟩,
  ⟨.mov .q (.reg .rdx) (.reg .rbp), 3⟩,
  ⟨.bin .sub .q (.reg .rdx) (.reg .r14), 3⟩,
  ⟨.shift .shl .q (.reg .rdx) (.imm8 0x5), 4⟩,
  ⟨.bin .add .q (.reg .rdx) (.mem {base := some .rsp, disp := 0x68}), 5⟩,
  ⟨.bin .add .q (.reg .rdx) (.imm 0x18), 4⟩,
  ⟨.bin .test .b (.reg .rax) (.imm 0x1), 2⟩]
/-- Offset 332. -/
def j332 : Instr := ⟨.jcc .ne 0x45, 2⟩
/-- Offset 334. -/
def b334 : Instr := ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 6⟩
/-- Offset 340. -/
def j340 : Instr := ⟨.jcc .e 0x97, 6⟩
/-- Offset 346. -/
def b346 : Instr := ⟨.bin .cmp .q (.mem {base := some .r12, disp := 0x30}) (.imm 0x1), 6⟩
/-- Offset 352. -/
def j352 : Instr := ⟨.jcc .ne 0x22, 2⟩
/-- Offsets 354 to 386. -/
def b354 : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 0x38}), 5⟩,
  ⟨.mov .q (.mem {base := some .rdx, disp := 0x0}) (.reg .rax), 3⟩,
  ⟨.mov .q (.mem {base := some .rdx, disp := 0x8}) (.imm 0x0), 8⟩,
  ⟨.mov .q (.mem {base := some .rdx, disp := 0x10}) (.imm 0x0), 8⟩,
  ⟨.mov .q (.mem {base := some .rdx, disp := 0x18}) (.imm 0x0), 8⟩]
/-- Offset 386. -/
def j386 : Instr := ⟨.jmp (.rel 0x6d), 2⟩
/-- Offsets 388 to 396. -/
def b388 : List Instr := [
  ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
  ⟨.mov .q (.reg .rsi) (.mem {base := some .r12, disp := 0x10}), 5⟩]
/-- Offset 396. -/
def c396 : Instr := ⟨.call (.rel 0xfffffffffffffa4f), 5⟩
/-- Offset 401. -/
def j401 : Instr := ⟨.jmp (.rel 0x5e), 2⟩
/-- Offset 403. -/
def b403 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
/-- Offset 406. -/
def j406 : Instr := ⟨.jcc .ne 0x355, 6⟩
/-- Offset 412. -/
def b412 : Instr := ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 6⟩
/-- Offset 418. -/
def j418 : Instr := ⟨.jcc .e 0x1d7, 6⟩
/-- Offsets 424 to 466. -/
def b424 : List Instr := [
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x20}) (.imm 0x0), 9⟩,
  ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 0x28}), 5⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x28}) (.reg .rax), 5⟩,
  ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩,
  ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
  ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩,
  ⟨.lea .q .rdx {base := some .rsp, disp := 0x20}, 5⟩,
  ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩,
  ⟨.bin .cmp .q (.mem {base := some .r12, disp := 0x28}) (.imm 0x40), 6⟩]
/-- Offset 466. -/
def j466 : Instr := ⟨.jcc .e 0xa, 2⟩
/-- Offset 468. -/
def c468 : Instr := ⟨.call (.rel 0xfffffffffffff6d7), 5⟩
/-- Offset 473. -/
def j473 : Instr := ⟨.jmp (.rel 0x1a1), 5⟩
/-- Offset 478. -/
def b478 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 0x28}) (.imm 0x0), 9⟩
/-- Offset 487. -/
def c487 : Instr := ⟨.call (.rel 0xfffffffffffff914), 5⟩
/-- Offset 492. -/
def j492 : Instr := ⟨.jmp (.rel 0x18e), 5⟩
/-- Offsets 497 to 523. -/
def b497 : List Instr := [
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x80}) (.imm 0x0), 12⟩,
  ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 0x28}), 5⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x58}) (.reg .rax), 5⟩,
  ⟨.bin .cmp .q (.reg .rax) (.imm 0x40), 4⟩]
/-- Offset 523. -/
def j523 : Instr := ⟨.jcc .e 0x1ad, 6⟩
/-- Offsets 529 to 558. -/
def b529 : List Instr := [
  ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩,
  ⟨.bin .sub .q (.reg .rax) (.reg .r14), 3⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x50}) (.reg .rax), 5⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x40}) (.imm 0x0), 9⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x48}) (.imm 0x0), 9⟩]
/-- Offsets 558 to 568. -/
def b558 : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x48}), 5⟩,
  ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 0x50}), 5⟩]
/-- Offset 568. -/
def j568 : Instr := ⟨.jcc .ae 0xce, 6⟩
/-- Offset 574. -/
def b574 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 0x58}), 5⟩
/-- Offset 579. -/
def j579 : Instr := ⟨.jcc .ae 0xc3, 6⟩
/-- Offsets 585 to 633. -/
def b585 : List Instr := [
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
  ⟨.un .inc .q (.reg .r14), 3⟩,
  ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 6⟩]
/-- Offset 633. -/
def j633 : Instr := ⟨.jcc .e 0xffffffffffffffb3, 2⟩
/-- Offsets 635 to 660. -/
def b635 : List Instr := [
  ⟨.bin .xor .q (.reg .rax) (.imm 0x1), 4⟩,
  ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 0x58}), 5⟩,
  ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rsp, disp := 0x48}), 5⟩,
  ⟨.shift .shl .q (.reg .rax) (.cl), 3⟩,
  ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 0x80}), 8⟩]
/-- Offset 660. -/
def j660 : Instr := ⟨.jcc .b 0x35, 2⟩
/-- Offsets 662 to 705. -/
def b662 : List Instr := [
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
/-- Offset 705. -/
def c705 : Instr := ⟨.call (.rel 0xfffffffffffff5ea), 5⟩
/-- Offset 710. -/
def j710 : Instr := ⟨.jmp (.rel 0xffffffffffffff63), 5⟩
/-- Offsets 715 to 775. -/
def b715 : List Instr := [
  ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
  ⟨.bin .sub .q (.reg .rsi) (.reg .r14), 3⟩,
  ⟨.shift .shl .q (.reg .rsi) (.imm8 0x5), 4⟩,
  ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rsp, disp := 0x68}), 5⟩,
  ⟨.bin .add .q (.reg .rsi) (.imm 0x18), 4⟩,
  ⟨.shift .shl .q (.reg .rcx) (.imm8 0x5), 4⟩,
  ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 0x28}), 4⟩,
  ⟨.bin .add .q (.reg .rdx) (.reg .rcx), 3⟩,
  ⟨.mov .q (.reg .r8) (.mem {base := some .rdx, disp := 0x0}), 3⟩,
  ⟨.mov .q (.reg .r9) (.mem {base := some .rdx, disp := 0x8}), 4⟩,
  ⟨.mov .q (.reg .r10) (.mem {base := some .rdx, disp := 0x10}), 4⟩,
  ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 0x18}), 4⟩,
  ⟨.mov .q (.mem {base := some .rsi, disp := 0x0}) (.reg .r8), 3⟩,
  ⟨.mov .q (.mem {base := some .rsi, disp := 0x8}) (.reg .r9), 4⟩,
  ⟨.mov .q (.mem {base := some .rsi, disp := 0x10}) (.reg .r10), 4⟩,
  ⟨.mov .q (.mem {base := some .rsi, disp := 0x18}) (.reg .r11), 4⟩]
/-- Offset 775. -/
def j775 : Instr := ⟨.jmp (.rel 0xffffffffffffff22), 5⟩
/-- Offsets 780 to 790. -/
def b780 : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x50}), 5⟩,
  ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 0x58}), 5⟩]
/-- Offset 790. -/
def j790 : Instr := ⟨.jcc .be 0x67, 2⟩
/-- Offset 792. -/
def b792 : Instr := ⟨.bin .cmp .q (.mem {base := some .r12, disp := 0x0}) (.imm 0x0), 5⟩
/-- Offset 797. -/
def j797 : Instr := ⟨.jcc .e 0x1d5, 6⟩
/-- Offsets 803 to 827. -/
def b803 : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x40}), 5⟩,
  ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 0x80}), 8⟩,
  ⟨.bin .sbb .q (.reg .rdx) (.reg .rdx), 3⟩,
  ⟨.bin .or .q (.reg .rax) (.reg .rdx), 3⟩,
  ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r12, disp := 0x8}), 5⟩]
/-- Offset 827. -/
def j827 : Instr := ⟨.jcc .ae 0x1be, 6⟩
/-- Offsets 833 to 853. -/
def b833 : List Instr := [
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x30}) (.reg .rax), 5⟩,
  ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
  ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩,
  ⟨.lea .q .rdx {base := some .rsp, disp := 0x30}, 5⟩,
  ⟨.lea .q .rcx {base := some .r13, disp := 0x8}, 4⟩]
/-- Offset 853. -/
def c853 : Instr := ⟨.call (.rel 0xfffffffffffff266), 5⟩
/-- Offset 858. -/
def b858 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
/-- Offset 861. -/
def j861 : Instr := ⟨.jcc .ne 0x1a8, 6⟩
/-- Offsets 867 to 890. -/
def b867 : List Instr := [
  ⟨.lea .q .r12 {base := some .r13, disp := 0x8}, 4⟩,
  ⟨.lea .q .rax {base := some .r12, disp := 0x60}, 5⟩,
  ⟨.mov .q (.reg .rcx) (.mem {base := some .r13, disp := 0x0}), 4⟩,
  ⟨.bin .sub .q (.reg .rcx) (.imm 0x68), 4⟩,
  ⟨.mov .q (.mem {base := some .rax, disp := 0x0}) (.reg .rcx), 3⟩,
  ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩]
/-- Offset 890. -/
def j890 : Instr := ⟨.jmp (.rel 0xfffffffffffffd94), 5⟩
/-- Offset 895. -/
def b895 : Instr := ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 6⟩
/-- Offset 901. -/
def j901 : Instr := ⟨.jcc .ne 0x14d, 6⟩
/-- Offsets 907 to 926. -/
def b907 : List Instr := [
  ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 0x68}), 5⟩,
  ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩,
  ⟨.shift .shl .q (.reg .rax) (.imm8 0x5), 4⟩,
  ⟨.bin .add .q (.reg .rax) (.imm 0x18), 4⟩,
  ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdx, disp := 0x0}), 3⟩]
/-- Offset 926. -/
def j926 : Instr := ⟨.jcc .a 0x138, 6⟩
/-- Offsets 932 to 953. -/
def b932 : List Instr := [
  ⟨.mov .q (.mem {base := some .rdx, disp := 0x8}) (.imm 0x18), 8⟩,
  ⟨.mov .q (.mem {base := some .rdx, disp := 0x10}) (.reg .rbp), 4⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x1), 9⟩]
/-- Offset 953. -/
def j953 : Instr := ⟨.jmp (.rel 0xfffffffffffffcfa), 5⟩
/-- Offset 958. -/
def b958 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 0x58}) (.imm 0x0), 9⟩
/-- Offsets 967 to 973. -/
def b967 : List Instr := [
  ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩,
  ⟨.bin .sub .q (.reg .rcx) (.reg .r14), 3⟩]
/-- Offset 973. -/
def j973 : Instr := ⟨.jcc .e 0xffffffffffffffb0, 2⟩
/-- Offsets 975 to 988. -/
def b975 : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x80}), 8⟩,
  ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r12, disp := 0x8}), 5⟩]
/-- Offset 988. -/
def j988 : Instr := ⟨.jcc .ae 0x124, 6⟩
/-- Offsets 994 to 1040. -/
def b994 : List Instr := [
  ⟨.un .dec .q (.reg .rcx), 3⟩,
  ⟨.mov .q (.reg .rax) (.reg .r15), 3⟩,
  ⟨.shift .shr .q (.reg .rax) (.cl), 3⟩,
  ⟨.un .inc .q (.reg .r14), 3⟩,
  ⟨.mov .q (.reg .r8) (.reg .rbp), 3⟩,
  ⟨.bin .sub .q (.reg .r8) (.reg .r14), 3⟩,
  ⟨.shift .shl .q (.reg .r8) (.imm8 0x5), 4⟩,
  ⟨.bin .add .q (.reg .r8) (.mem {base := some .rsp, disp := 0x68}), 5⟩,
  ⟨.bin .add .q (.reg .r8) (.imm 0x18), 4⟩,
  ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 0x58}), 5⟩,
  ⟨.mov .d (.reg .rdx) (.imm 0x1), 5⟩,
  ⟨.shift .shl .q (.reg .rdx) (.cl), 3⟩,
  ⟨.bin .test .b (.reg .rax) (.imm 0x1), 2⟩]
/-- Offset 1040. -/
def j1040 : Instr := ⟨.jcc .ne 0x64, 2⟩
/-- Offset 1042. -/
def b1042 : Instr := ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 6⟩
/-- Offset 1048. -/
def j1048 : Instr := ⟨.jcc .e 0xfffffffffffffdf3, 6⟩
/-- Offset 1054. -/
def b1054 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 0x40), 4⟩
/-- Offset 1058. -/
def j1058 : Instr := ⟨.jcc .b 0x24, 2⟩
/-- Offsets 1060 to 1091. -/
def b1060 : List Instr := [
  ⟨.mov .q (.mem {base := some .r8, disp := 0x0}) (.imm 0x0), 7⟩,
  ⟨.mov .q (.mem {base := some .r8, disp := 0x8}) (.imm 0x0), 8⟩,
  ⟨.mov .q (.mem {base := some .r8, disp := 0x10}) (.imm 0x0), 8⟩,
  ⟨.mov .q (.mem {base := some .r8, disp := 0x18}) (.imm 0x0), 8⟩]
/-- Offset 1091. -/
def j1091 : Instr := ⟨.jmp (.rel 0xfffffffffffffdc9), 5⟩
/-- Offsets 1096 to 1132. -/
def b1096 : List Instr := [
  ⟨.bin .add .q (.reg .rdx) (.mem {base := some .rsp, disp := 0x80}), 8⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x20}) (.reg .rdx), 5⟩,
  ⟨.bin .add .q (.reg .rcx) (.imm 0x2), 4⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x28}) (.reg .rcx), 5⟩,
  ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
  ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩,
  ⟨.lea .q .rdx {base := some .rsp, disp := 0x20}, 5⟩,
  ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩]
/-- Offset 1132. -/
def c1132 : Instr := ⟨.call (.rel 0xfffffffffffff68f), 5⟩
/-- Offset 1137. -/
def j1137 : Instr := ⟨.jmp (.rel 0xfffffffffffffd9b), 5⟩
/-- Offset 1142. -/
def b1142 : Instr := ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 6⟩
/-- Offset 1148. -/
def j1148 : Instr := ⟨.jcc .e 0x32, 2⟩
/-- Offsets 1150 to 1182. -/
def b1150 : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x80}), 8⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x20}) (.reg .rax), 5⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x28}) (.reg .rcx), 5⟩,
  ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
  ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩,
  ⟨.lea .q .rdx {base := some .rsp, disp := 0x20}, 5⟩,
  ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩]
/-- Offset 1182. -/
def c1182 : Instr := ⟨.call (.rel 0xfffffffffffff40d), 5⟩
/-- Offsets 1187 to 1200. -/
def b1187 : List Instr := [
  ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 0x58}), 5⟩,
  ⟨.mov .d (.reg .rdx) (.imm 0x1), 5⟩,
  ⟨.shift .shl .q (.reg .rdx) (.cl), 3⟩]
/-- Offsets 1200 to 1212. -/
def b1200 : List Instr := [
  ⟨.bin .add .q (.mem {base := some .rsp, disp := 0x80}) (.reg .rdx), 8⟩,
  ⟨.bin .cmp .q (.reg .rcx) (.imm 0x40), 4⟩]
/-- Offset 1212. -/
def j1212 : Instr := ⟨.jcc .b 0xc, 2⟩
/-- Offset 1214. -/
def b1214 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 0x80}) (.imm 0xffffffffffffffff), 12⟩
/-- Offsets 1226 to 1235. -/
def b1226 : List Instr := [
  ⟨.bin .add .q (.reg .rcx) (.imm 0x2), 4⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x58}) (.reg .rcx), 5⟩]
/-- Offset 1235. -/
def j1235 : Instr := ⟨.jmp (.rel 0xfffffffffffffeef), 5⟩
/-- Offset 1240. -/
def b1240 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
/-- Offset 1242. -/
def j1242 : Instr := ⟨.jmp (.rel 0x2f), 2⟩
/-- Offset 1244. -/
def b1244 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x1), 5⟩
/-- Offset 1249. -/
def j1249 : Instr := ⟨.jmp (.rel 0x28), 2⟩
/-- Offset 1251. -/
def b1251 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x1d), 5⟩
/-- Offset 1256. -/
def j1256 : Instr := ⟨.jmp (.rel 0x21), 2⟩
/-- Offset 1258. -/
def b1258 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x18), 5⟩
/-- Offset 1263. -/
def j1263 : Instr := ⟨.jmp (.rel 0x1a), 2⟩
/-- Offset 1265. -/
def b1265 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x19), 5⟩
/-- Offset 1270. -/
def j1270 : Instr := ⟨.jmp (.rel 0x13), 2⟩
/-- Offset 1272. -/
def b1272 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x1a), 5⟩
/-- Offset 1277. -/
def j1277 : Instr := ⟨.jmp (.rel 0xc), 2⟩
/-- Offset 1279. -/
def b1279 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x1b), 5⟩
/-- Offset 1284. -/
def j1284 : Instr := ⟨.jmp (.rel 0x5), 2⟩
/-- Offset 1286. -/
def b1286 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x20), 5⟩
/-- The final `ret`. -/
def retI : Instr := ⟨.ret, 1⟩

theorem l_enter : listed bp 0 (enterCode 0x98 7) = true := by decide +kernel
theorem l_b17 : listed bp 17 b17 = true := by decide +kernel
theorem l_j58 : listed bp 58 [j58] = true := by decide +kernel
theorem l_b64 : listed bp 64 [b64] = true := by decide +kernel
theorem l_j68 : listed bp 68 [j68] = true := by decide +kernel
theorem l_b74 : listed bp 74 b74 = true := by decide +kernel
theorem l_j82 : listed bp 82 [j82] = true := by decide +kernel
theorem l_b88 : listed bp 88 b88 = true := by decide +kernel
theorem l_b184 : listed bp 184 b184 = true := by decide +kernel
theorem l_c241 : listed bp 241 [c241] = true := by decide +kernel
theorem l_b246 : listed bp 246 b246 = true := by decide +kernel
theorem l_b275 : listed bp 275 b275 = true := by decide +kernel
theorem l_j281 : listed bp 281 [j281] = true := by decide +kernel
theorem l_b287 : listed bp 287 [b287] = true := by decide +kernel
theorem l_j293 : listed bp 293 [j293] = true := by decide +kernel
theorem l_b299 : listed bp 299 b299 = true := by decide +kernel
theorem l_j332 : listed bp 332 [j332] = true := by decide +kernel
theorem l_b334 : listed bp 334 [b334] = true := by decide +kernel
theorem l_j340 : listed bp 340 [j340] = true := by decide +kernel
theorem l_b346 : listed bp 346 [b346] = true := by decide +kernel
theorem l_j352 : listed bp 352 [j352] = true := by decide +kernel
theorem l_b354 : listed bp 354 b354 = true := by decide +kernel
theorem l_j386 : listed bp 386 [j386] = true := by decide +kernel
theorem l_b388 : listed bp 388 b388 = true := by decide +kernel
theorem l_c396 : listed bp 396 [c396] = true := by decide +kernel
theorem l_j401 : listed bp 401 [j401] = true := by decide +kernel
theorem l_b403 : listed bp 403 [b403] = true := by decide +kernel
theorem l_j406 : listed bp 406 [j406] = true := by decide +kernel
theorem l_b412 : listed bp 412 [b412] = true := by decide +kernel
theorem l_j418 : listed bp 418 [j418] = true := by decide +kernel
theorem l_b424 : listed bp 424 b424 = true := by decide +kernel
theorem l_j466 : listed bp 466 [j466] = true := by decide +kernel
theorem l_c468 : listed bp 468 [c468] = true := by decide +kernel
theorem l_j473 : listed bp 473 [j473] = true := by decide +kernel
theorem l_b478 : listed bp 478 [b478] = true := by decide +kernel
theorem l_c487 : listed bp 487 [c487] = true := by decide +kernel
theorem l_j492 : listed bp 492 [j492] = true := by decide +kernel
theorem l_b497 : listed bp 497 b497 = true := by decide +kernel
theorem l_j523 : listed bp 523 [j523] = true := by decide +kernel
theorem l_b529 : listed bp 529 b529 = true := by decide +kernel
theorem l_b558 : listed bp 558 b558 = true := by decide +kernel
theorem l_j568 : listed bp 568 [j568] = true := by decide +kernel
theorem l_b574 : listed bp 574 [b574] = true := by decide +kernel
theorem l_j579 : listed bp 579 [j579] = true := by decide +kernel
theorem l_b585 : listed bp 585 b585 = true := by decide +kernel
theorem l_j633 : listed bp 633 [j633] = true := by decide +kernel
theorem l_b635 : listed bp 635 b635 = true := by decide +kernel
theorem l_j660 : listed bp 660 [j660] = true := by decide +kernel
theorem l_b662 : listed bp 662 b662 = true := by decide +kernel
theorem l_c705 : listed bp 705 [c705] = true := by decide +kernel
theorem l_j710 : listed bp 710 [j710] = true := by decide +kernel
theorem l_b715 : listed bp 715 b715 = true := by decide +kernel
theorem l_j775 : listed bp 775 [j775] = true := by decide +kernel
theorem l_b780 : listed bp 780 b780 = true := by decide +kernel
theorem l_j790 : listed bp 790 [j790] = true := by decide +kernel
theorem l_b792 : listed bp 792 [b792] = true := by decide +kernel
theorem l_j797 : listed bp 797 [j797] = true := by decide +kernel
theorem l_b803 : listed bp 803 b803 = true := by decide +kernel
theorem l_j827 : listed bp 827 [j827] = true := by decide +kernel
theorem l_b833 : listed bp 833 b833 = true := by decide +kernel
theorem l_c853 : listed bp 853 [c853] = true := by decide +kernel
theorem l_b858 : listed bp 858 [b858] = true := by decide +kernel
theorem l_j861 : listed bp 861 [j861] = true := by decide +kernel
theorem l_b867 : listed bp 867 b867 = true := by decide +kernel
theorem l_j890 : listed bp 890 [j890] = true := by decide +kernel
theorem l_b895 : listed bp 895 [b895] = true := by decide +kernel
theorem l_j901 : listed bp 901 [j901] = true := by decide +kernel
theorem l_b907 : listed bp 907 b907 = true := by decide +kernel
theorem l_j926 : listed bp 926 [j926] = true := by decide +kernel
theorem l_b932 : listed bp 932 b932 = true := by decide +kernel
theorem l_j953 : listed bp 953 [j953] = true := by decide +kernel
theorem l_b958 : listed bp 958 [b958] = true := by decide +kernel
theorem l_b967 : listed bp 967 b967 = true := by decide +kernel
theorem l_j973 : listed bp 973 [j973] = true := by decide +kernel
theorem l_b975 : listed bp 975 b975 = true := by decide +kernel
theorem l_j988 : listed bp 988 [j988] = true := by decide +kernel
theorem l_b994 : listed bp 994 b994 = true := by decide +kernel
theorem l_j1040 : listed bp 1040 [j1040] = true := by decide +kernel
theorem l_b1042 : listed bp 1042 [b1042] = true := by decide +kernel
theorem l_j1048 : listed bp 1048 [j1048] = true := by decide +kernel
theorem l_b1054 : listed bp 1054 [b1054] = true := by decide +kernel
theorem l_j1058 : listed bp 1058 [j1058] = true := by decide +kernel
theorem l_b1060 : listed bp 1060 b1060 = true := by decide +kernel
theorem l_j1091 : listed bp 1091 [j1091] = true := by decide +kernel
theorem l_b1096 : listed bp 1096 b1096 = true := by decide +kernel
theorem l_c1132 : listed bp 1132 [c1132] = true := by decide +kernel
theorem l_j1137 : listed bp 1137 [j1137] = true := by decide +kernel
theorem l_b1142 : listed bp 1142 [b1142] = true := by decide +kernel
theorem l_j1148 : listed bp 1148 [j1148] = true := by decide +kernel
theorem l_b1150 : listed bp 1150 b1150 = true := by decide +kernel
theorem l_c1182 : listed bp 1182 [c1182] = true := by decide +kernel
theorem l_b1187 : listed bp 1187 b1187 = true := by decide +kernel
theorem l_b1200 : listed bp 1200 b1200 = true := by decide +kernel
theorem l_j1212 : listed bp 1212 [j1212] = true := by decide +kernel
theorem l_b1214 : listed bp 1214 [b1214] = true := by decide +kernel
theorem l_b1226 : listed bp 1226 b1226 = true := by decide +kernel
theorem l_j1235 : listed bp 1235 [j1235] = true := by decide +kernel
theorem l_b1240 : listed bp 1240 [b1240] = true := by decide +kernel
theorem l_j1242 : listed bp 1242 [j1242] = true := by decide +kernel
theorem l_b1244 : listed bp 1244 [b1244] = true := by decide +kernel
theorem l_j1249 : listed bp 1249 [j1249] = true := by decide +kernel
theorem l_b1251 : listed bp 1251 [b1251] = true := by decide +kernel
theorem l_j1256 : listed bp 1256 [j1256] = true := by decide +kernel
theorem l_b1258 : listed bp 1258 [b1258] = true := by decide +kernel
theorem l_j1263 : listed bp 1263 [j1263] = true := by decide +kernel
theorem l_b1265 : listed bp 1265 [b1265] = true := by decide +kernel
theorem l_j1270 : listed bp 1270 [j1270] = true := by decide +kernel
theorem l_b1272 : listed bp 1272 [b1272] = true := by decide +kernel
theorem l_j1277 : listed bp 1277 [j1277] = true := by decide +kernel
theorem l_b1279 : listed bp 1279 [b1279] = true := by decide +kernel
theorem l_j1284 : listed bp 1284 [j1284] = true := by decide +kernel
theorem l_b1286 : listed bp 1286 [b1286] = true := by decide +kernel
theorem l_leave : listed bp 1291 (leaveCode 0x98 7) = true := by decide +kernel
theorem l_retI : listed bp 1308 [retI] = true := by decide +kernel

theorem member : bp ∈ routines := by simp [routines]

theorem size_eq : bp.bytes.size = 1309 := by decide +kernel

abbrev pcAt (link : Link) (j : Nat) : Val := pcOf bp link j

theorem j58_target (link : Link) : pcAt link 58 + BitVec.ofNat 64 6 + 0x4aa = pcAt link 1258 :=
  pcOf_jump bp link 58 6 1258 0x4aa (by decide)
theorem j68_target (link : Link) : pcAt link 68 + BitVec.ofNat 64 6 + 0x499 = pcAt link 1251 :=
  pcOf_jump bp link 68 6 1251 0x499 (by decide)
theorem j82_target (link : Link) : pcAt link 82 + BitVec.ofNat 64 6 + 0x484 = pcAt link 1244 :=
  pcOf_jump bp link 82 6 1244 0x484 (by decide)
theorem j281_target (link : Link) : pcAt link 281 + BitVec.ofNat 64 6 + 0x260 = pcAt link 895 :=
  pcOf_jump bp link 281 6 895 0x260 (by decide)
theorem j293_target (link : Link) : pcAt link 293 + BitVec.ofNat 64 6 + 0xc6 = pcAt link 497 :=
  pcOf_jump bp link 293 6 497 0xc6 (by decide)
theorem j332_target (link : Link) : pcAt link 332 + BitVec.ofNat 64 2 + 0x45 = pcAt link 403 :=
  pcOf_jump bp link 332 2 403 0x45 (by decide)
theorem j340_target (link : Link) : pcAt link 340 + BitVec.ofNat 64 6 + 0x97 = pcAt link 497 :=
  pcOf_jump bp link 340 6 497 0x97 (by decide)
theorem j352_target (link : Link) : pcAt link 352 + BitVec.ofNat 64 2 + 0x22 = pcAt link 388 :=
  pcOf_jump bp link 352 2 388 0x22 (by decide)
theorem j386_target (link : Link) : pcAt link 386 + BitVec.ofNat 64 2 + 0x6d = pcAt link 497 :=
  pcOf_jump bp link 386 2 497 0x6d (by decide)
theorem j401_target (link : Link) : pcAt link 401 + BitVec.ofNat 64 2 + 0x5e = pcAt link 497 :=
  pcOf_jump bp link 401 2 497 0x5e (by decide)
theorem j406_target (link : Link) : pcAt link 406 + BitVec.ofNat 64 6 + 0x355 = pcAt link 1265 :=
  pcOf_jump bp link 406 6 1265 0x355 (by decide)
theorem j418_target (link : Link) : pcAt link 418 + BitVec.ofNat 64 6 + 0x1d7 = pcAt link 895 :=
  pcOf_jump bp link 418 6 895 0x1d7 (by decide)
theorem j466_target (link : Link) : pcAt link 466 + BitVec.ofNat 64 2 + 0xa = pcAt link 478 :=
  pcOf_jump bp link 466 2 478 0xa (by decide)
theorem j473_target (link : Link) : pcAt link 473 + BitVec.ofNat 64 5 + 0x1a1 = pcAt link 895 :=
  pcOf_jump bp link 473 5 895 0x1a1 (by decide)
theorem j492_target (link : Link) : pcAt link 492 + BitVec.ofNat 64 5 + 0x18e = pcAt link 895 :=
  pcOf_jump bp link 492 5 895 0x18e (by decide)
theorem j523_target (link : Link) : pcAt link 523 + BitVec.ofNat 64 6 + 0x1ad = pcAt link 958 :=
  pcOf_jump bp link 523 6 958 0x1ad (by decide)
theorem j568_target (link : Link) : pcAt link 568 + BitVec.ofNat 64 6 + 0xce = pcAt link 780 :=
  pcOf_jump bp link 568 6 780 0xce (by decide)
theorem j579_target (link : Link) : pcAt link 579 + BitVec.ofNat 64 6 + 0xc3 = pcAt link 780 :=
  pcOf_jump bp link 579 6 780 0xc3 (by decide)
theorem j633_target (link : Link) : pcAt link 633 + BitVec.ofNat 64 2 + 0xffffffffffffffb3 = pcAt link 558 :=
  pcOf_jump bp link 633 2 558 0xffffffffffffffb3 (by decide)
theorem j660_target (link : Link) : pcAt link 660 + BitVec.ofNat 64 2 + 0x35 = pcAt link 715 :=
  pcOf_jump bp link 660 2 715 0x35 (by decide)
theorem j710_target (link : Link) : pcAt link 710 + BitVec.ofNat 64 5 + 0xffffffffffffff63 = pcAt link 558 :=
  pcOf_jump bp link 710 5 558 0xffffffffffffff63 (by decide)
theorem j775_target (link : Link) : pcAt link 775 + BitVec.ofNat 64 5 + 0xffffffffffffff22 = pcAt link 558 :=
  pcOf_jump bp link 775 5 558 0xffffffffffffff22 (by decide)
theorem j790_target (link : Link) : pcAt link 790 + BitVec.ofNat 64 2 + 0x67 = pcAt link 895 :=
  pcOf_jump bp link 790 2 895 0x67 (by decide)
theorem j797_target (link : Link) : pcAt link 797 + BitVec.ofNat 64 6 + 0x1d5 = pcAt link 1272 :=
  pcOf_jump bp link 797 6 1272 0x1d5 (by decide)
theorem j827_target (link : Link) : pcAt link 827 + BitVec.ofNat 64 6 + 0x1be = pcAt link 1279 :=
  pcOf_jump bp link 827 6 1279 0x1be (by decide)
theorem j861_target (link : Link) : pcAt link 861 + BitVec.ofNat 64 6 + 0x1a8 = pcAt link 1291 :=
  pcOf_jump bp link 861 6 1291 0x1a8 (by decide)
theorem j890_target (link : Link) : pcAt link 890 + BitVec.ofNat 64 5 + 0xfffffffffffffd94 = pcAt link 275 :=
  pcOf_jump bp link 890 5 275 0xfffffffffffffd94 (by decide)
theorem j901_target (link : Link) : pcAt link 901 + BitVec.ofNat 64 6 + 0x14d = pcAt link 1240 :=
  pcOf_jump bp link 901 6 1240 0x14d (by decide)
theorem j926_target (link : Link) : pcAt link 926 + BitVec.ofNat 64 6 + 0x138 = pcAt link 1244 :=
  pcOf_jump bp link 926 6 1244 0x138 (by decide)
theorem j953_target (link : Link) : pcAt link 953 + BitVec.ofNat 64 5 + 0xfffffffffffffcfa = pcAt link 184 :=
  pcOf_jump bp link 953 5 184 0xfffffffffffffcfa (by decide)
theorem j973_target (link : Link) : pcAt link 973 + BitVec.ofNat 64 2 + 0xffffffffffffffb0 = pcAt link 895 :=
  pcOf_jump bp link 973 2 895 0xffffffffffffffb0 (by decide)
theorem j988_target (link : Link) : pcAt link 988 + BitVec.ofNat 64 6 + 0x124 = pcAt link 1286 :=
  pcOf_jump bp link 988 6 1286 0x124 (by decide)
theorem j1040_target (link : Link) : pcAt link 1040 + BitVec.ofNat 64 2 + 0x64 = pcAt link 1142 :=
  pcOf_jump bp link 1040 2 1142 0x64 (by decide)
theorem j1048_target (link : Link) : pcAt link 1048 + BitVec.ofNat 64 6 + 0xfffffffffffffdf3 = pcAt link 529 :=
  pcOf_jump bp link 1048 6 529 0xfffffffffffffdf3 (by decide)
theorem j1058_target (link : Link) : pcAt link 1058 + BitVec.ofNat 64 2 + 0x24 = pcAt link 1096 :=
  pcOf_jump bp link 1058 2 1096 0x24 (by decide)
theorem j1091_target (link : Link) : pcAt link 1091 + BitVec.ofNat 64 5 + 0xfffffffffffffdc9 = pcAt link 529 :=
  pcOf_jump bp link 1091 5 529 0xfffffffffffffdc9 (by decide)
theorem j1137_target (link : Link) : pcAt link 1137 + BitVec.ofNat 64 5 + 0xfffffffffffffd9b = pcAt link 529 :=
  pcOf_jump bp link 1137 5 529 0xfffffffffffffd9b (by decide)
theorem j1148_target (link : Link) : pcAt link 1148 + BitVec.ofNat 64 2 + 0x32 = pcAt link 1200 :=
  pcOf_jump bp link 1148 2 1200 0x32 (by decide)
theorem j1212_target (link : Link) : pcAt link 1212 + BitVec.ofNat 64 2 + 0xc = pcAt link 1226 :=
  pcOf_jump bp link 1212 2 1226 0xc (by decide)
theorem j1235_target (link : Link) : pcAt link 1235 + BitVec.ofNat 64 5 + 0xfffffffffffffeef = pcAt link 967 :=
  pcOf_jump bp link 1235 5 967 0xfffffffffffffeef (by decide)
theorem j1242_target (link : Link) : pcAt link 1242 + BitVec.ofNat 64 2 + 0x2f = pcAt link 1291 :=
  pcOf_jump bp link 1242 2 1291 0x2f (by decide)
theorem j1249_target (link : Link) : pcAt link 1249 + BitVec.ofNat 64 2 + 0x28 = pcAt link 1291 :=
  pcOf_jump bp link 1249 2 1291 0x28 (by decide)
theorem j1256_target (link : Link) : pcAt link 1256 + BitVec.ofNat 64 2 + 0x21 = pcAt link 1291 :=
  pcOf_jump bp link 1256 2 1291 0x21 (by decide)
theorem j1263_target (link : Link) : pcAt link 1263 + BitVec.ofNat 64 2 + 0x1a = pcAt link 1291 :=
  pcOf_jump bp link 1263 2 1291 0x1a (by decide)
theorem j1270_target (link : Link) : pcAt link 1270 + BitVec.ofNat 64 2 + 0x13 = pcAt link 1291 :=
  pcOf_jump bp link 1270 2 1291 0x13 (by decide)
theorem j1277_target (link : Link) : pcAt link 1277 + BitVec.ofNat 64 2 + 0xc = pcAt link 1291 :=
  pcOf_jump bp link 1277 2 1291 0xc (by decide)
theorem j1284_target (link : Link) : pcAt link 1284 + BitVec.ofNat 64 2 + 0x5 = pcAt link 1291 :=
  pcOf_jump bp link 1284 2 1291 0x5 (by decide)


theorem c241_target (link : Link) :
    pcAt link 241 + BitVec.ofNat 64 5 + 0xfffffffffffff2fa = link.base + BitVec.ofNat 64 value_level.offset := by
  unfold pcAt pcOf
  rw [show bp.offset = 0xc90 from rfl, show value_level.offset = 0x80 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem c396_target (link : Link) :
    pcAt link 396 + BitVec.ofNat 64 5 + 0xfffffffffffffa4f = link.base + BitVec.ofNat 64 active_fields_word.offset := by
  unfold pcAt pcOf
  rw [show bp.offset = 0xc90 from rfl, show active_fields_word.offset = 0x870 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem c468_target (link : Link) :
    pcAt link 468 + BitVec.ofNat 64 5 + 0xfffffffffffff6d7 = link.base + BitVec.ofNat 64 subtree_root.offset := by
  unfold pcAt pcOf
  rw [show bp.offset = 0xc90 from rfl, show subtree_root.offset = 0x540 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem c487_target (link : Link) :
    pcAt link 487 + BitVec.ofNat 64 5 + 0xfffffffffffff914 = link.base + BitVec.ofNat 64 progressive_root.offset := by
  unfold pcAt pcOf
  rw [show bp.offset = 0xc90 from rfl, show progressive_root.offset = 0x790 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem c705_target (link : Link) :
    pcAt link 705 + BitVec.ofNat 64 5 + 0xfffffffffffff5ea = link.base + BitVec.ofNat 64 subtree_root.offset := by
  unfold pcAt pcOf
  rw [show bp.offset = 0xc90 from rfl, show subtree_root.offset = 0x540 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem c853_target (link : Link) :
    pcAt link 853 + BitVec.ofNat 64 5 + 0xfffffffffffff266 = link.base + BitVec.ofNat 64 child_level.offset := by
  unfold pcAt pcOf
  rw [show bp.offset = 0xc90 from rfl, show child_level.offset = 0x250 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem c1132_target (link : Link) :
    pcAt link 1132 + BitVec.ofNat 64 5 + 0xfffffffffffff68f = link.base + BitVec.ofNat 64 progressive_root.offset := by
  unfold pcAt pcOf
  rw [show bp.offset = 0xc90 from rfl, show progressive_root.offset = 0x790 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem c1182_target (link : Link) :
    pcAt link 1182 + BitVec.ofNat 64 5 + 0xfffffffffffff40d = link.base + BitVec.ofNat 64 subtree_root.offset := by
  unfold pcAt pcOf
  rw [show bp.offset = 0xc90 from rfl, show subtree_root.offset = 0x540 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

/-- The RIP-relative `lea` at 160 names the zero hash table. -/
theorem zero_addr (link : Link) :
    pcAt link 160 + BitVec.ofNat 64 7 + 0x18e9 = link.base + BitVec.ofNat 64 zeroHashesOffset := by
  unfold pcAt pcOf
  rw [show bp.offset = 0xc90 from rfl, show zeroHashesOffset = 0x2620 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

/-! Sub-blocks of the merged blocks above. -/
/-- Offsets 299 to 330: the mixin turn up to the bit test. -/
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
/-- Offset 330. -/
def testA : Instr := ⟨.bin .test .b (.reg .rax) (.imm 0x1), 2⟩
/-- Offsets 585 to 627: the turn of the tree loop. -/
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
/-- Offset 627. -/
def passC : Instr := ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 6⟩
/-- Offsets 424 to 460: the range of the right end of the mixin. -/
def rightB : List Instr := [
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x20}) (.imm 0x0), 9⟩,
  ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 0x28}), 5⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 0x28}) (.reg .rax), 5⟩,
  ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩,
  ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
  ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩,
  ⟨.lea .q .rdx {base := some .rsp, disp := 0x20}, 5⟩,
  ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩]
/-- Offset 460: the depth test of the right end of the mixin. -/
def cmpS : Instr := ⟨.bin .cmp .q (.mem {base := some .r12, disp := 0x28}) (.imm 0x40), 6⟩
theorem l_mixB : listed bp 299 mixB = true := by decide +kernel
theorem l_testA : listed bp 330 [testA] = true := by decide +kernel
theorem l_turnB : listed bp 585 turnB = true := by decide +kernel
theorem l_passC : listed bp 627 [passC] = true := by decide +kernel
theorem l_rightB : listed bp 424 rightB = true := by decide +kernel
theorem l_cmpS : listed bp 460 [cmpS] = true := by decide +kernel

end Ssz.X86_64.ssz_build_proof
