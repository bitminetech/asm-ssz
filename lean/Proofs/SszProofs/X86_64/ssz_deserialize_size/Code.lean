import SszProofs.X86_64.ssz_hash_tree_root.Steps

/-! The code of `ssz_deserialize_size` and `ssz_deserialize` on x86-64 (hardened image:
`ssz_deserialize_size` at 0x1d00, 408 bytes; `ssz_deserialize` at 0x1ea0, 720 bytes).

Both routines start alike: ENTER 72 (six pushes and `sub $0x48, %rsp`), the arguments
(`serialized` in R13, `size` or `value` in R14, `scratch` in RBP), ROOT_NODE, the scratch size
check, SETUP_CTX and `xor %r15d, %r15d`; then the macro DE_TOP (offsets 0x8b to 0x189 in
`ssz_deserialize_size`). Every block is a list of instructions; `listed r j block` is checked
by the kernel against the image. The call is `call ssz_decode_value`. -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (ld stR stI movR leaI cmpMI zeroD retI)
open Ssz.X86_64.ssz_hash_tree_root (imulI addRM addRR cmpRM movE)

/-- The two routines. -/
abbrev dsz : Routine := deserialize_size
abbrev dsr : Routine := deserialize

def jbI (d : Val) : Instr := ⟨.jcc .b d, 6⟩
def leaZ (d : Val) : Instr := ⟨.lea .q .rax {disp := d, ripRel := true}, 7⟩
def jcc8 (c : Cc) (d : Val) : Instr := ⟨.jcc c d, 2⟩
def jcc32 (c : Cc) (d : Val) : Instr := ⟨.jcc c d, 6⟩
def jmp8 (d : Val) : Instr := ⟨.jmp (.rel d), 2⟩
def jmp32 (d : Val) : Instr := ⟨.jmp (.rel d), 5⟩
def callI (d : Val) : Instr := ⟨.call (.rel d), 5⟩
def cmpRI (r : GPR) (v : Val) : Instr := ⟨.bin .cmp .q (.reg r) (.imm v), 4⟩
def cmpRR (a b : GPR) : Instr := ⟨.bin .cmp .q (.reg a) (.reg b), 3⟩
def testRR (a : GPR) : Instr := ⟨.bin .test .q (.reg a) (.reg a), 3⟩
def movImmD (v : Val) : Instr := ⟨.mov .d (.reg .rax) (.imm v), 5⟩
def zeroR15 : Instr := ⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩
def subRR (a b : GPR) : Instr := ⟨.bin .sub .q (.reg a) (.reg b), 3⟩
def addRI8 (r : GPR) (v : Val) : Instr := ⟨.bin .add .q (.reg r) (.imm v), 4⟩

/-- Offsets 0x0e to 0x2f: the arguments (`serialized` R13, `size` R14, `scratch` RBP), ROOT_NODE,
the scratch size word, the compare. -/
def preD : List Instr :=
  [movR .r13 .rsi, movR .r14 .rcx, movR .rbp .rdx, ld .r12 .rdi 0x28 4, imulI, addRM .r12 .rdi 8 4,
   addRR .r12 .rdi, ld .rax .rbp 0 4, cmpRM]

/-- Offsets 0x35 to 0x88: SETUP_CTX. -/
def ctxD (d : Val) : List Instr :=
  [leaI .rbx .rbp 0x60 4, ld .rax .rdi 8 4, addRR .rax .rdi, stR .rbx .rax 0 3, ld .rax .rdi 0x18 4,
   addRR .rax .rdi, stR .rbx .rax 8 4, stI .rbx 0x10 0 8, stI .rbx 0x18 0 8, leaI .rax .rbp 8 4,
   stR .rbx .rax 0x20 4, stI .rax 0 0x58 7, stI .rax 8 0x18 8, stI .rax 0x10 0x40 8, leaZ d, stR .rbx .rax 0x28 4]

/-- Offsets 0x88 to 0xbd: `xor %r15d, %r15d`, then DE_TOP up to the test of `ssz_size`. -/
def topA : List Instr :=
  [zeroR15, ld .rsi .r13 8 4, addRR .rsi .r13, ld .rdx .r13 0x10 4,
   ⟨.lea .q .rax {base := some .rsi, index := some .rdx}, 4⟩, stR .rbx .rax 0x18 4, stR .rsp .rsi 0x20 5,
   stR .rsp .r15 0 4, stR .rsp .r15 8 5, stR .rsp .rdx 0x18 5, ld .rcx .r12 0 4, ld .rax .r12 0x18 5, testRR .rax]

/-- Offsets 0xbf to 0xe9 (fixed size): the kind and size checks. -/
def fixChk : List Instr :=
  [cmpRI .rcx 9, jcc8 .e 0x24, cmpRI .rcx 7, jcc8 .e 0x1e, cmpRR .rdx .rax, jcc8 .e 0x19, movImmD 5,
   cmpRI .rcx 3]

/-- The arguments of the call. -/
def argD : List Instr := [movR .rdi .rbx, movR .rsi .r12, movR .rdx .rsp, leaI .rcx .rsp 0x20 5]


/-- The fixed size call (0xe9): the form, `next`, the arguments. -/
def fixB : List Instr :=
  [stI .rsp 0x10 0 9, ld .rax .r12 0x20 5, addRR .rax .r15, stR .rsp .rax 0x28 5] ++ argD
/-- After the fixed size call: the status test. -/
def fixE : List Instr := [testRR .rax, jcc8 .ne 0x5c]
/-- After the fixed size call: the size of the value is `mem_size` (0x117). -/
def fixT : List Instr := [ld .rax .r12 0x20 5, stR .rsp .rax 0x30 5, jmp8 0x3e]
/-- The variable size call (0x123): the form 2 and the arguments. -/
def varB : List Instr := [stI .rsp 0x10 2 9] ++ argD
def varE : List Instr := [testRR .rax, jcc8 .ne 0x2f]
/-- After the variable size call: the size is `next - start`, then the kind test (0x144). -/
def varT : List Instr :=
  [ld .rax .rsp 0x28 5, subRR .rax .r15, stR .rsp .rax 0x30 5, ld .rcx .r12 0 4, cmpRI .rcx 4, jcc8 .e 0x16,
   cmpRI .rcx 6, jcc8 .e 0x10]
/-- The trailing bytes check (0x161). -/
def endB : List Instr :=
  [ld .rcx .rsp 0x20 5, movImmD 6, ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rbx, disp := 0x18}), 4⟩, jcc8 .ne 2]

/-- The code after the pre block that `ssz_deserialize_size` and `ssz_deserialize` share up to
the first DE_TOP, with the displacements `dj` (the size check), `dz` (the zero table). -/
theorem l_enter_s : listed dsz 0 (enterCode 0x48 4) = true := by decide +kernel
theorem l_pre_s : listed dsz 0x0e preD = true := by decide +kernel
theorem l_jb_s : listed dsz 0x2f [jbI 0x14f] = true := by decide +kernel
theorem l_ctx_s : listed dsz 0x35 (ctxD 0x3ec) = true := by decide +kernel
theorem l_top_s : listed dsz 0x88 topA = true := by decide +kernel
theorem l_je_s : listed dsz 0xbd [jcc8 .e 0x64] = true := by decide +kernel
theorem l_chk_s : listed dsz 0xbf fixChk = true := by decide +kernel
theorem l_jne5_s : listed dsz 0xd9 [jcc32 .ne 0x94] = true := by decide +kernel
theorem l_c28_s : listed dsz 0xdf [movImmD 0x1c, jmp32 0x8a] = true := by decide +kernel
theorem l_fixB_s : listed dsz 0xe9 fixB = true := by decide +kernel
theorem l_fixCall_s : listed dsz 0x10d [callI 0xfffffffffffff66e] = true := by decide +kernel
theorem l_fixE_s : listed dsz 0x112 fixE = true := by decide +kernel
theorem l_fixT_s : listed dsz 0x117 fixT = true := by decide +kernel
theorem l_varB_s : listed dsz 0x123 varB = true := by decide +kernel
theorem l_varCall_s : listed dsz 0x13a [callI 0xfffffffffffff641] = true := by decide +kernel
theorem l_varE_s : listed dsz 0x13f varE = true := by decide +kernel
theorem l_varT_s : listed dsz 0x144 varT = true := by decide +kernel
theorem l_end_s : listed dsz 0x161 endB = true := by decide +kernel
theorem l_zero_s : listed dsz 0x171 [zeroD, testRR .rax, jcc8 .ne 0x11] = true := by decide +kernel
theorem l_ok_s : listed dsz 0x178 [ld .rcx .rsp 0x30 5, stR .r14 .rcx 0 3, zeroD, jmp8 5, movE] = true := by decide +kernel
theorem l_leave_s : listed dsz 0x189 (leaveCode 0x48 4) = true := by decide +kernel
theorem l_ret_s : listed dsz 0x197 [retI] = true := by decide +kernel
theorem size_s : dsz.bytes.size = 0x198 := by decide +kernel

/-! ## `ssz_deserialize` -/

/-- Offsets 0x17c to 0x199: the value start, the size check for a variable-size type. -/
def sizeChk : List Instr :=
  [movR .rdi .r14, ⟨.bin .cmp .q (.mem {base := some .r12, disp := 0x18}) (.imm 0), 6⟩, jcc8 .ne 0x12,
   ld .rax .r14 0 3, ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 0x30}), 5⟩]
/-- The zeroing loops (0x195 to 0x1c7). -/
def zeroL : List Instr :=
  [addRI8 .rdi 8, ld .rdx .rsp 0x30 5, addRR .rdx .r14, movR .rax .rdx, subRR .rax .rdi, cmpRI .rax 8, jcc8 .b 0x0d,
   ⟨.mov .q (.mem {base := some .rdi}) (.imm 0), 7⟩, addRI8 .rdi 8, jmp8 0xffffffffffffffe7,
   cmpRR .rdi .rdx, jcc8 .ae 8, ⟨.mov .b (.mem {base := some .rdi}) (.imm 0), 3⟩, ⟨.un .inc .q (.reg .rdi), 3⟩,
   jmp8 0xfffffffffffffff3]
/-- Offsets 0x1c7 to 0x1d2: `ctx.write := 1` and the value start. -/
def wrB : List Instr := [stI .rbx 0x10 1 8, movR .r15 .r14]

theorem l_enter_r : listed dsr 0 (enterCode 0x48 4) = true := by decide +kernel
theorem l_pre_r : listed dsr 0x0e preD = true := by decide +kernel
theorem l_jb_r : listed dsr 0x2f [jbI 0x287] = true := by decide +kernel
theorem l_ctx_r : listed dsr 0x35 (ctxD 0x24c) = true := by decide +kernel
theorem l_top_r : listed dsr 0x88 topA = true := by decide +kernel
theorem l_je_r : listed dsr 0xbd [jcc8 .e 0x64] = true := by decide +kernel
theorem l_chk_r : listed dsr 0xbf fixChk = true := by decide +kernel
theorem l_jne5_r : listed dsr 0xd9 [jcc32 .ne 0x94] = true := by decide +kernel
theorem l_c28_r : listed dsr 0xdf [movImmD 0x1c, jmp32 0x8a] = true := by decide +kernel
theorem l_fixB_r : listed dsr 0xe9 fixB = true := by decide +kernel
theorem l_fixCall_r : listed dsr 0x10d [callI 0xfffffffffffff4ce] = true := by decide +kernel
theorem l_fixE_r : listed dsr 0x112 fixE = true := by decide +kernel
theorem l_fixT_r : listed dsr 0x117 fixT = true := by decide +kernel
theorem l_varB_r : listed dsr 0x123 varB = true := by decide +kernel
theorem l_varCall_r : listed dsr 0x13a [callI 0xfffffffffffff4a1] = true := by decide +kernel
theorem l_varE_r : listed dsr 0x13f varE = true := by decide +kernel
theorem l_varT_r : listed dsr 0x144 varT = true := by decide +kernel
theorem l_end_r : listed dsr 0x161 endB = true := by decide +kernel
theorem l_zero_r : listed dsr 0x171 [zeroD, testRR .rax, jcc32 .ne 0x145] = true := by decide +kernel
theorem l_sizeChk_r : listed dsr 0x17c sizeChk = true := by decide +kernel
theorem l_jb2_r : listed dsr 0x18f [jcc32 .b 0x127] = true := by decide +kernel
theorem l_zeroL_r : listed dsr 0x195 zeroL = true := by decide +kernel
theorem l_wr_r : listed dsr 0x1c7 wrB = true := by decide +kernel
theorem l_top2_r : listed dsr 0x1d2 topA.tail = true := by decide +kernel
theorem l_je2_r : listed dsr 0x204 [jcc8 .e 0x64] = true := by decide +kernel
theorem l_chk2_r : listed dsr 0x206 fixChk = true := by decide +kernel
theorem l_jne52_r : listed dsr 0x220 [jcc32 .ne 0x94] = true := by decide +kernel
theorem l_c282_r : listed dsr 0x226 [movImmD 0x1c, jmp32 0x8a] = true := by decide +kernel
theorem l_fixB2_r : listed dsr 0x230 fixB = true := by decide +kernel
theorem l_fixCall2_r : listed dsr 0x254 [callI 0xfffffffffffff387] = true := by decide +kernel
theorem l_fixE2_r : listed dsr 0x259 fixE = true := by decide +kernel
theorem l_fixT2_r : listed dsr 0x25e fixT = true := by decide +kernel
theorem l_varB2_r : listed dsr 0x26a varB = true := by decide +kernel
theorem l_varCall2_r : listed dsr 0x281 [callI 0xfffffffffffff35a] = true := by decide +kernel
theorem l_varE2_r : listed dsr 0x286 varE = true := by decide +kernel
theorem l_varT2_r : listed dsr 0x28b varT = true := by decide +kernel
theorem l_end2_r : listed dsr 0x2a8 endB = true := by decide +kernel
theorem l_zero2_r : listed dsr 0x2b8 [zeroD, jmp8 5, movE] = true := by decide +kernel
theorem l_leave_r : listed dsr 0x2c1 (leaveCode 0x48 4) = true := by decide +kernel
theorem l_ret_r : listed dsr 0x2cf [retI] = true := by decide +kernel
theorem size_r : dsr.bytes.size = 0x2d0 := by decide +kernel

end Ssz.X86_64.DeSer
