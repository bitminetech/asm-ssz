import SszProofs.X86_64.ssz_level_root.Code

/-! The instructions of `ssz_subtree_root` as decoded from the image (routine start `0x16c0`
in `.text`), by straight block, with the labels of the frontier loop:
- 0x00 ENTER 0x48; 0x0e pre block (range copied to RSP, RSP + 8; `out` at RSP + 0x10), `jb` at 0x38;
- 0x3a zero path (`lo ≥ count`: `out` := zero root of `depth`), `jmp` to label 90 at 0x6a;
- 0x6f leaf count `m` at RSP + 0x18 (cap 2^depth when depth < 64), frontier `F` in R14, node `h` in R15,
  leaf work at RSP + 0x30, its size field at 0xb5 when the level is not packed;
- 0xc7 label 20 (leaf loop, counter RBP), call of `ssz_level_leaf` at 0xf1; 0xff label 21 (merge loop,
  counter at RSP + 0x38), call of `ssz_hash_pair` at 0x11f; store of `h` into `F[j]` at 0x12b;
- 0x15e closing (`pending` at RSP + 0x28), 0x169 label 41 (counter RBP), calls of `ssz_hash_pair`
  at 0x1af and 0x1d2;
- 0x1dc the copy of `h` or `F[depth]` to `out`; 0x233 label 90 (zero, LEAVE 0x48), `ret` at 0x243. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (ld stR stI movR leaI cmpMI zeroD retI)

abbrev st : Routine := subtree_root

def bin (k : BinKind) (d s : GPR) : Instr := ⟨.bin k .q (.reg d) (.reg s), 3⟩
def binM (k : BinKind) (d b : GPR) (disp : Val) (len : Nat) : Instr :=
  ⟨.bin k .q (.reg d) (.mem {base := some b, disp := disp}), len⟩
def cmpRI (r : GPR) (v : Val) : Instr := ⟨.bin .cmp .q (.reg r) (.imm v), 4⟩
def shlI (r : GPR) : Instr := ⟨.shift .shl .q (.reg r) (.imm8 5), 4⟩
def shlCl (r : GPR) : Instr := ⟨.shift .shl .q (.reg r) .cl, 3⟩
def shrCl (r : GPR) : Instr := ⟨.shift .shr .q (.reg r) .cl, 3⟩
def incR (r : GPR) : Instr := ⟨.un .inc .q (.reg r), 3⟩
def incM (b : GPR) (d : Val) (len : Nat) : Instr := ⟨.un .inc .q (.mem {base := some b, disp := d}), len⟩
def leaX (dst b i : GPR) : Instr := ⟨.lea .q dst {base := some b, index := some i, scale := .s1}, 4⟩
def movD (dst : GPR) (v : Val) : Instr := ⟨.mov .d (.reg dst) (.imm v), 5⟩
def movRd (dst src : GPR) : Instr := ⟨.mov .d (.reg dst) (.reg src), 2⟩
def xorD (r : GPR) : Instr := ⟨.bin .xor .d (.reg r) (.reg r), 2⟩
def testAl : Instr := ⟨.bin .test .b (.reg .rax) (.imm 1), 2⟩
def cmova : Instr := ⟨.cmov .a .q .rax (.reg .rdx), 4⟩
def jcc (c : Cc) (d : Val) (len : Nat) : Instr := ⟨.jcc c d, len⟩
def jmp (d : Val) (len : Nat) : Instr := ⟨.jmp (.rel d), len⟩
def call (d : Val) : Instr := ⟨.call (.rel d), 5⟩

/-- Four 8-byte loads from `[src]` into R8 to R11 and four stores to `[dst]`. -/
def copy32 (src dst : GPR) (l0 : Nat) : List Instr :=
  [ld .r8 src 0 l0, ld .r9 src 8 4, ld .r10 src 0x10 4, ld .r11 src 0x18 4,
   stR dst .r8 0 3, stR dst .r9 8 4, stR dst .r10 0x10 4, stR dst .r11 0x18 4]

def preB : List Instr :=
  [movR .rbx .rdi, movR .r12 .rsi, ld .rax .rdx 0 3, stR .rsp .rax 0 4, ld .rax .rdx 8 4, stR .rsp .rax 8 5,
   movR .r13 .rcx, stR .rsp .r8 0x10 5, ld .rax .r12 8 5, ld .rcx .rsp 0 4, bin .cmp .rcx .rax]
def zeroB : List Instr :=
  [ld .rcx .rsp 8 5, shlI .rcx, binM .add .rcx .rbx 0x28 4, ld .rdx .rsp 0x10 5] ++ copy32 .rcx .rdx 3
def cntB : List Instr := [bin .sub .rax .rcx, ld .rcx .rsp 8 5, cmpRI .rcx 0x40]
def capB : List Instr := [movD .rdx 1, shlCl .rdx, bin .cmp .rax .rdx, cmova]
def workB : List Instr :=
  [stR .rsp .rax 0x18 5, leaI .r14 .r13 8 4, ld .rax .rsp 8 5, incR .rax, shlI .rax, leaX .r15 .r14 .rax,
   leaI .rax .r15 0x20 4, stR .rsp .rax 0x30 5, cmpMI .r12 0 0 5]
def sizeB : List Instr := [movR .rdx .rax, bin .sub .rdx .r13, ld .rcx .r13 0 4, bin .sub .rcx .rdx, stR .rax .rcx 0 3]
def leafB : List Instr :=
  [ld .rax .rsp 0 4, bin .add .rax .rbp, stR .rsp .rax 0x20 5, movR .rdi .rbx, movR .rsi .r12, leaI .rdx .rsp 0x20 5,
   ld .rcx .rsp 0x30 5, movR .r8 .r15]
def m21B : List Instr := [ld .rcx .rsp 0x38 5, movR .rax .rbp, shrCl .rax, testAl]
def mergeB : List Instr := [movR .rdi .rbx, shlI .rcx, leaX .rsi .r14 .rcx, movR .rdx .r15, movR .rcx .r15]
def storeB : List Instr := [ld .rcx .rsp 0x38 5, shlI .rcx, leaX .rdx .r14 .rcx] ++ copy32 .r15 .rdx 3 ++ [incR .rbp]
def c41B : List Instr := [ld .rax .rsp 0x18 5, movRd .rcx .rbp, shrCl .rax, testAl]
def c1B : List Instr := [movR .rsi .rbp, shlI .rsi, bin .add .rsi .r14, cmpMI .rsp 0x28 0 6]
def zjB : List Instr := [movR .rdx .rbp, shlI .rdx, binM .add .rdx .rbx 0x28 4, stI .rsp 0x28 1 9]
def c2B : List Instr :=
  [movR .rdi .rbx, movR .rsi .r15, movR .rdx .rbp, shlI .rdx, binM .add .rdx .rbx 0x28 4, movR .rcx .r15]
def outB : List Instr := [ld .rcx .rsp 8 5, shlI .rcx, bin .add .rcx .r14] ++ copy32 .rcx .rdx 3

theorem l_enter : listed st 0 (enterCode 0x48 4) = true := by decide +kernel
theorem l_pre : listed st 0x0e preB = true := by decide +kernel
theorem l_jb : listed st 0x38 [jcc .b 0x35 2] = true := by decide +kernel
theorem l_zero : listed st 0x3a zeroB = true := by decide +kernel
theorem l_jmpZ : listed st 0x6a [jmp 0x1c4 5] = true := by decide +kernel
theorem l_cnt : listed st 0x6f cntB = true := by decide +kernel
theorem l_jae : listed st 0x7b [jcc .ae 0xf 2] = true := by decide +kernel
theorem l_cap : listed st 0x7d capB = true := by decide +kernel
theorem l_work : listed st 0x8c workB = true := by decide +kernel
theorem l_je0 : listed st 0xb3 [jcc .e 0x10 2] = true := by decide +kernel
theorem l_size : listed st 0xb5 sizeB = true := by decide +kernel
theorem l_xor0 : listed st 0xc5 [xorD .rbp] = true := by decide +kernel
theorem l_cmp20 : listed st 0xc7 [binM .cmp .rbp .rsp 0x18 5] = true := by decide +kernel
theorem l_jae20 : listed st 0xcc [jcc .ae 0x8c 6] = true := by decide +kernel
theorem l_leaf : listed st 0xd2 leafB = true := by decide +kernel
theorem l_callL : listed st 0xf1 [call 0xfffffffffffffdba] = true := by decide +kernel
theorem l_j0 : listed st 0xf6 [stI .rsp 0x38 0 9] = true := by decide +kernel
theorem l_m21 : listed st 0xff m21B = true := by decide +kernel
theorem l_je21 : listed st 0x10c [jcc .e 0x1d 2] = true := by decide +kernel
theorem l_merge : listed st 0x10e mergeB = true := by decide +kernel
theorem l_callM : listed st 0x11f [call 0xfffffffffffffa7c] = true := by decide +kernel
theorem l_incJ : listed st 0x124 [incM .rsp 0x38 5] = true := by decide +kernel
theorem l_jmp21 : listed st 0x129 [jmp 0xffffffffffffffd4 2] = true := by decide +kernel
theorem l_store : listed st 0x12b storeB = true := by decide +kernel
theorem l_jmp20 : listed st 0x159 [jmp 0xffffffffffffff69 5] = true := by decide +kernel
theorem l_pend : listed st 0x15e [stI .rsp 0x28 0 9, xorD .rbp] = true := by decide +kernel
theorem l_cmp41 : listed st 0x169 [binM .cmp .rbp .rsp 8 5] = true := by decide +kernel
theorem l_jae41 : listed st 0x16e [jcc .ae 0x6c 2] = true := by decide +kernel
theorem l_c41 : listed st 0x170 c41B = true := by decide +kernel
theorem l_je41 : listed st 0x17c [jcc .e 0x38 2] = true := by decide +kernel
theorem l_c1 : listed st 0x17e c1B = true := by decide +kernel
theorem l_jneP : listed st 0x18e [jcc .ne 0x16 2] = true := by decide +kernel
theorem l_zj : listed st 0x190 zjB = true := by decide +kernel
theorem l_jmpP : listed st 0x1a4 [jmp 3 2] = true := by decide +kernel
theorem l_hP : listed st 0x1a6 [movR .rdx .r15] = true := by decide +kernel
theorem l_argP : listed st 0x1a9 [movR .rdi .rbx, movR .rcx .r15] = true := by decide +kernel
theorem l_callP : listed st 0x1af [call 0xfffffffffffff9ec] = true := by decide +kernel
theorem l_jmpP2 : listed st 0x1b4 [jmp 0x21 2] = true := by decide +kernel
theorem l_cmpQ : listed st 0x1b6 [cmpMI .rsp 0x28 0 6] = true := by decide +kernel
theorem l_jeQ : listed st 0x1bc [jcc .e 0x19 2] = true := by decide +kernel
theorem l_c2 : listed st 0x1be c2B = true := by decide +kernel
theorem l_callQ : listed st 0x1d2 [call 0xfffffffffffff9c9] = true := by decide +kernel
theorem l_inc41 : listed st 0x1d7 [incR .rbp] = true := by decide +kernel
theorem l_jmp41 : listed st 0x1da [jmp 0xffffffffffffff8d 2] = true := by decide +kernel
theorem l_fin : listed st 0x1dc [ld .rdx .rsp 0x10 5, cmpMI .rsp 0x28 0 6] = true := by decide +kernel
theorem l_jneF : listed st 0x1e7 [jcc .ne 0x2c 2] = true := by decide +kernel
theorem l_out : listed st 0x1e9 outB = true := by decide +kernel
theorem l_jmpF : listed st 0x213 [jmp 0x1e 2] = true := by decide +kernel
theorem l_outH : listed st 0x215 (copy32 .r15 .rdx 3) = true := by decide +kernel
theorem l_zeroE : listed st 0x233 [zeroD] = true := by decide +kernel
theorem l_leave : listed st 0x235 (leaveCode 0x48 4) = true := by decide +kernel
theorem l_ret : listed st 0x243 [retI] = true := by decide +kernel

theorem member : st ∈ routines := by simp [routines]

theorem size_eq : st.bytes.size = 0x244 := by decide +kernel

abbrev pcAt (link : Link) (j : Nat) : Val := pcOf st link j

end Ssz.X86_64.ssz_subtree_root
