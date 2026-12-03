import SszProofs.X86_64.MerkleRecPiece
import SszProofs.X86_64.MerkleRecMachines
import SszProofs.X86_64.ssz_level_root.Code
import SszReference.Contract.ssz_hash_tree_root

/-! The instructions of `ssz_hash_tree_root` as decoded from the image (routine start
`0x1910` in `.text`), by straight block. The size check jumps to 0xe1 (label 80); label 90
(LEAVE 32) is at 0xe6. The calls go to `ssz_value_level` (`0x12e0`, at 0xb6) and
`ssz_level_root` (`0x1620`, at 0xd8). The `lea` at 0x7d is RIP-relative: it names the zero
hash table at text offset `0x20f8`. -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (ld stR stI movR leaI cmpMI zeroD retI)

abbrev htr : Routine := hash_tree_root

def imulI : Instr := ⟨.imulr .q .r12 (.reg .r12) (some 0x48), 4⟩
def addRM (a b : GPR) (d : Val) (len : Nat) : Instr := ⟨.bin .add .q (.reg a) (.mem {base := some b, disp := d}), len⟩
def addRR (a b : GPR) : Instr := ⟨.bin .add .q (.reg a) (.reg b), 3⟩
def cmpRM : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r12, disp := 0x40}), 5⟩
def jbI : Instr := ⟨.jcc .b 0xac, 6⟩
def leaZ : Instr := ⟨.lea .q .rax {disp := 0x764, ripRel := true}, 7⟩
def seteI : Instr := ⟨.setcc .e (.reg .rax), 3⟩
def shlD : Instr := ⟨.shift .shl .d (.reg .rax) (.imm8 1), 2⟩
def subI : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 0x100), 6⟩
def callV : Instr := ⟨.call (.rel 0xfffffffffffff915), 5⟩
def callR : Instr := ⟨.call (.rel 0xfffffffffffffc33), 5⟩
def jmpI : Instr := ⟨.jmp (.rel 5), 2⟩
def movE : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩

/-- Offsets 0x0e to 0x2f: the arguments, ROOT_NODE, the size word, the compare. -/
def preB : List Instr :=
  [movR .r14 .rsi, movR .r15 .rcx, movR .rbp .rdx, ld .r12 .rdi 0x28 4, imulI, addRM .r12 .rdi 8 4,
   addRR .r12 .rdi, ld .rax .rbp 0 4, cmpRM]
/-- Offsets 0x35 to 0x88: SETUP_CTX. -/
def ctxB : List Instr :=
  [leaI .rbx .rbp 0x60 4, ld .rax .rdi 8 4, addRR .rax .rdi, stR .rbx .rax 0 3, ld .rax .rdi 0x18 4,
   addRR .rax .rdi, stR .rbx .rax 8 4, stI .rbx 0x10 0 8, stI .rbx 0x18 0 8, leaI .rax .rbp 8 4,
   stR .rbx .rax 0x20 4, stI .rax 0 0x58 7, stI .rax 8 0x18 8, stI .rax 0x10 0x40 8, leaZ, stR .rbx .rax 0x28 4]
/-- Offsets 0x88 to 0xa3: TOP_SLOT. -/
def slotB : List Instr :=
  [stR .rsp .r14 0 4, stR .rsp .r14 8 5, zeroD, cmpMI .r12 0x18 0 6, seteI, shlD, stR .rsp .rax 0x10 5]
/-- Offsets 0xa3 to 0xb6: the arguments of `ssz_value_level`. -/
def argB : List Instr :=
  [leaI .r13 .rbp 0xa0 7, movR .rdi .rbx, movR .rsi .r12, movR .rdx .rsp, movR .rcx .r13]
/-- Offsets 0xbb to 0xd8: the work size word and the arguments of `ssz_level_root`. -/
def workB : List Instr :=
  [leaI .rdx .rbp 0x100 7, ld .rax .rbp 0 4, subI, stR .rdx .rax 0 3, movR .rdi .rbx, movR .rsi .r13,
   movR .rcx .r15]

theorem l_enter : listed htr 0 (enterCode 0x28 4) = true := by decide +kernel
theorem l_pre : listed htr 0x0e preB = true := by decide +kernel
theorem l_jb : listed htr 0x2f [jbI] = true := by decide +kernel
theorem l_ctx : listed htr 0x35 ctxB = true := by decide +kernel
theorem l_slot : listed htr 0x88 slotB = true := by decide +kernel
theorem l_arg : listed htr 0xa3 argB = true := by decide +kernel
theorem l_callV : listed htr 0xb6 [callV] = true := by decide +kernel
theorem l_work : listed htr 0xbb workB = true := by decide +kernel
theorem l_callR : listed htr 0xd8 [callR] = true := by decide +kernel
theorem l_zero : listed htr 0xdd [zeroD] = true := by decide +kernel
theorem l_jmp : listed htr 0xdf [jmpI] = true := by decide +kernel
theorem l_err : listed htr 0xe1 [movE] = true := by decide +kernel
theorem l_leave : listed htr 0xe6 (leaveCode 0x28 4) = true := by decide +kernel
theorem l_ret : listed htr 0xf4 [retI] = true := by decide +kernel

theorem member : htr ∈ routines := by simp [routines]

theorem size_eq : htr.bytes.size = 0xf5 := by decide +kernel

abbrev pcAt (link : Link) (j : Nat) : Val := pcOf htr link j

theorem callV_target (link : Link) :
    pcAt link 0xb6 + BitVec.ofNat 64 5 + 0xfffffffffffff915 = link.base + BitVec.ofNat 64 value_level.offset := by
  unfold pcAt pcOf
  rw [show htr.offset = 0x1910 from rfl, show value_level.offset = 0x12e0 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem callR_target (link : Link) :
    pcAt link 0xd8 + BitVec.ofNat 64 5 + 0xfffffffffffffc33 = link.base + BitVec.ofNat 64 level_root.offset := by
  unfold pcAt pcOf
  rw [show htr.offset = 0x1910 from rfl, show level_root.offset = 0x1620 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem jb_target (link : Link) : pcAt link 0x2f + BitVec.ofNat 64 6 + 0xac = pcAt link 0xe1 :=
  pcOf_jump htr link 0x2f 6 0xe1 0xac (by decide)

theorem jmp_target (link : Link) : pcAt link 0xdf + BitVec.ofNat 64 2 + 5 = pcAt link 0xe6 :=
  pcOf_jump htr link 0xdf 2 0xe6 5 (by decide)

/-- The RIP-relative `lea` names the zero hash table. -/
theorem zero_addr (link : Link) :
    pcAt link 0x7d + BitVec.ofNat 64 7 + 0x764 = link.base + BitVec.ofNat 64 zeroHashesOffset := by
  unfold pcAt pcOf
  rw [show htr.offset = 0x1910 from rfl, show zeroHashesOffset = 0x20f8 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

end Ssz.X86_64.ssz_hash_tree_root
