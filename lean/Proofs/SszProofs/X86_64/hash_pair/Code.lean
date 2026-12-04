import SszProofs.X86_64.Block

/-! The instructions of `ssz_hash_pair` as decoded from the image. -/
namespace Ssz.X86_64.hash_pair
open X86 Ssz.X86_64

def ld (dst base : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.reg dst) (.mem {base := some base, disp := d}), len⟩
def st (base src : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some base, disp := d}) (.reg src), len⟩

/-- ENTER 0, the `sha` pointer, COPY32 of `left` and of `right`, the arguments. -/
def pre : List Instr := [
  ⟨.push .q (.reg .rbx), 1⟩, ⟨.push .q (.reg .rbp), 1⟩, ⟨.push .q (.reg .r12), 2⟩,
  ⟨.push .q (.reg .r13), 2⟩, ⟨.push .q (.reg .r14), 2⟩, ⟨.push .q (.reg .r15), 2⟩,
  ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩,
  ld .rbx .rdi 0x20 4, ⟨.lea .q .rax {base := some .rbx, disp := 0x18}, 4⟩,
  ld .r8 .rsi 0 3, ld .r9 .rsi 8 4, ld .r10 .rsi 0x10 4, ld .r11 .rsi 0x18 4,
  st .rax .r8 0 3, st .rax .r9 8 4, st .rax .r10 0x10 4, st .rax .r11 0x18 4,
  ⟨.lea .q .rax {base := some .rax, disp := 0x20}, 4⟩,
  ld .r8 .rdx 0 3, ld .r9 .rdx 8 4, ld .r10 .rdx 0x10 4, ld .r11 .rdx 0x18 4,
  st .rax .r8 0 3, st .rax .r9 8 4, st .rax .r10 0x10 4, st .rax .r11 0x18 4,
  ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rcx), 3⟩]

def callOffset : Nat := 0x5c

def call (link : Link) : Instr :=
  ⟨.call (.rel ((fieldValue link (hash_pair.offset + callOffset + 1)).signExtend 64)), 5⟩

/-- XOR, LEAVE 0. -/
def post : List Instr := [
  ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩,
  ⟨.pop .q (.reg .r15), 2⟩, ⟨.pop .q (.reg .r14), 2⟩, ⟨.pop .q (.reg .r13), 2⟩,
  ⟨.pop .q (.reg .r12), 2⟩, ⟨.pop .q (.reg .rbp), 1⟩, ⟨.pop .q (.reg .rbx), 1⟩]

def postOffset : Nat := 0x61
def retOffset : Nat := 0x71

/-- Each listed instruction is the one the image holds at its offset. -/
def decodes (start : Nat) : List Instr → Bool
  | [] => true
  | i :: rest => decodeAt hash_pair.bytes start == some i && decodes (start + i.len) rest

theorem pre_decodes : decodes 0 pre = true := by decide +kernel
theorem post_decodes : decodes postOffset post = true := by decide +kernel
theorem call_decodes : (decodeAt hash_pair.bytes callOffset).map Instr.len = some 5 := by decide +kernel
theorem ret_decodes : decodeAt hash_pair.bytes retOffset = some ⟨.ret, 1⟩ := by decide +kernel
theorem call_field : hash_pair.offset + callOffset + 1 ∈ shaFields := by decide
theorem plain : ∀ j, j < hash_pair.bytes.size → j ≠ callOffset → hash_pair.offset + j + 1 ∉ shaFields := by
  decide +kernel

end Ssz.X86_64.hash_pair
