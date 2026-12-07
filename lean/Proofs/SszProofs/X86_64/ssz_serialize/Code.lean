import SszProofs.X86_64.ssz_serialize_size.Code

/-! The code of `ssz_serialize` on x86-64 past the shared head (`SerTop.TopCode`): after the
measuring call (offset 0xbf) the size check `24 + cursor.out` against `serialized.size`
(`ja` to label 80 at 262), the header words `offset = 24` and `count`, `ctx.write = 1`,
the cursor `serialized + 24`, the writing call at 0xfd, `xor`, `jmp` to label 90 (267). -/
namespace Ssz.X86_64.ssz_serialize
open X86 Ssz.X86_64 Machine MerkleRec SerTop
open Ssz.X86_64.ssz_level_root (ld stR stI movR leaI cmpMI zeroD retI)
open Ssz.X86_64.ssz_hash_tree_root (jmpI)

/-- Offsets 0xc4 to 0xd0: `r13 = cursor.out`, `rax = r13 + 24`, `cmp (%r15), %rax`. -/
def midB : List Instr :=
  [ld .r13 .rsp 0x20 5, leaI .rax .r13 0x18 4, ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r15, disp := 0}), 3⟩]

def jaI : Instr := ⟨.jcc .a 0x34, 2⟩

/-- Offsets 0xd2 to 0xef: the header words, `ctx.write = 1`, the cursor `serialized + 24`. -/
def hdrB : List Instr :=
  [stI .r15 8 0x18 8, stR .r15 .r13 0x10 4, stI .rbx 0x10 1 8, leaI .rax .r15 0x18 4, stR .rsp .rax 0x20 5]

/-- The writing call at 0xfd. -/
def site2 : Site serialize 0xfd where
  dc := 0xfffffffffffffa3e
  nxt := zeroD
  l_call := by decide +kernel
  l_nxt := by decide +kernel
  nr := rfl
  tgt := by decide
  lt := by decide +kernel

def serCode : TopCode serialize where
  member := by simp [routines]
  jE := 262
  dj := 0xd1
  dz := 0xd8c
  l_enter := by decide +kernel
  l_pre := by decide +kernel
  l_jb := by decide +kernel
  l_ctx := by decide +kernel
  l_slot := by decide +kernel
  l_cur := by decide +kernel
  l_arg := by decide +kernel
  call := {
    dc := 0xfffffffffffffa81
    nxt := testI
    l_call := by decide +kernel
    l_nxt := by decide +kernel
    nr := rfl
    tgt := by decide
    lt := by decide +kernel }
  dn := 0x47
  l_test := by decide +kernel
  l_jne := by decide +kernel
  l_err := by decide +kernel
  l_leave := by decide +kernel
  l_ret := by decide +kernel
  size := by decide +kernel
  jb_t := by decide
  zero_t := by decide
  jne_t := by decide

theorem l_mid : listed serialize 0xc4 midB = true := by decide +kernel
theorem l_ja : listed serialize 0xd0 [jaI] = true := by decide +kernel
theorem l_hdr : listed serialize 0xd2 hdrB = true := by decide +kernel
theorem l_arg2 : listed serialize 0xef argB = true := by decide +kernel
theorem l_zero : listed serialize 0x102 [zeroD] = true := by decide +kernel
theorem l_jmp : listed serialize 0x104 [jmpI] = true := by decide +kernel

theorem ja_target (link : Link) : pcOf serialize link 0xd0 + BitVec.ofNat 64 2 + 0x34 = pcOf serialize link 262 :=
  pcOf_jump serialize link 0xd0 2 262 0x34 (by decide)

theorem jmp_target (link : Link) : pcOf serialize link 0x104 + BitVec.ofNat 64 2 + 5 = pcOf serialize link 267 :=
  pcOf_jump serialize link 0x104 2 267 5 (by decide)

end Ssz.X86_64.ssz_serialize
