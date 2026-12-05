import SszProofs.X86_64.ssz_hash_tree_root.Steps
import SszProofs.X86_64.ssz_encode_value.CallAdm

/-! The code shared by `ssz_serialize_size` and `ssz_serialize` on x86-64.

Both routines start with the same 191 bytes (ENTER 48, ROOT_NODE, the scratch size check,
SETUP_CTX, TOP_SLOT, the cursor word and the arguments of the measuring call); only the
`jb` displacement, the RIP-relative `lea` displacement and the call displacement differ.
`TopCode r` holds what the shared proof needs of a routine `r`: the listed blocks, the
offset `jE` of label 80 (`mov $1, %eax`), LEAVE 48 at `jE + 5`, `ret` at `jE + 19`, and
the three targets. `Site r j` is a call of `ssz_encode_value` at offset `j`. -/
namespace Ssz.X86_64.SerTop
open X86 Ssz.X86_64 Machine MerkleRec
open Ssz.X86_64.ssz_level_root (ld stR stI movR leaI cmpMI zeroD retI)
open Ssz.X86_64.ssz_hash_tree_root (preB slotB movE jmpI)

/-- The RIP-relative `lea` of SETUP_CTX with displacement `d`. -/
def leaZ (d : Val) : Instr := ⟨.lea .q .rax {disp := d, ripRel := true}, 7⟩

/-- Offsets 0x35 to 0x88: SETUP_CTX. -/
def ctxB (d : Val) : List Instr :=
  [leaI .rbx .rbp 0x60 4, ld .rax .rdi 8 4, ssz_hash_tree_root.addRR .rax .rdi, stR .rbx .rax 0 3,
   ld .rax .rdi 0x18 4, ssz_hash_tree_root.addRR .rax .rdi, stR .rbx .rax 8 4, stI .rbx 0x10 0 8,
   stI .rbx 0x18 0 8, leaI .rax .rbp 8 4, stR .rbx .rax 0x20 4, stI .rax 0 0x58 7, stI .rax 8 0x18 8,
   stI .rax 0x10 0x40 8, leaZ d, stR .rbx .rax 0x28 4]

def jbI (d : Val) : Instr := ⟨.jcc .b d, 6⟩

/-- Offset 0xa3: `movq $0, 32(%rsp)`, the cursor of the measuring call. -/
def curI : Instr := stI .rsp 0x20 0 9

/-- The four argument moves before a call of `ssz_encode_value`. -/
def argB : List Instr := [movR .rdi .rbx, movR .rsi .r12, movR .rdx .rsp, leaI .rcx .rsp 0x20 5]

def callI (d : Val) : Instr := ⟨.call (.rel d), 5⟩

/-- Offset 0xbf: `test %rax, %rax` after the measuring call. -/
def testI : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩

/-- Offset 0xc2: `jne` to LEAVE 48 with the status of a refusing call. -/
def jneI (d : Val) : Instr := ⟨.jcc .ne d, 2⟩

/-- A call of `ssz_encode_value` at offset `j` of `r` and the instruction after it. -/
structure Site (r : Routine) (j : Nat) where
  dc : Val
  nxt : Instr
  l_call : listed r j [callI dc] = true
  l_nxt : listed r (j + 5) [nxt] = true
  nr : Crypto.X86_64.isReturn nxt = false
  tgt : BitVec.ofNat 64 (r.offset + j) + BitVec.ofNat 64 5 + dc = BitVec.ofNat 64 (encode_value.offset + 0)
  lt : j + 5 < r.bytes.size

/-- The facts of a routine that starts like `ssz_serialize_size`. -/
structure TopCode (r : Routine) where
  member : r ∈ routines
  jE : Nat
  dj : Val
  dz : Val
  l_enter : listed r 0 (enterCode 0x38 4) = true
  l_pre : listed r 0x0e preB = true
  l_jb : listed r 0x2f [jbI dj] = true
  l_ctx : listed r 0x35 (ctxB dz) = true
  l_slot : listed r 0x88 slotB = true
  l_cur : listed r 0xa3 [curI] = true
  l_arg : listed r 0xac argB = true
  call : Site r 0xba
  dn : Val
  l_test : listed r 0xbf [testI] = true
  l_jne : listed r 0xc2 [jneI dn] = true
  l_err : listed r jE [movE] = true
  l_leave : listed r (jE + 5) (leaveCode 0x38 4) = true
  l_ret : listed r (jE + 19) [retI] = true
  size : r.bytes.size = jE + 20
  jb_t : BitVec.ofNat 64 (r.offset + 0x2f) + BitVec.ofNat 64 6 + dj = BitVec.ofNat 64 (r.offset + jE)
  zero_t : BitVec.ofNat 64 (r.offset + 0x7d) + BitVec.ofNat 64 7 + dz = BitVec.ofNat 64 zeroHashesOffset
  jne_t : BitVec.ofNat 64 (r.offset + 0xc2) + BitVec.ofNat 64 2 + dn = BitVec.ofNat 64 (r.offset + (jE + 5))

section
variable {r : Routine}

theorem jb_target (C : TopCode r) (link : Link) : pcOf r link 0x2f + BitVec.ofNat 64 6 + C.dj = pcOf r link C.jE :=
  pcOf_jump r link 0x2f 6 C.jE C.dj C.jb_t

theorem jne_target (C : TopCode r) (link : Link) : pcOf r link 0xc2 + BitVec.ofNat 64 2 + C.dn = pcOf r link (C.jE + 5) :=
  pcOf_jump r link 0xc2 2 (C.jE + 5) C.dn C.jne_t

theorem zero_addr (C : TopCode r) (link : Link) :
    pcOf r link 0x7d + BitVec.ofNat 64 7 + C.dz = link.base + BitVec.ofNat 64 zeroHashesOffset := by
  unfold pcOf
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 _), C.zero_t]

theorem call_target {j : Nat} (S : Site r j) (link : Link) :
    pcOf r link j + BitVec.ofNat 64 5 + S.dc = ssz_encode_value.pcAt link 0 := by
  unfold pcOf ssz_encode_value.pcAt
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 _), S.tgt]

end

/-! ## `ssz_serialize_size` -/

/-- Offsets 0xc4 to 0xd2 of `ssz_serialize_size`: the size word `24 + cursor.out`. -/
def sizeTail : List Instr :=
  [ld .rax .rsp 0x20 5, ⟨.bin .add .q (.reg .rax) (.imm 0x18), 4⟩, stR .r15 .rax 0 3]

def sizeCode : TopCode serialize_size where
  member := by simp [routines]
  jE := 212
  dj := 0x9f
  dz := 0xe7c
  l_enter := by decide +kernel
  l_pre := by decide +kernel
  l_jb := by decide +kernel
  l_ctx := by decide +kernel
  l_slot := by decide +kernel
  l_cur := by decide +kernel
  l_arg := by decide +kernel
  call := {
    dc := 0xfffffffffffffb71
    nxt := testI
    l_call := by decide +kernel
    l_nxt := by decide +kernel
    nr := rfl
    tgt := by decide
    lt := by decide +kernel }
  dn := 0x15
  l_test := by decide +kernel
  l_jne := by decide +kernel
  l_err := by decide +kernel
  l_leave := by decide +kernel
  l_ret := by decide +kernel
  size := by decide +kernel
  jb_t := by decide
  zero_t := by decide
  jne_t := by decide

theorem l_sizeTail : listed serialize_size 0xc4 sizeTail = true := by decide +kernel
theorem l_sizeZero : listed serialize_size 0xd0 [zeroD] = true := by decide +kernel
theorem l_sizeJmp : listed serialize_size 0xd2 [jmpI] = true := by decide +kernel

theorem sizeJmp_target (link : Link) : pcOf serialize_size link 0xd2 + BitVec.ofNat 64 2 + 5 = pcOf serialize_size link 0xd9 :=
  pcOf_jump serialize_size link 0xd2 2 0xd9 5 (by decide)

end Ssz.X86_64.SerTop
