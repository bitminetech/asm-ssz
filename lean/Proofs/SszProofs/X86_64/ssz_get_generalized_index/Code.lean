import SszProofs.X86_64.Witness
import SszProofs.X86_64.Frame
import SszProofs.X86_64.ssz_get_generalized_index.Steps

/-! The instructions of `ssz_get_generalized_index` as decoded from the image, cut
into straight segments and the jumps between them. Offsets are from the routine
start (`0x1a10` in `.text`); each name gives the offset of its first byte. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64

abbrev gi : Routine := get_generalized_index

def ld (dst base : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.reg dst) (.mem {base := some base, disp := d}), len⟩
def st (base src : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some base, disp := d}) (.reg src), len⟩
def sti (base : GPR) (d v : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some base, disp := d}) (.imm v), len⟩
def addR (a b : GPR) : Instr := ⟨.bin .add .q (.reg a) (.reg b), 3⟩
def movR (a b : GPR) : Instr := ⟨.mov .q (.reg a) (.reg b), 3⟩
def cmpI (a : GPR) (v : Val) : Instr := ⟨.bin .cmp .q (.reg a) (.imm v), 4⟩
def cmpR (a b : GPR) : Instr := ⟨.bin .cmp .q (.reg a) (.reg b), 3⟩
def jc (c : Cc) (d : Val) (len : Nat) : Instr := ⟨.jcc c d, len⟩
def jm (d : Val) (len : Nat) : Instr := ⟨.jmp (.rel d), len⟩
def imul72 (a : GPR) : Instr := ⟨.imulr .q a (.reg a) (some 0x48), 4⟩
def testR (a : GPR) : Instr := ⟨.bin .test .q (.reg a) (.reg a), 3⟩
def orF : Instr := ⟨.bin .or .q (.mem {base := some .rsp, disp := 0x10}) (.reg .rax), 5⟩
def shrI (a : GPR) (n : BitVec 8) : Instr := ⟨.shift .shr .q (.reg a) (.imm8 n), 4⟩
def movD (a : GPR) (v : Val) (len : Nat) : Instr := ⟨.mov .d (.reg a) (.imm v), len⟩

/-- Offset 14: the locals and the loop registers. -/
def init : List Instr :=
  [st .rsp .rdx 0 4, ld .r12 .rdi 8 4, addR .r12 .rdi, ld .r13 .rdi 0x18 4, addR .r13 .rdi,
   ld .r14 .rdi 0x28 4, imul72 .r14, addR .r14 .r12, ld .r15 .rsi 8 4, addR .r15 .rsi, ld .rbx .rsi 0x10 4,
   ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩, movD .r8 1 6, ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩,
   sti .rsp 0x10 0 9]
/-- Offset 74 (label 1): the loop test. -/
def head : List Instr := [cmpR .rbp .rbx, jc .ae 0x166 6]
/-- Offset 83: the step, the packed test. -/
def h2 : List Instr := [⟨.mov .q (.reg .r10) (.mem {base := some .r15, index := some .rbp, scale := .s8, disp := 0}), 4⟩,
  testR .r9, jc .ne 0x16c 6]
/-- Offset 96: the kind, the basic test. -/
def h3 : List Instr := [ld .r11 .r14 0 3, cmpI .r11 2, jc .be 0x15f 6]
/-- Offset 109: the length step test. -/
def h4 : List Instr := [cmpI .r10 0xffffffffffffffff, jc .ne 0x39 2]
def h5 : List Instr := [cmpI .r11 4, jc .e 0x10 2]
def h6 : List Instr := [cmpI .r11 6, jc .e 0xa 2]
def h7 : List Instr := [cmpI .r11 8, jc .ne 0x14a 6]
/-- Offset 137 (label 2): the length step must be the last. -/
def lenA : List Instr := [⟨.lea .q .rax {base := some .rbp, disp := 1}, 4⟩, cmpR .rax .rbx, jc .ne 0x144 6]
/-- Offset 150: the right child. -/
def lenB : List Instr := [movR .rax .r8, shrI .rax 0x3f, orF,
  ⟨.lea .q .r8 {base := some .r8, index := some .r8, scale := .s1, disp := 1}, 5⟩, jm 0x10d 5]
/-- Offset 172 (label 10): chunks − 1. -/
def posA : List Instr := [ld .rax .r14 0x38 4, ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩,
  ⟨.bin .sub .q (.reg .rax) (.imm 1), 4⟩, jc .be 7 2]
/-- Offset 184: the depth from `bsr`. -/
def posB : List Instr := [⟨.bitcnt .bsr .q .rcx (.reg .rax), 4⟩, ⟨.un .inc .q (.reg .rcx), 3⟩]
/-- Offset 191 (label 11): the depth local, the length, the container test. -/
def posC : List Instr := [st .rsp .rcx 8 5, ld .rax .r14 8 4, cmpI .r11 9, jc .ne 0x26 2]
/-- Offset 206: the field bound. -/
def contA : List Instr := [cmpR .r10 .rax, jc .ae 0x10a 6]
/-- Offset 215: the field's node. -/
def contB : List Instr := [ld .rax .r14 0x10 4, addR .rax .r10, ⟨.shift .shl .q (.reg .rax) (.imm8 5), 4⟩,
  addR .rax .r13, ld .rdi .rax 0 3, imul72 .rdi, addR .rdi .r12, movR .rsi .r10, jm 0x6a 2]
/-- Offset 244 (label 20): the position bound. -/
def posD : List Instr := [cmpR .r10 .rax, jc .ae 0xeb 6]
def posE : List Instr := [cmpI .r11 3, jc .e 6 2]
def posF : List Instr := [cmpI .r11 4, jc .ne 0x12 2]
/-- Offset 265 (label 21): a byte leaf. -/
def bytesB : List Instr := [movR .rsi .r10, shrI .rsi 5, movD .r9 1 6, movR .rdi .r14, jm 0x43 2]
def posG : List Instr := [cmpI .r11 5, jc .e 6 2]
def posH : List Instr := [cmpI .r11 6, jc .ne 0x12 2]
/-- Offset 295 (label 23): a bit leaf. -/
def bitsB : List Instr := [movR .rsi .r10, shrI .rsi 8, movD .r9 1 6, movR .rdi .r14, jm 0x25 2]
/-- Offset 313 (label 24): the element node and its size. -/
def elemA : List Instr := [ld .rdi .r14 0x10 4, imul72 .rdi, addR .rdi .r12, movD .rax 0x20 5,
  ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 0}) (.imm 2), 4⟩, jc .a 4 2]
def elemB : List Instr := [ld .rax .rdi 0x18 4]
/-- Offset 339 (label 25): the leaf position × size / 32. -/
def elemC : List Instr := [⟨.muldiv .mul .q (.reg .r10), 3⟩, ⟨.dshift .shrd .q (.reg .rax) .rdx (.imm8 5), 5⟩,
  movR .rsi .rax]
/-- Offset 350 (label 50): the list test. -/
def lstA : List Instr := [cmpI .r11 8, jc .e 0xc 2]
def lstB : List Instr := [cmpI .r11 4, jc .e 6 2]
def lstC : List Instr := [cmpI .r11 6, jc .ne 0xf 2]
/-- Offset 368 (label 51): the data on the left of the length. -/
def lstD : List Instr := [movR .rax .r8, shrI .rax 0x3f, orF, ⟨.shift .shl .q (.reg .r8) (.imm8 1), 3⟩]
/-- Offset 383 (label 52): the depth test. -/
def depA : List Instr := [ld .r11 .rsp 8 5, testR .r11, jc .e 0x25 2]
/-- Offset 393: the shift by the depth and the overflow check. -/
def depB : List Instr := [movD .rcx 0x40 5, ⟨.bin .sub .d (.reg .rcx) (.reg .r11), 3⟩, movR .rax .r8,
  ⟨.shift .shr .q (.reg .rax) .cl, 3⟩, testR .rax, ⟨.setcc .ne (.reg .rax), 3⟩,
  ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩, orF, ⟨.mov .d (.reg .rcx) (.reg .r11), 3⟩,
  ⟨.shift .shl .q (.reg .r8) .cl, 3⟩, ⟨.bin .or .q (.reg .r8) (.reg .rsi), 3⟩]
/-- Offset 430 (label 53): the next type and step. -/
def nxt : List Instr := [movR .r14 .rdi, ⟨.un .inc .q (.reg .rbp), 3⟩, jm 0xfffffffffffffe91 5]
/-- Offset 441 (label 90): the 64-bit limit. -/
def fin : List Instr := [⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x10}) (.imm 0), 6⟩, jc .ne 0x2e 2]
/-- Offset 449: the index store and status 0. -/
def okB : List Instr := [ld .rdx .rsp 0 4, st .rdx .r8 0 3, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, jm 0x28 2]
/-- Offsets 460 to 495 (labels 81 to 86): the refusal codes. -/
def e81 : List Instr := [movD .rax 0x12 5, jm 0x21 2]
def e82 : List Instr := [movD .rax 0x13 5, jm 0x1a 2]
def e83 : List Instr := [movD .rax 0x14 5, jm 0x13 2]
def e84 : List Instr := [movD .rax 0x15 5, jm 0xc 2]
def e85 : List Instr := [movD .rax 0x16 5, jm 5 2]
def e86 : List Instr := [movD .rax 0x17 5]
def retI : Instr := ⟨.ret, 1⟩

theorem enter_listed : listed gi 0 (enterCode 0x28 4) = true := by decide +kernel
theorem init_listed : listed gi 14 init = true := by decide +kernel
theorem head_listed : listed gi 74 head = true := by decide +kernel
theorem h2_listed : listed gi 83 h2 = true := by decide +kernel
theorem h3_listed : listed gi 96 h3 = true := by decide +kernel
theorem h4_listed : listed gi 109 h4 = true := by decide +kernel
theorem h5_listed : listed gi 115 h5 = true := by decide +kernel
theorem h6_listed : listed gi 121 h6 = true := by decide +kernel
theorem h7_listed : listed gi 127 h7 = true := by decide +kernel
theorem lenA_listed : listed gi 137 lenA = true := by decide +kernel
theorem lenB_listed : listed gi 150 lenB = true := by decide +kernel
theorem posA_listed : listed gi 172 posA = true := by decide +kernel
theorem posB_listed : listed gi 184 posB = true := by decide +kernel
theorem posC_listed : listed gi 191 posC = true := by decide +kernel
theorem contA_listed : listed gi 206 contA = true := by decide +kernel
theorem contB_listed : listed gi 215 contB = true := by decide +kernel
theorem posD_listed : listed gi 244 posD = true := by decide +kernel
theorem posE_listed : listed gi 253 posE = true := by decide +kernel
theorem posF_listed : listed gi 259 posF = true := by decide +kernel
theorem bytesB_listed : listed gi 265 bytesB = true := by decide +kernel
theorem posG_listed : listed gi 283 posG = true := by decide +kernel
theorem posH_listed : listed gi 289 posH = true := by decide +kernel
theorem bitsB_listed : listed gi 295 bitsB = true := by decide +kernel
theorem elemA_listed : listed gi 313 elemA = true := by decide +kernel
theorem elemB_listed : listed gi 335 elemB = true := by decide +kernel
theorem elemC_listed : listed gi 339 elemC = true := by decide +kernel
theorem lstA_listed : listed gi 350 lstA = true := by decide +kernel
theorem lstB_listed : listed gi 356 lstB = true := by decide +kernel
theorem lstC_listed : listed gi 362 lstC = true := by decide +kernel
theorem lstD_listed : listed gi 368 lstD = true := by decide +kernel
theorem depA_listed : listed gi 383 depA = true := by decide +kernel
theorem depB_listed : listed gi 393 depB = true := by decide +kernel
theorem nxt_listed : listed gi 430 nxt = true := by decide +kernel
theorem fin_listed : listed gi 441 fin = true := by decide +kernel
theorem okB_listed : listed gi 449 okB = true := by decide +kernel
theorem e81_listed : listed gi 460 e81 = true := by decide +kernel
theorem e82_listed : listed gi 467 e82 = true := by decide +kernel
theorem e83_listed : listed gi 474 e83 = true := by decide +kernel
theorem e84_listed : listed gi 481 e84 = true := by decide +kernel
theorem e85_listed : listed gi 488 e85 = true := by decide +kernel
theorem e86_listed : listed gi 495 e86 = true := by decide +kernel
theorem leave_listed : listed gi 500 (leaveCode 0x28 4) = true := by decide +kernel
theorem ret_listed : listed gi 514 [retI] = true := by decide +kernel

theorem member : gi ∈ routines := by simp [routines]

theorem located : ∀ j, j < gi.bytes.size → routineAt (gi.offset + j) = some gi :=
  fun j hj => routineAt_member member j hj

theorem small : gi.offset + gi.bytes.size < 2 ^ 64 := by decide +kernel

theorem size_eq : gi.bytes.size = 515 := by decide +kernel

/-- The address of offset `j` of the routine. -/
def pcAt (link : Link) (j : Nat) : Val := link.base + BitVec.ofNat 64 (gi.offset + j)

theorem pc_next (link : Link) (j len : Nat) : pcAt link j + BitVec.ofNat 64 len = pcAt link (j + len) := by
  unfold pcAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

/-- A jump target inside the routine, as RIP arithmetic. -/
theorem pc_jump (link : Link) (j len t : Nat) (d : Val)
    (h : BitVec.ofNat 64 (gi.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (gi.offset + t)) :
    pcAt link j + BitVec.ofNat 64 len + d = pcAt link t := by
  unfold pcAt; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 _), h]

theorem pc_canonical (link : Link) (valid : link.Valid) (t : Nat) (ht : t < 515) :
    canonical (pcAt link t) = true :=
  valid.canonicalText _ (by have := routines_end gi member; rw [size_eq] at this; omega)

/-- A listed block runs from its start, given the per-state facts. -/
theorem block_run (link : Link) (j : Nat) (blk : List Instr) (ok : listed gi j blk = true) (s : Cpu)
    (pc : s.rip = pcAt link j) (straight : Straight link blk s) :
    ∃ tr, Run link s tr (runBlock blk s) ∧ tr.map Prod.snd = blk :=
  run_block_instrs link gi member blk j s
    (blockOk_of_straight link gi located small blk j s ok pc straight)

/-- One listed instruction. -/
theorem one_run (link : Link) (j : Nat) (i : Instr) (ok : listed gi j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem) :
    Run link s [(s.rip, i)] (X86.step i s) := by
  simp only [listed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨⟨dec, plain⟩, pos⟩, fits⟩, -⟩ := ok
  exact Run.local live text gi member j pc (by have := small; omega) (located j (by omega))
    (by rw [instrAt_plain link gi j plain]; exact dec) fits (.nil _)

end Ssz.X86_64.ssz_get_generalized_index
