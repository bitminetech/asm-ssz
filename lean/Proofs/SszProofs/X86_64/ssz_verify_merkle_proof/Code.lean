import SszProofs.X86_64.Witness
import SszProofs.X86_64.Frame

/-! The instructions of `ssz_verify_merkle_proof` as decoded from the image, cut
into straight segments and the jumps between them. Offsets are from the routine
start (`0x11b0` in `.text`). -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64

abbrev vmp : Routine := verify_merkle_proof

def ld (dst base : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.reg dst) (.mem {base := some base, disp := d}), len⟩
def st (base src : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some base, disp := d}) (.reg src), len⟩
def sti (base : GPR) (d v : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some base, disp := d}) (.imm v), len⟩
def leaR (dst : GPR) (d : Val) : Instr := ⟨.lea .q dst {base := some .rsp, disp := d}, 5⟩

/-- COPY32 `dst`, `src`: four loads into R8 to R11, then four stores. 30 bytes. -/
def copy (dst src : GPR) : List Instr :=
  [ld .r8 src 0 3, ld .r9 src 8 4, ld .r10 src 0x10 4, ld .r11 src 0x18 4,
   st dst .r8 0 3, st dst .r9 8 4, st dst .r10 0x10 4, st dst .r11 0x18 4]

/-- Offset 17: load `gindex`, test it. -/
def chk1 : List Instr := [ld .r12 .rdx 0 3, ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩]
def jz1 : Instr := ⟨.jcc .e 0x152, 6⟩
/-- Offset 29: `bsr`, test the depth. -/
def chk2 : List Instr := [⟨.bitcnt .bsr .q .rax (.reg .r12), 4⟩, ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩]
def jz2 : Instr := ⟨.jcc .e 0x14c, 6⟩
/-- Offset 42: load the branch count, compare with the depth. -/
def chk3 : List Instr := [ld .rbp .rsi 0x10 4, ⟨.bin .cmp .q (.reg .rbp) (.reg .rax), 3⟩]
def jne3 : Instr := ⟨.jcc .ne 0x146, 6⟩
/-- Offset 55: node pointer, root and valid pointers, the leaf copy, the header, level 0. -/
def init : List Instr :=
  [ld .rbx .rsi 8 4, ⟨.bin .add .q (.reg .rbx) (.reg .rsi), 3⟩, ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .r14) (.reg .r8), 3⟩, leaR .rax 0x58] ++ copy .rax .rdi ++
  [sti .rsp 0 0x58 8, sti .rsp 8 0x18 9, sti .rsp 0x10 0x40 9, ⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩]
/-- Offset 132: the loop test. -/
def cmpL : Instr := ⟨.bin .cmp .q (.reg .r15) (.reg .rbp), 3⟩
def jae5 : Instr := ⟨.jcc .ae 0xa8, 6⟩
/-- Offset 141: the three local pointers and the bit test. -/
def sel : List Instr := [leaR .rax 0x18, leaR .rdx 0x38, leaR .rsi 0x58, ⟨.bit .bt .q (.reg .r12) (.reg .r15), 4⟩]
def jnc : Instr := ⟨.jcc .ae 0x3e, 2⟩
/-- Offset 162: bit set, the branch node on the left. -/
def copyL : List Instr := copy .rax .rbx ++ copy .rdx .rsi
def jmpL : Instr := ⟨.jmp (.rel 0x3c), 2⟩
/-- Offset 224: bit clear, the branch node on the right. -/
def copyR : List Instr := copy .rax .rsi ++ copy .rdx .rbx
/-- Offset 284: the `crypto_sha256` arguments. -/
def prep : List Instr := [⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩, leaR .rsi 0x58]
def callOffset : Nat := 292
def call (link : Link) : Instr :=
  ⟨.call (.rel ((fieldValue link (vmp.offset + callOffset + 1)).signExtend 64)), 5⟩
/-- Offset 297: the next branch node and level. -/
def next : List Instr := [⟨.bin .add .q (.reg .rbx) (.imm 0x20), 4⟩, ⟨.un .inc .q (.reg .r15), 3⟩]
def jmpB : Instr := ⟨.jmp (.rel 0xffffffffffffff4f), 5⟩
/-- Offset 309: compare the node with `root`, write `valid`, status 0. -/
def cmpB : List Instr :=
  [ld .rax .rsp 0x58 5, ⟨.bin .xor .q (.reg .rax) (.mem {base := some .r13, disp := 0}), 4⟩,
   ld .rcx .rsp 0x60 5, ⟨.bin .xor .q (.reg .rcx) (.mem {base := some .r13, disp := 8}), 4⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩,
   ld .rcx .rsp 0x68 5, ⟨.bin .xor .q (.reg .rcx) (.mem {base := some .r13, disp := 0x10}), 4⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩,
   ld .rcx .rsp 0x70 5, ⟨.bin .xor .q (.reg .rcx) (.mem {base := some .r13, disp := 0x18}), 4⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩,
   ⟨.setcc .e (.reg .rax), 3⟩, ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩, st .r14 .rax 0 3,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]
def jmpOk : Instr := ⟨.jmp (.rel 0x13), 2⟩
def e81 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x18), 5⟩
def j81 : Instr := ⟨.jmp (.rel 0xc), 2⟩
def e82 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x1d), 5⟩
def j82 : Instr := ⟨.jmp (.rel 5), 2⟩
def e83 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x1e), 5⟩
def retI : Instr := ⟨.ret, 1⟩

theorem enter_listed : listed vmp 0 (enterCode 0x88 7) = true := by decide +kernel
theorem chk1_listed : listed vmp 17 chk1 = true := by decide +kernel
theorem jz1_listed : listed vmp 23 [jz1] = true := by decide +kernel
theorem chk2_listed : listed vmp 29 chk2 = true := by decide +kernel
theorem jz2_listed : listed vmp 36 [jz2] = true := by decide +kernel
theorem chk3_listed : listed vmp 42 chk3 = true := by decide +kernel
theorem jne3_listed : listed vmp 49 [jne3] = true := by decide +kernel
theorem init_listed : listed vmp 55 init = true := by decide +kernel
theorem cmpL_listed : listed vmp 132 [cmpL] = true := by decide +kernel
theorem jae5_listed : listed vmp 135 [jae5] = true := by decide +kernel
theorem sel_listed : listed vmp 141 sel = true := by decide +kernel
theorem jnc_listed : listed vmp 160 [jnc] = true := by decide +kernel
theorem copyL_listed : listed vmp 162 copyL = true := by decide +kernel
theorem jmpL_listed : listed vmp 222 [jmpL] = true := by decide +kernel
theorem copyR_listed : listed vmp 224 copyR = true := by decide +kernel
theorem prep_listed : listed vmp 284 prep = true := by decide +kernel
theorem next_listed : listed vmp 297 next = true := by decide +kernel
theorem jmpB_listed : listed vmp 304 [jmpB] = true := by decide +kernel
theorem cmpB_listed : listed vmp 309 cmpB = true := by decide +kernel
theorem jmpOk_listed : listed vmp 365 [jmpOk] = true := by decide +kernel
theorem e81_listed : listed vmp 367 [e81, j81] = true := by decide +kernel
theorem e82_listed : listed vmp 374 [e82, j82] = true := by decide +kernel
theorem e83_listed : listed vmp 381 [e83] = true := by decide +kernel
theorem leave_listed : listed vmp 386 (leaveCode 0x88 7) = true := by decide +kernel
theorem ret_listed : listed vmp 403 [retI] = true := by decide +kernel

theorem call_decodes : (decodeAt vmp.bytes callOffset).map Instr.len = some 5 := by decide +kernel
theorem call_field : vmp.offset + callOffset + 1 ∈ shaFields := by decide

theorem call_instr (link : Link) : instrAt link vmp callOffset = some (call link) := by
  obtain ⟨i, dec, len⟩ : ∃ i, decodeAt vmp.bytes callOffset = some i ∧ i.len = 5 := by
    have := call_decodes
    revert this
    cases decodeAt vmp.bytes callOffset with
    | none => simp
    | some i => intro h; exact ⟨i, rfl, by simpa using h⟩
  unfold instrAt
  rw [dec]
  simp [call_field, call, len]

theorem member : vmp ∈ routines := by simp [routines]

theorem located : ∀ j, j < vmp.bytes.size → routineAt (vmp.offset + j) = some vmp :=
  fun j hj => routineAt_member member j hj

theorem small : vmp.offset + vmp.bytes.size < 2 ^ 64 := by decide +kernel

theorem size_eq : vmp.bytes.size = 404 := by decide +kernel

/-- The address of offset `j` of the routine. -/
def pcAt (link : Link) (j : Nat) : Val := link.base + BitVec.ofNat 64 (vmp.offset + j)

/-- A listed block runs from its start, given the per-state facts. -/
theorem block_run (link : Link) (j : Nat) (blk : List Instr) (ok : listed vmp j blk = true) (s : Cpu)
    (pc : s.rip = pcAt link j) (straight : Straight link blk s) :
    ∃ tr, Run link s tr (runBlock blk s) ∧ tr.map Prod.snd = blk :=
  run_block_instrs link vmp member blk j s
    (blockOk_of_straight link vmp located small blk j s ok pc straight)

/-- One listed instruction. -/
theorem one_run (link : Link) (j : Nat) (i : Instr) (ok : listed vmp j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem) :
    Run link s [(s.rip, i)] (X86.step i s) := by
  simp only [listed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨⟨dec, plain⟩, pos⟩, fits⟩, -⟩ := ok
  exact Run.local live text vmp member j pc (by have := small; omega) (located j (by omega))
    (by rw [instrAt_plain link vmp j plain]; exact dec) fits (.nil _)

/-- A jump target inside the routine, as RIP arithmetic. -/
theorem pc_jump (link : Link) (j len t : Nat) (d : Val)
    (h : BitVec.ofNat 64 (vmp.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (vmp.offset + t)) :
    pcAt link j + BitVec.ofNat 64 len + d = pcAt link t := by
  unfold pcAt; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 _), h]

theorem pc_next (link : Link) (j len : Nat) : pcAt link j + BitVec.ofNat 64 len = pcAt link (j + len) := by
  unfold pcAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem pc_canonical (link : Link) (valid : link.Valid) (t : Nat) (ht : t < 404) :
    canonical (pcAt link t) = true :=
  valid.canonicalText _ (by have := routines_end vmp member; rw [size_eq] at this; omega)

end Ssz.X86_64.ssz_verify_merkle_proof
