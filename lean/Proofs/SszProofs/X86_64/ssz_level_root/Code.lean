import SszProofs.X86_64.MerkleRecPiece
import SszProofs.X86_64.MerkleRecMachines
import SszProofs.X86_64.ssz_value_level.Steps

/-! The instructions of `ssz_level_root` as decoded from the image (routine start `0x470`
in `.text`), by straight block. Label 90 is at offset 0xb4. Offsets: 0x0e pre block; 0x3b `cmp` of the level
depth with 64, `je` at 0x41 to 0x4a; 0x43 call of `ssz_subtree_root` (`0x540`), `jmp` at 0x48 to 0x58; 0x4a spine
start (range depth := 0), 0x53 call of `ssz_progressive_root` (`0x790`); 0x58 mixin load, `test`, `je` to 0xb4,
`cmp` with 1, `jne` to 0x8f; 0x68 the length words, `jmp` at 0x8d to 0xa1; 0x8f the arguments of
`ssz_active_fields_word` (`0x870`), call at 0x9c; 0xa1 the arguments of `ssz_hash_pair` (`0x0`), call at 0xaf;
0xb4 zero, 0xb6 LEAVE, `ret` at 0xc4. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine MerkleRec

abbrev lr : Routine := level_root

def ld (dst base : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.reg dst) (.mem {base := some base, disp := d}), len⟩
def stR (base src : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some base, disp := d}) (.reg src), len⟩
def stI (base : GPR) (d v : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some base, disp := d}) (.imm v), len⟩
def movR (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def leaI (dst base : GPR) (d : Val) (len : Nat) : Instr := ⟨.lea .q dst {base := some base, disp := d}, len⟩
def cmpMI (base : GPR) (d v : Val) (len : Nat) : Instr := ⟨.bin .cmp .q (.mem {base := some base, disp := d}) (.imm v), len⟩
def jccI (c : Cc) (d : Val) : Instr := ⟨.jcc c d, 2⟩
def jmpI (d : Val) : Instr := ⟨.jmp (.rel d), 2⟩
def zeroD : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def callS : Instr := ⟨.call (.rel 0x88), 5⟩
def callP : Instr := ⟨.call (.rel 0x2c8), 5⟩
def callA : Instr := ⟨.call (.rel 0x35f), 5⟩
def callH : Instr := ⟨.call (.rel 0xfffffffffffffadc), 5⟩
def retI : Instr := ⟨.ret, 1⟩
def testRax : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def cmpRax1 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩

/-- Offsets 0x0e to 0x3b: the arguments, the `Range` (0, depth) at RSP, the callee arguments. -/
def preB : List Instr :=
  [movR .rbx .rdi, movR .r12 .rsi, movR .r13 .rdx, movR .r14 .rcx, stI .rsp 0 0 8, ld .rax .r12 0x28 5,
   stR .rsp .rax 8 5, movR .rdi .rbx, movR .rsi .r12, movR .rdx .rsp, movR .rcx .r13, movR .r8 .r14]
/-- Offsets 0x68 to 0x8d: the mix-in length bytes at RSP + 16. -/
def lenB : List Instr :=
  [ld .rax .r12 0x38 5, stR .rsp .rax 0x10 5, stI .rsp 0x18 0 9, stI .rsp 0x20 0 9, stI .rsp 0x28 0 9]
/-- Offsets 0x8f to 0x9c: the arguments of `ssz_active_fields_word`. -/
def afB : List Instr := [movR .rdi .rbx, ld .rsi .r12 0x10 5, leaI .rdx .rsp 0x10 5]
/-- Offsets 0xa1 to 0xaf: the arguments of `ssz_hash_pair`. -/
def hashB : List Instr := [movR .rdi .rbx, movR .rsi .r14, leaI .rdx .rsp 0x10 5, movR .rcx .r14]

theorem l_enter : listed lr 0 (enterCode 0x38 4) = true := by decide +kernel
theorem l_pre : listed lr 0x0e preB = true := by decide +kernel
theorem l_cmp : listed lr 0x3b [cmpMI .r12 0x28 0x40 6] = true := by decide +kernel
theorem l_je1 : listed lr 0x41 [jccI .e 7] = true := by decide +kernel
theorem l_callS : listed lr 0x43 [callS] = true := by decide +kernel
theorem l_jmp1 : listed lr 0x48 [jmpI 0xe] = true := by decide +kernel
theorem l_spine : listed lr 0x4a [stI .rsp 8 0 9] = true := by decide +kernel
theorem l_callP : listed lr 0x53 [callP] = true := by decide +kernel
theorem l_mixld : listed lr 0x58 [ld .rax .r12 0x30 5, testRax] = true := by decide +kernel
theorem l_mixld1 : listed lr 0x58 [ld .rax .r12 0x30 5] = true := by decide +kernel
theorem l_test1 : listed lr 0x5d [testRax] = true := by decide +kernel
theorem l_je2 : listed lr 0x60 [jccI .e 0x52] = true := by decide +kernel
theorem l_cmp1 : listed lr 0x62 [cmpRax1] = true := by decide +kernel
theorem l_jne : listed lr 0x66 [jccI .ne 0x27] = true := by decide +kernel
theorem l_len : listed lr 0x68 lenB = true := by decide +kernel
theorem l_jmp2 : listed lr 0x8d [jmpI 0x12] = true := by decide +kernel
theorem l_af : listed lr 0x8f afB = true := by decide +kernel
theorem l_callA : listed lr 0x9c [callA] = true := by decide +kernel
theorem l_hash : listed lr 0xa1 hashB = true := by decide +kernel
theorem l_callH : listed lr 0xaf [callH] = true := by decide +kernel
theorem l_zero : listed lr 0xb4 [zeroD] = true := by decide +kernel
theorem l_leave : listed lr 0xb6 (leaveCode 0x38 4) = true := by decide +kernel
theorem l_ret : listed lr 0xc4 [retI] = true := by decide +kernel

theorem member : lr ∈ routines := by simp [routines]

theorem size_eq : lr.bytes.size = 0xc5 := by decide +kernel

abbrev pcAt (link : Link) (j : Nat) : Val := pcOf lr link j

theorem callS_target (link : Link) :
    pcAt link 0x43 + BitVec.ofNat 64 5 + 0x88 = link.base + BitVec.ofNat 64 subtree_root.offset := by
  unfold pcAt pcOf
  rw [show lr.offset = 0x470 from rfl, show subtree_root.offset = 0x540 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem callP_target (link : Link) :
    pcAt link 0x53 + BitVec.ofNat 64 5 + 0x2c8 = link.base + BitVec.ofNat 64 progressive_root.offset := by
  unfold pcAt pcOf
  rw [show lr.offset = 0x470 from rfl, show progressive_root.offset = 0x790 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem callA_target (link : Link) :
    pcAt link 0x9c + BitVec.ofNat 64 5 + 0x35f = link.base + BitVec.ofNat 64 active_fields_word.offset := by
  unfold pcAt pcOf
  rw [show lr.offset = 0x470 from rfl, show active_fields_word.offset = 0x870 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem callH_target (link : Link) :
    pcAt link 0xaf + BitVec.ofNat 64 5 + 0xfffffffffffffadc = link.base + BitVec.ofNat 64 hash_pair.offset := by
  unfold pcAt pcOf
  rw [show lr.offset = 0x470 from rfl, show hash_pair.offset = 0x0 from rfl, BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem je1_target (link : Link) : pcAt link 0x41 + BitVec.ofNat 64 2 + 7 = pcAt link 0x4a :=
  pcOf_jump lr link 0x41 2 0x4a 7 (by decide)

theorem jmp1_target (link : Link) : pcAt link 0x48 + BitVec.ofNat 64 2 + 0xe = pcAt link 0x58 :=
  pcOf_jump lr link 0x48 2 0x58 0xe (by decide)

theorem je2_target (link : Link) : pcAt link 0x60 + BitVec.ofNat 64 2 + 0x52 = pcAt link 0xb4 :=
  pcOf_jump lr link 0x60 2 0xb4 0x52 (by decide)

theorem jne_target (link : Link) : pcAt link 0x66 + BitVec.ofNat 64 2 + 0x27 = pcAt link 0x8f :=
  pcOf_jump lr link 0x66 2 0x8f 0x27 (by decide)

theorem jmp2_target (link : Link) : pcAt link 0x8d + BitVec.ofNat 64 2 + 0x12 = pcAt link 0xa1 :=
  pcOf_jump lr link 0x8d 2 0xa1 0x12 (by decide)

/-! ## Jump pieces -/

open Crypto.ARM64.Imported (DataAccess)

theorem jccP {e : Env} {N : Nat} {Al : Bool → Address → Prop} {C : String → Prop} (j len t : Nat) (c : Cc) (d : Val)
    (ok : listed lr j [⟨.jcc c d, len⟩] = true)
    (tgt : pcAt e.link j + BitVec.ofNat 64 len + d = pcAt e.link t) (ht : t < lr.bytes.size) (valid : e.link.Valid)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ N) :
    Piece e N Al C s {s with rip := if c.eval s.flags then pcAt e.link t else pcAt e.link (j + len)}
      [(s.rip, ⟨.jcc c d, len⟩)] 1 := by
  have p := one_piece (N := N) (Al := Al) (C := C) lr member j ⟨.jcc c d, len⟩ ok s pc live text rfl rfl
    (by simp [accessOf_jcc, safeAcc_nil]) dep
  have st' : X86.step ⟨.jcc c d, len⟩ s =
      {s with rip := if c.eval s.flags then pcAt e.link t else pcAt e.link (j + len)} := by
    cases hc : c.eval s.flags
    · rw [jcc_not s live c d len hc, pc, pcOf_next]; rfl
    · rw [jcc_taken s live c d len hc (by rw [pc, tgt]; exact pcOf_canonical lr member e.link valid t ht), pc, tgt]; rfl
  rw [st'] at p; exact p

theorem jmpP {e : Env} {N : Nat} {Al : Bool → Address → Prop} {C : String → Prop} (j len t : Nat) (d : Val)
    (ok : listed lr j [⟨.jmp (.rel d), len⟩] = true)
    (tgt : pcAt e.link j + BitVec.ofNat 64 len + d = pcAt e.link t) (ht : t < lr.bytes.size) (valid : e.link.Valid)
    (s : Cpu) (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ N) :
    Piece e N Al C s {s with rip := pcAt e.link t} [(s.rip, ⟨.jmp (.rel d), len⟩)] 1 := by
  have p := one_piece (N := N) (Al := Al) (C := C) lr member j ⟨.jmp (.rel d), len⟩ ok s pc live text rfl rfl
    (by simp [accessOf_jmp, safeAcc_nil]) dep
  have st' : X86.step ⟨.jmp (.rel d), len⟩ s = {s with rip := pcAt e.link t} := by
    rw [jmp_step s live d len (by rw [pc, tgt]; exact pcOf_canonical lr member e.link valid t ht), pc, tgt]
  rw [st'] at p; exact p

/-! ## Step lemmas -/

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem cmpMId_step (b : GPR) (d imm : Val) (len : Nat) :
    X86.step (cmpMI b d imm len) s = {s with
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.mem.readSize .q (s.regs.get b + d)) imm s.flags} := by
  simp [cmpMI, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal, and_mask_q]

end

theorem accessOf_cmpMId (b : GPR) (d imm : Val) (len : Nat) (s : Cpu) :
    accessOf (cmpMI b d imm len) s = [⟨false, s.regs.get b + d, 8⟩] := by
  simp [cmpMI, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

end Ssz.X86_64.ssz_level_root
