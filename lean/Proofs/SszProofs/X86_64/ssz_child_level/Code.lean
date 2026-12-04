import SszProofs.X86_64.Witness
import SszProofs.X86_64.Frame
import SszProofs.X86_64.ssz_value_level.Code

/-! The instructions of `ssz_child_level` as decoded from the image, one listed
theorem per instruction. Offsets are from the routine start (`0x250` in `.text`).
Labels of asm/core/x86_64/ssz.s: 2 at 0x4e, 3 at 0x6a, 4 at 0x77, 5 at 0x9a, 51 at 0xb5, 55 at 0xd0, 6 at 0xd7, 7 at 0xeb, 9 at 0x113, 99 at 0x123. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64

abbrev cl : Routine := child_level

def ld (dst base : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.reg dst) (.mem {base := some base, disp := d}), len⟩
def stR (base src : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some base, disp := d}) (.reg src), len⟩
def stI (base : GPR) (d v : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some base, disp := d}) (.imm v), len⟩
def cmpI (r : GPR) (v : Val) : Instr := ⟨.bin .cmp .q (.reg r) (.imm v), 4⟩
def cmpR (a b : GPR) : Instr := ⟨.bin .cmp .q (.reg a) (.reg b), 3⟩
def jc (c : Cc) (d : Val) (len : Nat) : Instr := ⟨.jcc c d, len⟩
def jm (d : Val) (len : Nat) : Instr := ⟨.jmp (.rel d), len⟩
def testR (r : GPR) : Instr := ⟨.bin .test .q (.reg r) (.reg r), 3⟩
def shrI (r : GPR) (k : BitVec 8) : Instr := ⟨.shift .shr .q (.reg r) (.imm8 k), 4⟩
def addI (r : GPR) (v : Val) : Instr := ⟨.bin .add .q (.reg r) (.imm v), 4⟩
def decI (r : GPR) : Instr := ⟨.un .dec .q (.reg r), 3⟩
def movImmD (r : GPR) (v : Val) : Instr := ⟨.mov .d (.reg r) (.imm v), 5⟩
def movR (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def addR (r s : GPR) : Instr := ⟨.bin .add .q (.reg r) (.reg s), 3⟩
def addM (r base : GPR) (d : Val) (len : Nat) : Instr := ⟨.bin .add .q (.reg r) (.mem {base := some base, disp := d}), len⟩
def imul3 (dst src : GPR) (v : Val) : Instr := ⟨.imulr .q dst (.reg src) (some v), 4⟩
def imul2 (dst src : GPR) : Instr := ⟨.imulr .q dst (.reg src) none, 4⟩
def shlI (r : GPR) (k : BitVec 8) : Instr := ⟨.shift .shl .q (.reg r) (.imm8 k), 4⟩
def zeroD (r : GPR) : Instr := ⟨.bin .xor .d (.reg r) (.reg r), 2⟩
def incI (r : GPR) : Instr := ⟨.un .inc .q (.reg r), 3⟩
def callI : Instr := ⟨.call (.rel 0xfffffffffffffd0f), 5⟩
def retI : Instr := ⟨.ret, 1⟩

/-! ## ENTER and the arguments -/
theorem l_enter : listed cl 0 (enterCode 0x28 4) = true := by decide +kernel
theorem l14 : listed cl 0x0e [movR .rbx .rdi] = true := by decide +kernel
theorem l17 : listed cl 0x11 [movR .r12 .rsi] = true := by decide +kernel
theorem l20 : listed cl 0x14 [ld .r13 .rdx 0 3] = true := by decide +kernel
theorem l23 : listed cl 0x17 [movR .r14 .rcx] = true := by decide +kernel
theorem l26 : listed cl 0x1a [ld .rax .r12 0 4] = true := by decide +kernel
theorem l30 : listed cl 0x1e [cmpI .rax 1] = true := by decide +kernel
theorem l34 : listed cl 0x22 [jc .ne 0x2a 2] = true := by decide +kernel
/-! ## Fixed mode -/
theorem l36 : listed cl 0x24 [ld .rax .r12 0x20 5] = true := by decide +kernel
theorem l41 : listed cl 0x29 [imul2 .rax .r13] = true := by decide +kernel
theorem l45 : listed cl 0x2d [addM .rax .r12 0x18 5] = true := by decide +kernel
theorem l50 : listed cl 0x32 [stR .rsp .rax 0 4] = true := by decide +kernel
theorem l54 : listed cl 0x36 [stR .rsp .rax 8 5] = true := by decide +kernel
theorem l59 : listed cl 0x3b [stI .rsp 0x10 0 9] = true := by decide +kernel
theorem l68 : listed cl 0x44 [ld .rsi .r12 0x10 5] = true := by decide +kernel
theorem l73 : listed cl 0x49 [jm 0xc5 5] = true := by decide +kernel
/-! ## Label 2: variable mode -/
theorem l78 : listed cl 0x4e [cmpI .rax 2] = true := by decide +kernel
theorem l82 : listed cl 0x52 [jc .ne 0x46 2] = true := by decide +kernel
theorem l84 : listed cl 0x54 [ld .rcx .r12 0x40 5] = true := by decide +kernel
theorem l89 : listed cl 0x59 [ld .rdx .r12 0x48 5] = true := by decide +kernel
theorem l94 : listed cl 0x5e [cmpR .r13 .rcx] = true := by decide +kernel
theorem l97 : listed cl 0x61 [jc .ae 7 2] = true := by decide +kernel
theorem l99 : listed cl 0x63 [zeroD .rcx] = true := by decide +kernel
theorem l101 : listed cl 0x65 [ld .rdx .r12 0x18 5] = true := by decide +kernel
/-! ## Label 3: the walk loop -/
theorem l106 : listed cl 0x6a [cmpR .rcx .r13] = true := by decide +kernel
theorem l109 : listed cl 0x6d [jc .ae 8 2] = true := by decide +kernel
theorem l111 : listed cl 0x6f [addM .rdx .rdx 0 3] = true := by decide +kernel
theorem l114 : listed cl 0x72 [incI .rcx] = true := by decide +kernel
theorem l117 : listed cl 0x75 [jm 0xfffffffffffffff3 2] = true := by decide +kernel
/-! ## Label 4 -/
theorem l119 : listed cl 0x77 [stR .r12 .rcx 0x40 5] = true := by decide +kernel
theorem l124 : listed cl 0x7c [stR .r12 .rdx 0x48 5] = true := by decide +kernel
theorem l129 : listed cl 0x81 [stR .rsp .rdx 0 4] = true := by decide +kernel
theorem l133 : listed cl 0x85 [stR .rsp .rdx 8 5] = true := by decide +kernel
theorem l138 : listed cl 0x8a [stI .rsp 0x10 1 9] = true := by decide +kernel
theorem l147 : listed cl 0x93 [ld .rsi .r12 0x10 5] = true := by decide +kernel
theorem l152 : listed cl 0x98 [jm 0x79 2] = true := by decide +kernel
/-! ## Label 5: the positions of a progressive container -/
theorem l154 : listed cl 0x9a [cmpI .rax 4] = true := by decide +kernel
theorem l158 : listed cl 0x9e [jc .ne 0x37 2] = true := by decide +kernel
theorem l160 : listed cl 0xa0 [ld .rcx .r12 0x10 5] = true := by decide +kernel
theorem l165 : listed cl 0xa5 [ld .rdx .rcx 8 4] = true := by decide +kernel
theorem l169 : listed cl 0xa9 [ld .rax .rcx 0x10 4] = true := by decide +kernel
theorem l173 : listed cl 0xad [shlI .rax 5] = true := by decide +kernel
theorem l177 : listed cl 0xb1 [addM .rax .rbx 8 4] = true := by decide +kernel
theorem l181 : listed cl 0xb5 [testR .rdx] = true := by decide +kernel
theorem l184 : listed cl 0xb8 [jc .e 0x16 2] = true := by decide +kernel
theorem l186 : listed cl 0xba [ld .rcx .rax 0x18 4] = true := by decide +kernel
theorem l190 : listed cl 0xbe [shrI .rcx 8] = true := by decide +kernel
theorem l194 : listed cl 0xc2 [cmpR .rcx .r13] = true := by decide +kernel
theorem l197 : listed cl 0xc5 [jc .e 0x24 2] = true := by decide +kernel
theorem l199 : listed cl 0xc7 [addI .rax 0x20] = true := by decide +kernel
theorem l203 : listed cl 0xcb [decI .rdx] = true := by decide +kernel
theorem l206 : listed cl 0xce [jm 0xffffffffffffffe5 2] = true := by decide +kernel
theorem l208 : listed cl 0xd0 [movImmD .rax 0x1b] = true := by decide +kernel
theorem l213 : listed cl 0xd5 [jm 0x4c 2] = true := by decide +kernel
/-! ## Label 6: fields mode -/

theorem l215 : listed cl 0xd7 [ld .rax .r12 0x10 5] = true := by decide +kernel
theorem l220 : listed cl 0xdc [ld .rax .rax 0x10 4] = true := by decide +kernel
theorem l224 : listed cl 0xe0 [addR .rax .r13] = true := by decide +kernel
theorem l227 : listed cl 0xe3 [shlI .rax 5] = true := by decide +kernel
theorem l231 : listed cl 0xe7 [addM .rax .rbx 8 4] = true := by decide +kernel
theorem l235 : listed cl 0xeb [ld .rcx .r12 0x18 5] = true := by decide +kernel
theorem l240 : listed cl 0xf0 [ld .rdx .rax 8 4] = true := by decide +kernel
theorem l244 : listed cl 0xf4 [addR .rdx .rcx] = true := by decide +kernel
theorem l247 : listed cl 0xf7 [stR .rsp .rdx 0 4] = true := by decide +kernel
theorem l251 : listed cl 0xfb [stR .rsp .rcx 8 5] = true := by decide +kernel
theorem l256 : listed cl 0x100 [stI .rsp 0x10 0 9] = true := by decide +kernel
theorem l265 : listed cl 0x109 [ld .rsi .rax 0 3] = true := by decide +kernel
theorem l268 : listed cl 0x10c [imul3 .rsi .rsi 0x48] = true := by decide +kernel
theorem l272 : listed cl 0x110 [addM .rsi .rbx 0 3] = true := by decide +kernel
/-! ## Label 9: the call, LEAVE -/
theorem l275 : listed cl 0x113 [movR .rdi .rbx] = true := by decide +kernel
theorem l278 : listed cl 0x116 [movR .rdx .rsp] = true := by decide +kernel
theorem l281 : listed cl 0x119 [movR .rcx .r14] = true := by decide +kernel
theorem l284 : listed cl 0x11c [callI] = true := by decide +kernel
theorem l289 : listed cl 0x121 [zeroD .rax] = true := by decide +kernel
theorem l_leave : listed cl 0x123 (leaveCode 0x28 4) = true := by decide +kernel
theorem l305 : listed cl 0x131 [retI] = true := by decide +kernel

theorem member : cl ∈ routines := by simp [routines]

theorem located : ∀ j, j < cl.bytes.size → routineAt (cl.offset + j) = some cl :=
  fun j hj => routineAt_member member j hj

theorem small : cl.offset + cl.bytes.size < 2 ^ 64 := by decide +kernel

theorem size_eq : cl.bytes.size = 306 := by decide +kernel

/-- The address of offset `j` of the routine. -/
def pcAt (link : Link) (j : Nat) : Val := link.base + BitVec.ofNat 64 (cl.offset + j)

/-- One listed instruction. -/
theorem one_run (link : Link) (j : Nat) (i : Instr) (ok : listed cl j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem) :
    Run link s [(s.rip, i)] (X86.step i s) := by
  simp only [listed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨⟨dec, plain⟩, pos⟩, fits⟩, -⟩ := ok
  exact Run.local live text cl member j pc (by have := small; omega) (located j (by omega))
    (by rw [instrAt_plain link cl j plain]; exact dec) fits (.nil _)

/-- A listed instruction is what the linked machine fetches. -/
theorem fetch_listed (link : Link) (j : Nat) (i : Instr) (ok : listed cl j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem) :
    fetchLinked link s = some i := by
  cases one_run link j i ok s pc live text with
  | step _ fetched _ => exact fetched

theorem pc_jump (link : Link) (j len t : Nat) (d : Val)
    (h : BitVec.ofNat 64 (cl.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (cl.offset + t)) :
    pcAt link j + BitVec.ofNat 64 len + d = pcAt link t := by
  unfold pcAt; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 _), h]

theorem pc_next (link : Link) (j len : Nat) : pcAt link j + BitVec.ofNat 64 len = pcAt link (j + len) := by
  unfold pcAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem pc_canonical (link : Link) (valid : link.Valid) (t : Nat) (ht : t < 306) :
    canonical (pcAt link t) = true :=
  valid.canonicalText _ (by have := routines_end cl member; rw [size_eq] at this; omega)

/-- The target of the `call`: `ssz_value_level`. -/
theorem call_target (link : Link) :
    pcAt link 0x11c + BitVec.ofNat 64 5 + 0xfffffffffffffd0f =
      link.base + BitVec.ofNat 64 ssz_value_level.vl.offset := by
  unfold pcAt
  rw [BitVec.add_assoc, BitVec.add_assoc]
  congr 1

end Ssz.X86_64.ssz_child_level
