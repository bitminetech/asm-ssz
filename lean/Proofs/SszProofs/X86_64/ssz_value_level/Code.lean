import SszProofs.X86_64.Witness
import SszProofs.X86_64.Frame

/-! The instructions of `ssz_value_level` as decoded from the image, one listed
theorem per instruction. Offsets are from the routine start (`0x12e0` in `.text`).
Labels of asm/core/x86_64/ssz.s: 1 at 33, 10 at 101, 20 at 147, 21 at 196, 22 at 227,
23 at 245, 30 at 256, 32 at 277, 35 at 306, 40 at 331, 50 at 356, 90 at 383. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64

abbrev vl : Routine := value_level

def ld (dst base : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.reg dst) (.mem {base := some base, disp := d}), len⟩
def stR (base src : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some base, disp := d}) (.reg src), len⟩
def stI (base : GPR) (d v : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some base, disp := d}) (.imm v), len⟩
def cmpI (r : GPR) (v : Val) : Instr := ⟨.bin .cmp .q (.reg r) (.imm v), 4⟩
def jc (c : Cc) (d : Val) (len : Nat) : Instr := ⟨.jcc c d, len⟩
def jm (d : Val) (len : Nat) : Instr := ⟨.jmp (.rel d), len⟩
def testR (r : GPR) : Instr := ⟨.bin .test .q (.reg r) (.reg r), 3⟩
def movR (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def addI (r : GPR) (v : Val) : Instr := ⟨.bin .add .q (.reg r) (.imm v), 4⟩
def addR (r s : GPR) : Instr := ⟨.bin .add .q (.reg r) (.reg s), 3⟩
def addM (r base : GPR) : Instr := ⟨.bin .add .q (.reg r) (.mem {base := some base, disp := 0}), 3⟩
def imul3 (dst src : GPR) (v : Val) : Instr := ⟨.imulr .q dst (.reg src) (some v), 4⟩
def imul2 (dst src : GPR) : Instr := ⟨.imulr .q dst (.reg src) none, 4⟩
def cmpMI (base : GPR) (v : Val) : Instr := ⟨.bin .cmp .q (.mem {base := some base, disp := 0}) (.imm v), 4⟩
def leaI (dst base : GPR) (d : Val) : Instr := ⟨.lea .q dst {base := some base, disp := d}, 4⟩
def shrI (r : GPR) (k : BitVec 8) : Instr := ⟨.shift .shr .q (.reg r) (.imm8 k), 4⟩
def zeroD (r : GPR) : Instr := ⟨.bin .xor .d (.reg r) (.reg r), 2⟩
def subI (r : GPR) (v : Val) : Instr := ⟨.bin .sub .q (.reg r) (.imm v), 4⟩
def bsrI (d r : GPR) : Instr := ⟨.bitcnt .bsr .q d (.reg r), 4⟩
def incI (r : GPR) : Instr := ⟨.un .inc .q (.reg r), 3⟩
def retI : Instr := ⟨.ret, 1⟩

/-! ## Prologue -/
theorem l0 : listed vl 0 [ld .r8 .rdx 0 3] = true := by decide +kernel
theorem l3 : listed vl 3 [ld .r9 .rdx 8 4] = true := by decide +kernel
theorem l7 : listed vl 7 [ld .r10 .rdx 0x10 4] = true := by decide +kernel
theorem l11 : listed vl 11 [ld .r11 .rsi 0 3] = true := by decide +kernel
theorem l14 : listed vl 14 [ld .rax .rsi 0x38 4] = true := by decide +kernel
theorem l18 : listed vl 18 [zeroD .rdx] = true := by decide +kernel
theorem l20 : listed vl 20 [subI .rax 1] = true := by decide +kernel
theorem l24 : listed vl 24 [jc .be 7 2] = true := by decide +kernel
theorem l26 : listed vl 26 [bsrI .rdx .rax] = true := by decide +kernel
theorem l30 : listed vl 30 [incI .rdx] = true := by decide +kernel
/-! ## Label 1 -/
theorem l33 : listed vl 33 [stR .rcx .rdx 0x28 4] = true := by decide +kernel
theorem l37 : listed vl 37 [stI .rcx 0x30 0 8] = true := by decide +kernel
theorem l45 : listed vl 45 [stI .rcx 0x38 0 8] = true := by decide +kernel
theorem l53 : listed vl 53 [stI .rcx 0x20 0 8] = true := by decide +kernel
theorem l61 : listed vl 61 [stI .rcx 0x40 0 8] = true := by decide +kernel
theorem l69 : listed vl 69 [stI .rcx 0x48 0 8] = true := by decide +kernel
theorem l77 : listed vl 77 [testR .r10] = true := by decide +kernel
theorem l80 : listed vl 80 [jc .e 0x13 2] = true := by decide +kernel
theorem l82 : listed vl 82 [cmpI .r11 9] = true := by decide +kernel
theorem l86 : listed vl 86 [jc .e 0xef 6] = true := by decide +kernel
theorem l92 : listed vl 92 [movR .r9 .r8] = true := by decide +kernel
theorem l95 : listed vl 95 [addI .r8 8] = true := by decide +kernel
theorem l99 : listed vl 99 [jm 0x2e 2] = true := by decide +kernel
/-! ## Label 10 -/
theorem l101 : listed vl 101 [ld .rax .rsi 0x18 4] = true := by decide +kernel
theorem l105 : listed vl 105 [testR .rax] = true := by decide +kernel
theorem l108 : listed vl 108 [jc .e 0x25 2] = true := by decide +kernel
theorem l110 : listed vl 110 [cmpI .r11 9] = true := by decide +kernel
theorem l114 : listed vl 114 [jc .e 0xd3 6] = true := by decide +kernel
theorem l120 : listed vl 120 [cmpI .r11 7] = true := by decide +kernel
theorem l124 : listed vl 124 [jc .ne 0xe2 6] = true := by decide +kernel
theorem l130 : listed vl 130 [ld .rdx .rsi 0x10 4] = true := by decide +kernel
theorem l134 : listed vl 134 [imul3 .rdx .rdx 0x48] = true := by decide +kernel
theorem l138 : listed vl 138 [addM .rdx .rdi] = true := by decide +kernel
theorem l141 : listed vl 141 [ld .r10 .rsi 8 4] = true := by decide +kernel
theorem l145 : listed vl 145 [jm 0x6d 2] = true := by decide +kernel
/-! ## Label 20 -/
theorem l147 : listed vl 147 [ld .rax .r8 0 3] = true := by decide +kernel
theorem l150 : listed vl 150 [addR .rax .r9] = true := by decide +kernel
theorem l153 : listed vl 153 [ld .r10 .r8 8 4] = true := by decide +kernel
theorem l157 : listed vl 157 [movR .r8 .rax] = true := by decide +kernel
theorem l160 : listed vl 160 [cmpI .r11 9] = true := by decide +kernel
theorem l164 : listed vl 164 [jc .e 0xa1 6] = true := by decide +kernel
theorem l170 : listed vl 170 [cmpI .r11 4] = true := by decide +kernel
theorem l174 : listed vl 174 [jc .ne 0x14 2] = true := by decide +kernel
theorem l176 : listed vl 176 [stR .rcx .r10 0x38 4] = true := by decide +kernel
theorem l180 : listed vl 180 [stI .rcx 0x30 1 8] = true := by decide +kernel
theorem l188 : listed vl 188 [movR .rax .r10] = true := by decide +kernel
theorem l191 : listed vl 191 [jm 0xa0 5] = true := by decide +kernel
/-! ## Labels 21, 22, 23 -/
theorem l196 : listed vl 196 [cmpI .r11 6] = true := by decide +kernel
theorem l200 : listed vl 200 [jc .ne 0x19 2] = true := by decide +kernel
theorem l202 : listed vl 202 [stR .rcx .r10 0x38 4] = true := by decide +kernel
theorem l206 : listed vl 206 [stI .rcx 0x30 1 8] = true := by decide +kernel
theorem l214 : listed vl 214 [leaI .rax .r10 7] = true := by decide +kernel
theorem l218 : listed vl 218 [shrI .rax 3] = true := by decide +kernel
theorem l222 : listed vl 222 [jm 0x81 5] = true := by decide +kernel
theorem l227 : listed vl 227 [cmpI .r11 8] = true := by decide +kernel
theorem l231 : listed vl 231 [jc .ne 0xc 2] = true := by decide +kernel
theorem l233 : listed vl 233 [stR .rcx .r10 0x38 4] = true := by decide +kernel
theorem l237 : listed vl 237 [stI .rcx 0x30 1 8] = true := by decide +kernel
theorem l245 : listed vl 245 [ld .rdx .rsi 0x10 4] = true := by decide +kernel
theorem l249 : listed vl 249 [imul3 .rdx .rdx 0x48] = true := by decide +kernel
theorem l253 : listed vl 253 [addM .rdx .rdi] = true := by decide +kernel
/-! ## Label 30 -/
theorem l256 : listed vl 256 [ld .rax .rdx 0x18 4] = true := by decide +kernel
theorem l260 : listed vl 260 [testR .rax] = true := by decide +kernel
theorem l263 : listed vl 263 [jc .e 0x29 2] = true := by decide +kernel
theorem l265 : listed vl 265 [cmpMI .rdx 2] = true := by decide +kernel
theorem l269 : listed vl 269 [jc .a 6 2] = true := by decide +kernel
theorem l271 : listed vl 271 [imul2 .rax .r10] = true := by decide +kernel
theorem l275 : listed vl 275 [jm 0x4f 2] = true := by decide +kernel
/-! ## Label 32 -/
theorem l277 : listed vl 277 [stI .rcx 0 1 7] = true := by decide +kernel
theorem l284 : listed vl 284 [stR .rcx .r10 8 4] = true := by decide +kernel
theorem l288 : listed vl 288 [stR .rcx .rdx 0x10 4] = true := by decide +kernel
theorem l292 : listed vl 292 [stR .rcx .r8 0x18 4] = true := by decide +kernel
theorem l296 : listed vl 296 [ld .rax .rdx 0x20 4] = true := by decide +kernel
theorem l300 : listed vl 300 [stR .rcx .rax 0x20 4] = true := by decide +kernel
theorem l304 : listed vl 304 [jm 0x4d 2] = true := by decide +kernel
/-! ## Label 35 -/
theorem l306 : listed vl 306 [stI .rcx 0 2 7] = true := by decide +kernel
theorem l313 : listed vl 313 [stR .rcx .r10 8 4] = true := by decide +kernel
theorem l317 : listed vl 317 [stR .rcx .rdx 0x10 4] = true := by decide +kernel
theorem l321 : listed vl 321 [stR .rcx .r8 0x18 4] = true := by decide +kernel
theorem l325 : listed vl 325 [stR .rcx .r8 0x48 4] = true := by decide +kernel
theorem l329 : listed vl 329 [jm 0x34 2] = true := by decide +kernel
/-! ## Label 40 -/
theorem l331 : listed vl 331 [stI .rcx 0 3 7] = true := by decide +kernel
theorem l338 : listed vl 338 [ld .rax .rsi 8 4] = true := by decide +kernel
theorem l342 : listed vl 342 [stR .rcx .rax 8 4] = true := by decide +kernel
theorem l346 : listed vl 346 [stR .rcx .rsi 0x10 4] = true := by decide +kernel
theorem l350 : listed vl 350 [stR .rcx .r8 0x18 4] = true := by decide +kernel
theorem l354 : listed vl 354 [jm 0x1b 2] = true := by decide +kernel
/-! ## Labels 50 and 90 -/
theorem l356 : listed vl 356 [stI .rcx 0 0 7] = true := by decide +kernel
theorem l363 : listed vl 363 [stR .rcx .r8 0x10 4] = true := by decide +kernel
theorem l367 : listed vl 367 [stR .rcx .rax 0x18 4] = true := by decide +kernel
theorem l371 : listed vl 371 [addI .rax 0x1f] = true := by decide +kernel
theorem l375 : listed vl 375 [shrI .rax 5] = true := by decide +kernel
theorem l379 : listed vl 379 [stR .rcx .rax 8 4] = true := by decide +kernel
theorem l383 : listed vl 383 [zeroD .rax] = true := by decide +kernel
theorem l385 : listed vl 385 [retI] = true := by decide +kernel

theorem member : vl ∈ routines := by simp [routines]

theorem located : ∀ j, j < vl.bytes.size → routineAt (vl.offset + j) = some vl :=
  fun j hj => routineAt_member member j hj

theorem small : vl.offset + vl.bytes.size < 2 ^ 64 := by decide +kernel

theorem size_eq : vl.bytes.size = 386 := by decide +kernel

/-- The address of offset `j` of the routine. -/
def pcAt (link : Link) (j : Nat) : Val := link.base + BitVec.ofNat 64 (vl.offset + j)

/-- One listed instruction. -/
theorem one_run (link : Link) (j : Nat) (i : Instr) (ok : listed vl j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem) :
    Run link s [(s.rip, i)] (X86.step i s) := by
  simp only [listed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨⟨dec, plain⟩, pos⟩, fits⟩, -⟩ := ok
  exact Run.local live text vl member j pc (by have := small; omega) (located j (by omega))
    (by rw [instrAt_plain link vl j plain]; exact dec) fits (.nil _)

theorem pc_jump (link : Link) (j len t : Nat) (d : Val)
    (h : BitVec.ofNat 64 (vl.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (vl.offset + t)) :
    pcAt link j + BitVec.ofNat 64 len + d = pcAt link t := by
  unfold pcAt; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 _), h]

theorem pc_next (link : Link) (j len : Nat) : pcAt link j + BitVec.ofNat 64 len = pcAt link (j + len) := by
  unfold pcAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem pc_canonical (link : Link) (valid : link.Valid) (t : Nat) (ht : t < 386) :
    canonical (pcAt link t) = true :=
  valid.canonicalText _ (by have := routines_end vl member; rw [size_eq] at this; omega)

end Ssz.X86_64.ssz_value_level
