import SszProofs.X86_64.Witness
import SszProofs.X86_64.Frame

/-! The instructions of `ssz_active_fields_word` as decoded from the image, one listed
theorem per instruction. Offsets are from the routine start (`0x870` in `.text`).
Labels of asm/core/x86_64/ssz.s: 1 at 47 (0x2f), 90 at 92 (0x5c). -/
namespace Ssz.X86_64.ssz_active_fields_word
open X86 Ssz.X86_64

abbrev af : Routine := active_fields_word

def ld (dst base : GPR) (d : Val) (len : Nat) : Instr := ⟨.mov .q (.reg dst) (.mem {base := some base, disp := d}), len⟩
def stI (base : GPR) (d v : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some base, disp := d}) (.imm v), len⟩
def movR (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def movImmD (r : GPR) (v : Val) : Instr := ⟨.mov .d (.reg r) (.imm v), 6⟩
def shlI (r : GPR) (k : BitVec 8) : Instr := ⟨.shift .shl .q (.reg r) (.imm8 k), 4⟩
def shrI (r : GPR) (k : BitVec 8) : Instr := ⟨.shift .shr .q (.reg r) (.imm8 k), 4⟩
def shlClD (r : GPR) : Instr := ⟨.shift .shl .d (.reg r) .cl, 3⟩
def addM (r base : GPR) (d : Val) : Instr := ⟨.bin .add .q (.reg r) (.mem {base := some base, disp := d}), 4⟩
def addI (r : GPR) (v : Val) : Instr := ⟨.bin .add .q (.reg r) (.imm v), 4⟩
def andD (r : GPR) (v : Val) : Instr := ⟨.bin .and .d (.reg r) (.imm v), 3⟩
def orB (base idx : GPR) (src : GPR) : Instr :=
  ⟨.bin .or .b (.mem {base := some base, index := some idx}) (.reg src), 4⟩
def testR (r : GPR) : Instr := ⟨.bin .test .q (.reg r) (.reg r), 3⟩
def decR (r : GPR) : Instr := ⟨.un .dec .q (.reg r), 3⟩
def jc (c : Cc) (d : Val) (len : Nat) : Instr := ⟨.jcc c d, len⟩
def jm (d : Val) (len : Nat) : Instr := ⟨.jmp (.rel d), len⟩
def zeroD (r : GPR) : Instr := ⟨.bin .xor .d (.reg r) (.reg r), 2⟩
def retI : Instr := ⟨.ret, 1⟩

/-! ## Zero the word -/
theorem l0 : listed af 0 [stI .rdx 0 0 7] = true := by decide +kernel
theorem l7 : listed af 7 [stI .rdx 8 0 8] = true := by decide +kernel
theorem l15 : listed af 15 [stI .rdx 0x10 0 8] = true := by decide +kernel
theorem l23 : listed af 23 [stI .rdx 0x18 0 8] = true := by decide +kernel
/-! ## The field records -/
theorem l31 : listed af 31 [ld .r8 .rsi 8 4] = true := by decide +kernel
theorem l35 : listed af 35 [ld .rax .rsi 0x10 4] = true := by decide +kernel
theorem l39 : listed af 39 [shlI .rax 5] = true := by decide +kernel
theorem l43 : listed af 43 [addM .rax .rdi 8] = true := by decide +kernel
/-! ## Label 1: the loop -/
theorem l47 : listed af 47 [testR .r8] = true := by decide +kernel
theorem l50 : listed af 50 [jc .e 0x28 2] = true := by decide +kernel
theorem l52 : listed af 52 [ld .rcx .rax 0x18 4] = true := by decide +kernel
theorem l56 : listed af 56 [shrI .rcx 8] = true := by decide +kernel
theorem l60 : listed af 60 [movR .r9 .rcx] = true := by decide +kernel
theorem l63 : listed af 63 [shrI .r9 3] = true := by decide +kernel
theorem l67 : listed af 67 [andD .rcx 7] = true := by decide +kernel
theorem l70 : listed af 70 [movImmD .r10 1] = true := by decide +kernel
theorem l76 : listed af 76 [shlClD .r10] = true := by decide +kernel
theorem l79 : listed af 79 [orB .rdx .r9 .r10] = true := by decide +kernel
theorem l83 : listed af 83 [addI .rax 0x20] = true := by decide +kernel
theorem l87 : listed af 87 [decR .r8] = true := by decide +kernel
theorem l90 : listed af 90 [jm 0xffffffffffffffd3 2] = true := by decide +kernel
/-! ## Label 90 -/
theorem l92 : listed af 92 [zeroD .rax] = true := by decide +kernel
theorem l94 : listed af 94 [retI] = true := by decide +kernel

theorem member : af ∈ routines := by simp [routines]

theorem located : ∀ j, j < af.bytes.size → routineAt (af.offset + j) = some af :=
  fun j hj => routineAt_member member j hj

theorem small : af.offset + af.bytes.size < 2 ^ 64 := by decide +kernel

theorem size_eq : af.bytes.size = 95 := by decide +kernel

/-- The address of offset `j` of the routine. -/
def pcAt (link : Link) (j : Nat) : Val := link.base + BitVec.ofNat 64 (af.offset + j)

/-- One listed instruction. -/
theorem one_run (link : Link) (j : Nat) (i : Instr) (ok : listed af j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt link j) (live : s.ms = none) (text : TextLoaded link s.mem) :
    Run link s [(s.rip, i)] (X86.step i s) := by
  simp only [listed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨⟨dec, plain⟩, pos⟩, fits⟩, -⟩ := ok
  exact Run.local live text af member j pc (by have := small; omega) (located j (by omega))
    (by rw [instrAt_plain link af j plain]; exact dec) fits (.nil _)

theorem pc_jump (link : Link) (j len t : Nat) (d : Val)
    (h : BitVec.ofNat 64 (af.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (af.offset + t)) :
    pcAt link j + BitVec.ofNat 64 len + d = pcAt link t := by
  unfold pcAt; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 _), h]

theorem pc_next (link : Link) (j len : Nat) : pcAt link j + BitVec.ofNat 64 len = pcAt link (j + len) := by
  unfold pcAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem pc_canonical (link : Link) (valid : link.Valid) (t : Nat) (ht : t < 95) :
    canonical (pcAt link t) = true :=
  valid.canonicalText _ (by have := routines_end af member; rw [size_eq] at this; omega)

end Ssz.X86_64.ssz_active_fields_word
