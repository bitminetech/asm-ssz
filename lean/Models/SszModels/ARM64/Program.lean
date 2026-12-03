import Models.ARM64
import SszModels.ARM64.Layout

/-!
The linked asm-ssz ARM64 program under the pinned imported model.

The library text is loaded at `base`. The linked `crypto_sha256` image of
asm-crypto (`Crypto.ARM64.Imported.program`) is loaded at `sha`. The linker
fills each recorded relocation with a BL to `sha`; `linkedWords` is the text
after that relocation. `CallReach` states that the 26-bit BL field reaches
`sha` from the relocation site; the artifact check confirms it for each
linked runner. Both programs have no external or override hooks and no
supervisor-call handler, so every step executes a fetched instruction.
-/

namespace Ssz.ARM64

open Arm64

/-- The BL word with a 26-bit word displacement. -/
def blWord (imm : BitVec 26) : BitVec 32 := 0b100101#6 ++ imm

/-- The 26-bit field that a 26-bit branch relocation at `site` to `target` holds. -/
def callImm (site target : BitVec 64) : BitVec 26 := ((target - site) >>> 2).setWidth 26

/-- The relocated BL at `site` reaches `target` exactly. -/
def CallReach (site target : BitVec 64) : Prop :=
  ((callImm site target).signExtend 64) <<< 2 = target - site

/-- The text words after the linker resolved the relocations to `sha`. -/
def linkedWords (base sha : BitVec 64) : List (BitVec 32) :=
  (List.range textWords.size).map fun i =>
    if relocations.any (·.offset == 4 * i) then blWord (callImm (base + BitVec.ofNat 64 (4 * i)) sha)
    else textWords[i]!

/-- The asm-ssz text as an imported program, with symbol offsets and no hooks. -/
def program (base sha : BitVec 64) : Arm64.Program :=
  Arm64.Program.ofWords base (linkedWords base sha)
    (functions.map fun f => (f.name, base + BitVec.ofNat 64 f.offset)) Arm64.noSyscalls

/-- The crypto_sha256 program of asm-crypto at `sha`, exactly as its proof uses it. -/
abbrev shaProgram (sha : BitVec 64) : Arm64.Program := Crypto.ARM64.Imported.program sha

/-- The address of a recorded function. -/
def functionAddress (base : BitVec 64) (f : FunctionEntry) : BitVec 64 := base + BitVec.ofNat 64 f.offset

/-- Both images are loaded and every relocation reaches `crypto_sha256`. -/
structure Linked (base sha : BitVec 64) (m : Memory) : Prop where
  library : (program base sha).CodeLoaded m
  crypto : (shaProgram sha).CodeLoaded m
  reach : ∀ r ∈ relocations, CallReach (base + BitVec.ofNat 64 r.offset) sha

set_option linter.unusedVariables false in
private theorem high_bit (imm : BitVec 26) (i : Nat) (h : 26 ≤ i) :
    (blWord imm).getLsbD i = (0b100101#6).getLsbD (i - 26) := by
  rw [blWord, BitVec.getLsbD_append]
  exact if_neg (by omega)

private theorem and_ne {x m c : BitVec 32} (i : Nat) (hm : m.getLsbD i = true)
    (hx : x.getLsbD i ≠ c.getLsbD i) : (x &&& m == c) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have := congrArg (fun v => v.getLsbD i) (beq_iff_eq.mp h)
  simp only [BitVec.getLsbD_and, hm, Bool.and_true] at this
  exact hx this

private theorem ne_bit {x c : BitVec 32} (i : Nat) (hx : x.getLsbD i ≠ c.getLsbD i) :
    (x == c) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact hx (by rw [beq_iff_eq.mp h])

private theorem branch_class (imm : BitVec 26) :
    (blWord imm &&& 0x7c000000#32 == 0x14000000#32) = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  by_cases h : 26 ≤ i
  · rw [high_bit imm i h]
    have : i ∈ [26, 27, 28, 29, 30, 31] := by simp; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have low := (by decide : ∀ j : Fin 26, (0x7c000000#32).getLsbD j.val = false ∧
        (0x14000000#32).getLsbD j.val = false) ⟨i, by omega⟩
    rw [low.1, Bool.and_false, low.2]

/-- The imported decoder reads every relocated BL word as a BL with its field. -/
theorem decode_blWord (imm : BitVec 26) :
    decode (blWord imm) = some (.bl ((imm.signExtend 64) <<< 2)) := by
  have h31 := high_bit imm 31 (by omega)
  have h30 := high_bit imm 30 (by omega)
  have h26 := high_bit imm 26 (by omega)
  simp only [Nat.reduceSub] at h31 h30 h26
  unfold decode
  rw [ne_bit (c := 0xd503201f#32) 30 (by rw [h30]; decide),
    and_ne (c := 0xd4000001#32) 30 (by decide) (by rw [h30]; decide),
    and_ne (c := 0xd4200000#32) 30 (by decide) (by rw [h30]; decide),
    and_ne (c := 0xd503201f#32) 30 (by decide) (by rw [h30]; decide),
    and_ne (c := 0x00000000#32) 31 (by decide) (by rw [h31]; decide),
    and_ne (c := 0xd50b7420#32) 30 (by decide) (by rw [h30]; decide),
    and_ne (c := 0x10000000#32) 26 (by decide) (by rw [h26]; decide),
    and_ne (c := 0x11000000#32) 26 (by decide) (by rw [h26]; decide),
    and_ne (c := 0x12000000#32) 26 (by decide) (by rw [h26]; decide),
    and_ne (c := 0x12800000#32) 26 (by decide) (by rw [h26]; decide),
    and_ne (c := 0x13000000#32) 26 (by decide) (by rw [h26]; decide),
    and_ne (c := 0x13800000#32) 26 (by decide) (by rw [h26]; decide),
    branch_class]
  have e31 : (blWord imm).getLsbD 31 = true := by rw [h31]; decide
  have ex : (blWord imm).extractLsb' 0 26 = imm := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [blWord, BitVec.getLsbD_append, if_pos hi]
  simp [e31, ex]

/-- A relocated call decodes to a BL whose target is `target`. -/
theorem decode_call (site target : BitVec 64) (reach : CallReach site target) :
    decode (blWord (callImm site target)) = some (.bl (target - site)) := by
  rw [decode_blWord, reach]

theorem linkedWords_length (base sha : BitVec 64) : (linkedWords base sha).length = textWords.size := by
  simp [linkedWords]

/-- Outside a relocation the linked word is the object word. -/
theorem linkedWords_plain (base sha : BitVec 64) (i : Nat) (hi : i < textWords.size)
    (plain : relocations.any (·.offset == 4 * i) = false) :
    (linkedWords base sha)[i]'(by rw [linkedWords_length]; exact hi) = textWords[i]! := by
  simp only [linkedWords, List.getElem_map, List.getElem_range, plain, Bool.false_eq_true, ite_false]

/-- At a relocation the linked word is the BL to `sha`. -/
theorem linkedWords_call (base sha : BitVec 64) (i : Nat) (hi : i < textWords.size)
    (call : relocations.any (·.offset == 4 * i) = true) :
    (linkedWords base sha)[i]'(by rw [linkedWords_length]; exact hi) =
      blWord (callImm (base + BitVec.ofNat 64 (4 * i)) sha) := by
  simp only [linkedWords, List.getElem_map, List.getElem_range, call, ite_true]

end Ssz.ARM64
