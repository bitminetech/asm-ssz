import SszReference.Contract.L0
import SszReference.Contract.ssz_hash_pair
import SszReference.Contract.ssz_child_level
import SszReference.Contract.ssz_active_fields_word

/-!
Cumulative stack bounds of the Merkle recursion with `ssz_progressive_root`, as functions of the
nesting `ℓ` (the builder's `levels` of the node of the level).

Frames, as `Contract.L0.cycleFrame` splits them (bytes each function's own call takes, return
address included; ARM64 and RISC-V: `ENTER n` takes 96 + n bytes, x86-64: 64 + n): x86-64
112 / 128 / 128 / 64 and ARM64 and RISC-V 144 / 144 / 128 / 96 for `ssz_level_root` /
`ssz_progressive_root` / `ssz_subtree_root` / `ssz_level_leaf` (`ENTER` 48, 48, 32, 0 in
`asm/core/{arm64,riscv64}/ssz.s`; 48, 64, 64, 0 in `asm/core/x86_64/ssz.s`).

- `rootStack isa ℓ = ℓ × cycleFrame + deepestCall`, `progStack = rootStack − fRoot`,
  `subStack = progStack − fProg`, `leafStack = subStack − fSub`;
- `stack_*`: the inequalities the joint induction needs (callee bound + own frame ≤ caller
  bound), one for each edge: `root → prog`, `root → sub` (depth below 64), `root → hash`,
  `root → active_fields_word`, `prog → sub`, `prog → hash`, `sub → leaf`, `sub → hash`,
  `leaf → child_level`, `leaf → root` (a child of smaller nesting), and `leaf_own`;
- `*_le_contract`: for `ℓ ≤ 12` each bound is at most the contracts' `stackBound`
  (`recursiveStack`).
-/
namespace Ssz.Proofs.Reference.CallSite.ProgressiveBounds

open Ssz.Contract Ssz.Contract.L0 Ssz.Layout

def fRoot : Isa → Nat
  | .x86_64 => 112
  | .arm64 => 144
  | .riscv64 => 144

def fProg : Isa → Nat
  | .x86_64 => 128
  | .arm64 => 144
  | .riscv64 => 144

def fSub : Isa → Nat
  | .x86_64 => 128
  | .arm64 => 128
  | .riscv64 => 128

def fLeaf : Isa → Nat
  | .x86_64 => 64
  | .arm64 => 96
  | .riscv64 => 96

/-- The stack bounds of the leaf callees, as their contracts give them. -/
def hpStack : Isa → Nat
  | .x86_64 => 576
  | .arm64 => 512
  | .riscv64 => 576

def clStack : Isa → Nat
  | .x86_64 => 104
  | .arm64 => 128
  | .riscv64 => 128

def afStack : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

theorem hpStack_eq (isa : Isa) (m : Crypto.Baseline.Memory) (a : HashPair.Args) :
    HashPair.spec.stackBound isa m a = hpStack isa := by cases isa <;> rfl

theorem clStack_eq (isa : Isa) (m : Crypto.Baseline.Memory) (a : ChildLevel.Args) :
    ChildLevel.spec.stackBound isa m a = clStack isa := by cases isa <;> rfl

theorem afStack_eq (isa : Isa) (m : Crypto.Baseline.Memory) (a : ActiveFieldsWord.Args) :
    ActiveFieldsWord.spec.stackBound isa m a = afStack isa := by cases isa <;> rfl

theorem cycle_eq (isa : Isa) : cycleFrame isa = fRoot isa + fProg isa + fSub isa + fLeaf isa := by
  cases isa <;> rfl

theorem deepest_eq (isa : Isa) : deepestCall isa = max (clStack isa) (hpStack isa) := by
  cases isa <;> rfl

def rootStack (isa : Isa) (l : Nat) : Nat := l * cycleFrame isa + deepestCall isa
def progStack (isa : Isa) (l : Nat) : Nat := rootStack isa l - fRoot isa
def subStack (isa : Isa) (l : Nat) : Nat := progStack isa l - fProg isa
def leafStack (isa : Isa) (l : Nat) : Nat := subStack isa l - fSub isa

theorem hp_le_deepest (isa : Isa) : hpStack isa ≤ deepestCall isa := by cases isa <;> decide
theorem cl_le_deepest (isa : Isa) : clStack isa ≤ deepestCall isa := by cases isa <;> decide
theorem af_le_hp (isa : Isa) : afStack isa ≤ hpStack isa := by cases isa <;> decide

section
variable (isa : Isa) {l : Nat}

private theorem one_cycle (hl : 1 ≤ l) : cycleFrame isa ≤ l * cycleFrame isa :=
  Nat.le_mul_of_pos_left _ hl

theorem stack_root_prog (hl : 1 ≤ l) : fRoot isa + progStack isa l ≤ rootStack isa l := by
  have h := one_cycle isa hl; have hc := cycle_eq isa
  unfold progStack rootStack; omega

theorem stack_root_sub (hl : 1 ≤ l) : fRoot isa + subStack isa l ≤ rootStack isa l := by
  have h := one_cycle isa hl; have hc := cycle_eq isa
  unfold subStack progStack rootStack; omega

theorem stack_root_hash (hl : 1 ≤ l) : fRoot isa + hpStack isa ≤ rootStack isa l := by
  have h := one_cycle isa hl; have hc := cycle_eq isa; have hd := hp_le_deepest isa
  unfold rootStack; omega

theorem stack_root_active (hl : 1 ≤ l) : fRoot isa + afStack isa ≤ rootStack isa l := by
  have h := one_cycle isa hl; have hc := cycle_eq isa; have hd := hp_le_deepest isa; have ha := af_le_hp isa
  unfold rootStack; omega

theorem stack_prog_sub (hl : 1 ≤ l) : fProg isa + subStack isa l ≤ progStack isa l := by
  have h := one_cycle isa hl; have hc := cycle_eq isa
  unfold subStack progStack rootStack; omega

theorem stack_prog_hash (hl : 1 ≤ l) : fProg isa + hpStack isa ≤ progStack isa l := by
  have h := one_cycle isa hl; have hc := cycle_eq isa; have hd := hp_le_deepest isa
  unfold progStack rootStack; omega

theorem stack_sub_leaf (hl : 1 ≤ l) : fSub isa + leafStack isa l ≤ subStack isa l := by
  have h := one_cycle isa hl; have hc := cycle_eq isa
  unfold leafStack subStack progStack rootStack; omega

theorem stack_sub_hash (hl : 1 ≤ l) : fSub isa + hpStack isa ≤ subStack isa l := by
  have h := one_cycle isa hl; have hc := cycle_eq isa; have hd := hp_le_deepest isa
  unfold subStack progStack rootStack; omega

theorem stack_leaf_child (hl : 1 ≤ l) : fLeaf isa + clStack isa ≤ leafStack isa l := by
  have h := one_cycle isa hl; have hc := cycle_eq isa; have hd := cl_le_deepest isa
  unfold leafStack subStack progStack rootStack; omega

/-- `ssz_level_leaf` of nesting `l` → `ssz_level_root` of a child of nesting `l'` < `l`. -/
theorem stack_leaf_root {l' : Nat} (hl : l' + 1 ≤ l) : fLeaf isa + rootStack isa l' ≤ leafStack isa l := by
  have h : (l' + 1) * cycleFrame isa ≤ l * cycleFrame isa := Nat.mul_le_mul_right _ hl
  rw [Nat.add_mul, Nat.one_mul] at h
  have hc := cycle_eq isa
  unfold leafStack subStack progStack rootStack; omega

/-- A packed `ssz_level_leaf` calls nothing. -/
theorem stack_leaf_own (hl : 1 ≤ l) : fLeaf isa ≤ leafStack isa l := by
  have := stack_leaf_child isa hl; omega

theorem rootStack_le_contract (hl : l ≤ Builder.maxLevels) : rootStack isa l ≤ recursiveStack isa := by
  unfold rootStack recursiveStack
  have := Nat.mul_le_mul_right (cycleFrame isa) hl
  omega

theorem progStack_le_contract (hl : l ≤ Builder.maxLevels) : progStack isa l ≤ recursiveStack isa := by
  have := rootStack_le_contract isa hl; unfold progStack; omega

theorem subStack_le_contract (hl : l ≤ Builder.maxLevels) : subStack isa l ≤ recursiveStack isa := by
  have := progStack_le_contract isa hl; unfold subStack; omega

theorem leafStack_le_contract (hl : l ≤ Builder.maxLevels) : leafStack isa l ≤ recursiveStack isa := by
  have := subStack_le_contract isa hl; unfold leafStack; omega

end

end Ssz.Proofs.Reference.CallSite.ProgressiveBounds
