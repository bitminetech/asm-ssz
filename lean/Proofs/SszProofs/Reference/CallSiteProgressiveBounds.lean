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
  (`recursiveStack`);
- step bounds (`StepConstsP`, `rootStepsP`, `progStepsP`, `subStepsP`, `leafStepsP`): the shape of
  `CallSite.Bounds.rootSteps` for the cycle with `ssz_progressive_root`, with the inequalities
  `steps_root_sub`, `steps_root_prog`, `steps_prog_sub`, `steps_sub_leaf`, `steps_leaf_root`,
  `steps_leaf_packed` (each call's own steps plus the callee's bound at most the caller's bound) and
  the monotonicity in the nesting.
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

/-! ## Step bounds -/

/-- Per-ISA step constants. `root`, `prog`, `sub`, `leaf`: the instructions of each function outside its
callees and loops (generous); `loop`: per leaf turn of `ssz_subtree_root` outside its callees; `packed`:
a packed leaf; `hash`: per hash call of a loop outside the callee; `spine`: per spine level of
`ssz_progressive_root` outside its callees; `hp`, `cl`, `af`: the step bounds of `ssz_hash_pair`,
`ssz_child_level` and `ssz_active_fields_word`. -/
structure StepConstsP where
  root : Nat
  prog : Nat
  sub : Nat
  leaf : Nat
  loop : Nat
  packed : Nat
  hash : Nat
  spine : Nat
  hp : Nat
  cl : Nat
  af : Nat

/-- `ssz_subtree_root`: at most `K` leaf turns, `K` merges and 64 closing hashes, a leaf costing `leafB`. -/
def subBody (c : StepConstsP) (K leafB : Nat) : Nat :=
  c.sub + K * (leafB + c.loop) + (K + 64) * (c.hp + c.hash)

/-- `ssz_progressive_root`: at most 33 spine levels, each with one `ssz_subtree_root` call and one
`ssz_hash_pair` call. -/
def progBody (c : StepConstsP) (K leafB : Nat) : Nat :=
  c.prog + 33 * (c.spine + subBody c K leafB + c.hp + c.hash)

/-- `ssz_level_root` at nesting `l`: its own steps, the mix-in (`hp`, `af`), and both of its callees
`ssz_subtree_root` (below depth 64) and `ssz_progressive_root` (at depth 64), summed. -/
def rootStepsP (c : StepConstsP) (K : Nat) : Nat → Nat
  | 0 => c.root + c.hp + c.af + subBody c K (c.leaf + c.packed) + progBody c K (c.leaf + c.packed)
  | l + 1 => c.root + c.hp + c.af + subBody c K (c.leaf + c.packed + c.cl + rootStepsP c K l) +
      progBody c K (c.leaf + c.packed + c.cl + rootStepsP c K l)

def leafStepsP (c : StepConstsP) (K : Nat) : Nat → Nat
  | 0 => c.leaf + c.packed
  | l + 1 => c.leaf + c.packed + c.cl + rootStepsP c K l

def subStepsP (c : StepConstsP) (K l : Nat) : Nat := subBody c K (leafStepsP c K l)

def progStepsP (c : StepConstsP) (K l : Nat) : Nat := progBody c K (leafStepsP c K l)

theorem rootStepsP_eq (c : StepConstsP) (K l : Nat) :
    rootStepsP c K l = c.root + c.hp + c.af + subStepsP c K l + progStepsP c K l := by
  cases l <;> rfl

/-- `ssz_level_root` → `ssz_subtree_root` (a level below depth 64), with the mix-in. -/
theorem steps_root_sub (c : StepConstsP) (K l : Nat) : c.root + c.hp + c.af + subStepsP c K l ≤ rootStepsP c K l := by
  rw [rootStepsP_eq]; omega

/-- `ssz_level_root` → `ssz_progressive_root` (depth 64), with the mix-in. -/
theorem steps_root_prog (c : StepConstsP) (K l : Nat) : c.root + c.hp + c.af + progStepsP c K l ≤ rootStepsP c K l := by
  rw [rootStepsP_eq]; omega

/-- `ssz_progressive_root` → `ssz_subtree_root`, one spine level (its own steps, the closing hash). -/
theorem steps_prog_sub (c : StepConstsP) (K l : Nat) :
    c.prog + (c.spine + c.hp + c.hash) + subStepsP c K l ≤ progStepsP c K l := by
  unfold progStepsP progBody subStepsP; omega

/-- `ssz_subtree_root` → `ssz_level_leaf`. -/
theorem steps_sub_leaf (c : StepConstsP) (K l : Nat) :
    c.sub + K * (leafStepsP c K l + c.loop) ≤ subStepsP c K l := by
  unfold subStepsP subBody; omega

/-- `ssz_level_leaf` → `ssz_level_root` of a child with one level less. -/
theorem steps_leaf_root (c : StepConstsP) (K l : Nat) :
    c.leaf + c.cl + rootStepsP c K l ≤ leafStepsP c K (l + 1) := by
  simp only [leafStepsP]; omega

theorem steps_leaf_packed (c : StepConstsP) (K l : Nat) : c.leaf + c.packed ≤ leafStepsP c K l := by
  cases l <;> simp only [leafStepsP] <;> omega

theorem subBody_mono (c : StepConstsP) (K : Nat) {b b' : Nat} (h : b ≤ b') : subBody c K b ≤ subBody c K b' := by
  unfold subBody
  have := Nat.mul_le_mul_left K (show b + c.loop ≤ b' + c.loop by omega)
  omega

theorem progBody_mono (c : StepConstsP) (K : Nat) {b b' : Nat} (h : b ≤ b') : progBody c K b ≤ progBody c K b' := by
  unfold progBody
  have := subBody_mono c K h
  omega

theorem rootStepsP_mono (c : StepConstsP) (K : Nat) : ∀ l, rootStepsP c K l ≤ rootStepsP c K (l + 1)
  | 0 => by
    show rootStepsP c K 0 ≤ rootStepsP c K 1
    have h1 := subBody_mono c K (show c.leaf + c.packed ≤ c.leaf + c.packed + c.cl + rootStepsP c K 0 by omega)
    have h2 := progBody_mono c K (show c.leaf + c.packed ≤ c.leaf + c.packed + c.cl + rootStepsP c K 0 by omega)
    have e1 : rootStepsP c K 0 = c.root + c.hp + c.af + subBody c K (c.leaf + c.packed) +
      progBody c K (c.leaf + c.packed) := rfl
    have e2 : rootStepsP c K 1 = c.root + c.hp + c.af + subBody c K (c.leaf + c.packed + c.cl + rootStepsP c K 0) +
      progBody c K (c.leaf + c.packed + c.cl + rootStepsP c K 0) := rfl
    omega
  | l + 1 => by
    have ih := rootStepsP_mono c K l
    have h1 := subBody_mono c K (show c.leaf + c.packed + c.cl + rootStepsP c K l ≤
      c.leaf + c.packed + c.cl + rootStepsP c K (l + 1) by omega)
    have h2 := progBody_mono c K (show c.leaf + c.packed + c.cl + rootStepsP c K l ≤
      c.leaf + c.packed + c.cl + rootStepsP c K (l + 1) by omega)
    have e1 : rootStepsP c K (l + 1) = c.root + c.hp + c.af +
      subBody c K (c.leaf + c.packed + c.cl + rootStepsP c K l) +
      progBody c K (c.leaf + c.packed + c.cl + rootStepsP c K l) := rfl
    have e2 : rootStepsP c K (l + 1 + 1) = c.root + c.hp + c.af +
      subBody c K (c.leaf + c.packed + c.cl + rootStepsP c K (l + 1)) +
      progBody c K (c.leaf + c.packed + c.cl + rootStepsP c K (l + 1)) := rfl
    omega

theorem leafStepsP_mono (c : StepConstsP) (K : Nat) : ∀ l, leafStepsP c K l ≤ leafStepsP c K (l + 1)
  | 0 => by simp only [leafStepsP]; omega
  | l + 1 => by
    have := rootStepsP_mono c K l
    show c.leaf + c.packed + c.cl + rootStepsP c K l ≤ c.leaf + c.packed + c.cl + rootStepsP c K (l + 1)
    omega

end Ssz.Proofs.Reference.CallSite.ProgressiveBounds
