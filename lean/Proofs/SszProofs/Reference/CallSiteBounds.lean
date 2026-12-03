import SszProofs.Reference.CallSiteMeasure
import SszProofs.Reference.FrameContractRoot
import SszReference.Contract.ssz_level_root
import SszReference.Contract.ssz_subtree_root
import SszReference.Contract.ssz_level_leaf
import SszReference.Contract.ssz_hash_pair
import SszReference.Contract.ssz_child_level

/-!
Call-site lemmas, part 6b: cumulative stack and step bounds of the recursion
`ssz_level_root` → `ssz_subtree_root` → `ssz_level_leaf` → `ssz_level_root`, as functions of
the nesting `ℓ = levelsOf D node` (`CallSiteMeasure.lean`).

Frames (bytes each function's own call takes, return address included), as
`Contract.L0.cycleFrame` splits them: x86-64 112 / 128 / 64, ARM64 and RISC-V 144 / 128 / 96
for `ssz_level_root` / `ssz_subtree_root` / `ssz_level_leaf` (ARM64 and RISC-V:
`ENTER n` takes 96 + n bytes, with n = 48, 32, 0 in asm/core/{arm64,riscv64}/ssz.s).

- `rootStack isa ℓ = ℓ × cycleFrame + deepestCall`, `subStack = rootStack − frameRoot`,
  `leafStack = subStack − frameSub`; `stack_*` are the seven inequalities the joint
  induction needs (callee bound + own frame ≤ caller bound);
- `rootStack_le_contract` (and `sub`, `leaf`): for `ℓ ≤ 12` each bound is at most the
  contracts' `stackBound` (`recursiveStack`);
- `levelsOf_root_le`: the root node of a valid descriptor has `ℓ ≤ 12`, and
  `Measure.child_levels_lt` lowers `ℓ` along every `ssz_level_leaf` → `ssz_level_root` edge.
  Each L0 entry bounds `ℓ` of its own node (its last conjunct, `Frame.MerkleExtra`), so
  `root_stack`, `sub_stack`, `leaf_stack` hold for every entry with no side condition.
- `rootSteps`, `subSteps`, `leafSteps`: step bounds over ISA constants `c` and a bound `K`
  on the leaf count of every level, with the inequalities `steps_*`.
-/
namespace Ssz.Proofs.Reference.CallSite.Bounds

open Ssz.Contract Ssz.Contract.L0 Ssz.Layout Ssz.Proofs.Reference.CallSite.Measure

def frameRoot : Isa → Nat
  | .x86_64 => 112
  | .arm64 => 144
  | .riscv64 => 144

def frameSub : Isa → Nat
  | .x86_64 => 128
  | .arm64 => 128
  | .riscv64 => 128

def frameLeaf : Isa → Nat
  | .x86_64 => 64
  | .arm64 => 96
  | .riscv64 => 96

/-- The stack bounds of the two leaf callees, as their contracts give them (`hpStack_eq`, `clStack_eq`). -/
def hpStack : Isa → Nat
  | .x86_64 => 576
  | .arm64 => 512
  | .riscv64 => 576

def clStack : Isa → Nat
  | .x86_64 => 104
  | .arm64 => 128
  | .riscv64 => 128

theorem hpStack_eq (isa : Isa) (m : Crypto.Baseline.Memory) (a : HashPair.Args) :
    HashPair.spec.stackBound isa m a = hpStack isa := by cases isa <;> rfl

theorem clStack_eq (isa : Isa) (m : Crypto.Baseline.Memory) (a : ChildLevel.Args) :
    ChildLevel.spec.stackBound isa m a = clStack isa := by cases isa <;> rfl

theorem cycle_eq (isa : Isa) : cycleFrame isa = frameRoot isa + frameSub isa + frameLeaf isa := by
  cases isa <;> rfl

theorem deepest_eq (isa : Isa) : deepestCall isa = max (clStack isa) (hpStack isa) := by
  cases isa <;> rfl

def rootStack (isa : Isa) (l : Nat) : Nat := l * cycleFrame isa + deepestCall isa
def subStack (isa : Isa) (l : Nat) : Nat := rootStack isa l - frameRoot isa
def leafStack (isa : Isa) (l : Nat) : Nat := subStack isa l - frameSub isa

section
variable (isa : Isa) {l : Nat}

theorem stack_root_sub (hl : 1 ≤ l) : frameRoot isa + subStack isa l ≤ rootStack isa l := by
  unfold subStack rootStack; rw [cycle_eq]
  have : frameRoot isa ≤ l * (frameRoot isa + frameSub isa + frameLeaf isa) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ hl)
  omega

theorem stack_root_hash (hl : 1 ≤ l) : frameRoot isa + hpStack isa ≤ rootStack isa l := by
  unfold rootStack; rw [cycle_eq, deepest_eq]
  have : frameRoot isa ≤ l * (frameRoot isa + frameSub isa + frameLeaf isa) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ hl)
  omega

theorem stack_sub_leaf (hl : 1 ≤ l) : frameSub isa + leafStack isa l ≤ subStack isa l := by
  unfold leafStack subStack rootStack; rw [cycle_eq]
  have : frameRoot isa + frameSub isa ≤ l * (frameRoot isa + frameSub isa + frameLeaf isa) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ hl)
  omega

theorem stack_sub_hash (hl : 1 ≤ l) : frameSub isa + hpStack isa ≤ subStack isa l := by
  unfold subStack rootStack; rw [cycle_eq, deepest_eq]
  have : frameRoot isa + frameSub isa ≤ l * (frameRoot isa + frameSub isa + frameLeaf isa) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ hl)
  omega

theorem stack_leaf_child (hl : 1 ≤ l) : frameLeaf isa + clStack isa ≤ leafStack isa l := by
  unfold leafStack subStack rootStack; rw [cycle_eq, deepest_eq]
  have : frameRoot isa + frameSub isa + frameLeaf isa ≤ l * (frameRoot isa + frameSub isa + frameLeaf isa) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ hl)
  omega

/-- `ssz_level_leaf` of nesting `l` → `ssz_level_root` of a child of nesting `l'` < `l`. -/
theorem stack_leaf_root {l' : Nat} (hl : l' + 1 ≤ l) : frameLeaf isa + rootStack isa l' ≤ leafStack isa l := by
  unfold leafStack subStack rootStack; rw [cycle_eq]
  have h : (l' + 1) * (frameRoot isa + frameSub isa + frameLeaf isa) ≤ l * (frameRoot isa + frameSub isa + frameLeaf isa) :=
    Nat.mul_le_mul_right _ hl
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

/-- A packed `ssz_level_leaf` calls nothing. -/
theorem stack_leaf_own (hl : 1 ≤ l) : frameLeaf isa ≤ leafStack isa l := by
  have := stack_leaf_child isa hl; omega

theorem rootStack_le_contract (hl : l ≤ Builder.maxLevels) : rootStack isa l ≤ recursiveStack isa := by
  unfold rootStack recursiveStack
  have := Nat.mul_le_mul_right (cycleFrame isa) hl
  omega

theorem subStack_le_contract (hl : l ≤ Builder.maxLevels) : subStack isa l ≤ recursiveStack isa := by
  have := rootStack_le_contract isa hl; unfold subStack; omega

theorem leafStack_le_contract (hl : l ≤ Builder.maxLevels) : leafStack isa l ≤ recursiveStack isa := by
  have := subStack_le_contract isa hl; unfold leafStack; omega

end

/-- The root node of a valid descriptor has at most 12 levels. -/
theorem levelsOf_root_le (m : Crypto.Baseline.Memory) (d : Nat) (hv : DescriptorValid m d) :
    levelsOf (descriptorAt m d) (descriptorAt m d).root ≤ Builder.maxLevels := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨x, hx, hle⟩, _⟩ := hv
  unfold levelsOf
  rw [hx]; exact hle

/-- Every node the builder accepts has at least one level. -/
theorem info_levels_pos (D : Descriptor) : ∀ g i (x : Builder.Info), Builder.info D g i = some x → 1 ≤ x.levels
  | 0, _, _, h => by simp [Builder.info] at h
  | g + 1, i, x, h => by
    unfold Builder.info at h
    cases hn : D.node? i with
    | none => simp [hn] at h
    | some n =>
      simp only [hn, bind, Option.bind_some, pure] at h
      by_cases k1 : n.kind = kindBoolean
      · rw [if_pos k1] at h; (cases h; simp only [Builder.finish]; omega)
      rw [if_neg k1] at h
      by_cases k2 : n.kind = kindUint
      · rw [if_pos k2] at h
        by_cases k3 : n.length ∈ [1, 4, 8, 32]
        · rw [if_pos k3] at h; (cases h; simp only [Builder.finish]; omega)
        · rw [if_neg k3] at h; cases h
      rw [if_neg k2] at h
      by_cases k4 : n.kind = kindByteVector
      · rw [if_pos k4] at h; (cases h; simp only [Builder.finish]; omega)
      rw [if_neg k4] at h
      by_cases k5 : n.kind = kindByteList
      · rw [if_pos k5] at h; (cases h; simp only [Builder.finish]; omega)
      rw [if_neg k5] at h
      by_cases k6 : n.kind = kindBitVector
      · rw [if_pos k6] at h; (cases h; simp only [Builder.finish]; omega)
      rw [if_neg k6] at h
      by_cases k7 : n.kind = kindBitList
      · rw [if_pos k7] at h; (cases h; simp only [Builder.finish]; omega)
      rw [if_neg k7] at h
      by_cases k8 : n.kind = kindVector ∨ n.kind = kindList
      · rw [if_pos k8] at h
        cases hb : D.node? n.element with
        | none => rw [hb] at h; cases h
        | some en =>
        cases he : Builder.info D g n.element with
        | none => rw [hb, he] at h; cases h
        | some e =>
        rw [hb, he] at h
        simp only [Option.bind_some] at h
        by_cases k9 : n.kind = kindVector ∧ e.ssz ≠ 0
        · rw [if_pos k9] at h; (cases h; simp only [Builder.finish]; omega)
        · rw [if_neg k9] at h; (cases h; simp only [Builder.finish]; omega)
      rw [if_neg k8] at h
      by_cases k10 : n.kind = kindContainer
      · rw [if_pos k10] at h
        cases hf : D.fieldsOf n with
        | none => rw [hf] at h; cases h
        | some fs =>
        rw [hf] at h
        simp only [Option.bind_some] at h
        by_cases hfe : fs.isEmpty = true
        · rw [if_pos hfe] at h; cases h
        rw [if_neg hfe] at h
        cases hi : List.mapM (fun f => Builder.info D g f.node) fs with
        | none => rw [hi] at h; cases h
        | some infos =>
        rw [hi] at h
        simp only [Option.bind_some] at h
        by_cases hv : (infos.any fun f => decide (f.ssz = 0)) = true
        · rw [if_pos hv] at h; (cases h; simp only [Builder.finish]; omega)
        · rw [if_neg hv] at h; (cases h; simp only [Builder.finish]; omega)
      rw [if_neg k10] at h; cases h

/-- The node of a level has at least one level. -/
theorem levelsOf_pos {m : Crypto.Baseline.Memory} {d i : Nat} {s : SlotRef} {L : Level} (hv : DescriptorValid m d)
    (hL : LevelOf (descriptorAt m d) m i s L) : 1 ≤ levelsOf (descriptorAt m d) i := by
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  obtain ⟨_, x, _, hx, _⟩ := hN i hL.1.1
  unfold levelsOf
  rw [hx]; exact info_levels_pos _ _ _ _ hx

/-! ## Stack bounds of every entry

For every entry the three contracts admit, `1 ≤ ℓ ≤ 12` for `ℓ = levelsOf D node`, so the
`stack_*` inequalities apply and each cumulative bound is at most `recursiveStack`.

The joint induction the ISA proofs run (with `LocalCall.equal_of_induction`-style strong
induction on `n`; `EqualAt` as in the ISA `LocalCall` files, with the stack bound read as
`rootStack`/`subStack`/`leafStack isa ℓ` of the node, which is at most `stackBound` by the
lemmas below):

  ∀ n,
    (∀ m a, LevelRoot.entry m a → Measure.measure (LevelRoot.D m a) a.node .root < n →
        EqualAt LevelRoot.spec isa stepRoot M m a) ∧
    (∀ m a, SubtreeRoot.entry m a → Measure.measure (SubtreeRoot.D m a) a.node .subtree < n →
        EqualAt SubtreeRoot.spec isa stepSub M m a) ∧
    (∀ m a, LevelLeaf.entry m a → Measure.measure (LevelLeaf.D m a) a.node .leaf < n →
        EqualAt LevelLeaf.spec isa stepLeaf M m a)
  →
    (the same three at `n + 1`).

The step of each conjunct uses at its calls:
- `ssz_level_root` → `ssz_subtree_root`: `LevelRootCall.subtreeRoot_call`, `Measure.measure_root_sub`,
  `stack_root_sub`, `steps_root_sub`; → `ssz_hash_pair`: `LevelRootCall.hashPair_call`, `stack_root_hash`;
- `ssz_subtree_root` → `ssz_level_leaf`: `SubtreeCall.levelLeaf_call`, `Measure.measure_sub_leaf`,
  `stack_sub_leaf`, `steps_sub_leaf`; → `ssz_hash_pair`: `SubtreeCall.hashPair_call`, `stack_sub_hash`;
- `ssz_level_leaf` → `ssz_child_level`: `LeafCall.childLevel_call`, `stack_leaf_child`;
  → `ssz_level_root`: `LeafCall.levelRoot_call`, `Measure.measure_leaf_root`,
  `Measure.child_levels_lt` with `stack_leaf_root`, `steps_leaf_root`; packed: `stack_leaf_own`,
  `steps_leaf_packed`;
- every entry: `root_stack`, `sub_stack`, `leaf_stack` (this section) for `1 ≤ ℓ` and the
  contract's `stackBound`. -/

theorem root_extra {m : Crypto.Baseline.Memory} {a : LevelRoot.Args} (he : LevelRoot.entry m a) :
    Frame.MerkleExtra m a.ctx a.desc a.node := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, e2, e3, e4, _⟩ := he
  exact ⟨e1, e2, e3, e4⟩

/-- The gap C and gap D conjuncts of the `ssz_level_root` entry. -/
theorem root_shaWork {m : Crypto.Baseline.Memory} {a : LevelRoot.Args} (he : LevelRoot.entry m a) :
    Frame.ShaApart m a.ctx a.desc a.node a.slot ∧ a.work + workSize m a.work < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c1, c2, hW⟩ := he
  exact ⟨⟨c1, c2⟩, hW⟩

theorem sub_extra {m : Crypto.Baseline.Memory} {a : SubtreeRoot.Args} (he : SubtreeRoot.entry m a) :
    Frame.MerkleExtra m a.ctx a.desc a.node := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, e2, e3, e4, _⟩ := he
  exact ⟨e1, e2, e3, e4⟩

/-- The gap C and gap D conjuncts of the `ssz_subtree_root` entry. -/
theorem sub_shaWork {m : Crypto.Baseline.Memory} {a : SubtreeRoot.Args} (he : SubtreeRoot.entry m a) :
    Frame.ShaApart m a.ctx a.desc a.node a.slot ∧ a.work + workSize m a.work < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c1, c2, hW⟩ := he
  exact ⟨⟨c1, c2⟩, hW⟩

theorem leaf_extra {m : Crypto.Baseline.Memory} {a : LevelLeaf.Args} (he : LevelLeaf.entry m a) :
    Frame.MerkleExtra m a.ctx a.desc a.node := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, e2, e3, e4, _⟩ := he
  exact ⟨e1, e2, e3, e4⟩

/-- The gap C and gap D conjuncts of the `ssz_level_leaf` entry. -/
theorem leaf_shaWork {m : Crypto.Baseline.Memory} {a : LevelLeaf.Args} (he : LevelLeaf.entry m a) :
    Frame.ShaApart m a.ctx a.desc a.node a.slot ∧
      ((LevelLeaf.L m a).mode ≠ modePacked → a.work + workSize m a.work < 2 ^ 64) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c1, c2, hW⟩ := he
  exact ⟨⟨c1, c2⟩, hW⟩

/-- `ssz_level_root`: `1 ≤ ℓ` and `rootStack isa ℓ ≤ stackBound`. -/
theorem root_stack (isa : Isa) {m : Crypto.Baseline.Memory} {a : LevelRoot.Args} (he : LevelRoot.entry m a) :
    1 ≤ levelsOf (LevelRoot.D m a) a.node ∧
      rootStack isa (levelsOf (LevelRoot.D m a) a.node) ≤ LevelRoot.spec.stackBound isa m a :=
  ⟨levelsOf_pos he.1.1 he.2.1, rootStack_le_contract isa (root_extra he).2.2.2⟩

/-- `ssz_subtree_root`: `1 ≤ ℓ` and `subStack isa ℓ ≤ stackBound`. -/
theorem sub_stack (isa : Isa) {m : Crypto.Baseline.Memory} {a : SubtreeRoot.Args} (he : SubtreeRoot.entry m a) :
    1 ≤ levelsOf (SubtreeRoot.D m a) a.node ∧
      subStack isa (levelsOf (SubtreeRoot.D m a) a.node) ≤ SubtreeRoot.spec.stackBound isa m a :=
  ⟨levelsOf_pos he.1.1 he.2.1, subStack_le_contract isa (sub_extra he).2.2.2⟩

/-- `ssz_level_leaf`: `1 ≤ ℓ` and `leafStack isa ℓ ≤ stackBound`. -/
theorem leaf_stack (isa : Isa) {m : Crypto.Baseline.Memory} {a : LevelLeaf.Args} (he : LevelLeaf.entry m a) :
    1 ≤ levelsOf (LevelLeaf.D m a) a.node ∧
      leafStack isa (levelsOf (LevelLeaf.D m a) a.node) ≤ LevelLeaf.spec.stackBound isa m a :=
  ⟨levelsOf_pos he.1.1 he.2.1, leafStack_le_contract isa (leaf_extra he).2.2.2⟩

/-! ## Step bounds -/

/-- Per-ISA step constants: the instructions of each function outside its callees, per
leaf turn, per hash call, and the step bounds of the two leaf callees. -/
structure StepConsts where
  root : Nat
  sub : Nat
  leaf : Nat
  loop : Nat
  packed : Nat
  hash : Nat
  hp : Nat
  cl : Nat

/-- Step bounds as functions of the nesting `l` and a bound `K` on the leaf count of every
level below: a subtree runs at most `K` leaf turns, at most `K` merges and at most 64
closing hashes. -/
def rootSteps (c : StepConsts) (K : Nat) : Nat → Nat
  | 0 => c.root + c.hp + (c.sub + K * (c.leaf + c.packed + c.loop) + (K + 64) * (c.hp + c.hash))
  | l + 1 => c.root + c.hp + (c.sub + K * (c.leaf + c.packed + c.cl + rootSteps c K l + c.loop) +
      (K + 64) * (c.hp + c.hash))

def leafSteps (c : StepConsts) (K : Nat) : Nat → Nat
  | 0 => c.leaf + c.packed
  | l + 1 => c.leaf + c.packed + c.cl + rootSteps c K l

def subSteps (c : StepConsts) (K l : Nat) : Nat := c.sub + K * (leafSteps c K l + c.loop) + (K + 64) * (c.hp + c.hash)

theorem steps_root_sub (c : StepConsts) (K l : Nat) : c.root + c.hp + subSteps c K l ≤ rootSteps c K l := by
  cases l <;> exact Nat.le_refl _

theorem steps_leaf_root (c : StepConsts) (K l : Nat) : c.leaf + c.cl + rootSteps c K l ≤ leafSteps c K (l + 1) := by
  simp only [leafSteps]; omega

theorem steps_leaf_packed (c : StepConsts) (K l : Nat) : c.leaf + c.packed ≤ leafSteps c K l := by
  cases l <;> simp only [leafSteps] <;> omega

theorem rootSteps_mono (c : StepConsts) (K : Nat) : ∀ l, rootSteps c K l ≤ rootSteps c K (l + 1)
  | 0 => by
    show c.root + c.hp + (c.sub + K * (c.leaf + c.packed + c.loop) + (K + 64) * (c.hp + c.hash)) ≤
      c.root + c.hp + (c.sub + K * (c.leaf + c.packed + c.cl + rootSteps c K 0 + c.loop) + (K + 64) * (c.hp + c.hash))
    have := Nat.mul_le_mul_left K (show c.leaf + c.packed + c.loop ≤
      c.leaf + c.packed + c.cl + rootSteps c K 0 + c.loop by omega)
    omega
  | l + 1 => by
    have ih := rootSteps_mono c K l
    show c.root + c.hp + (c.sub + K * (c.leaf + c.packed + c.cl + rootSteps c K l + c.loop) + (K + 64) * (c.hp + c.hash)) ≤
      c.root + c.hp + (c.sub + K * (c.leaf + c.packed + c.cl + rootSteps c K (l + 1) + c.loop) +
        (K + 64) * (c.hp + c.hash))
    have := Nat.mul_le_mul_left K (show c.leaf + c.packed + c.cl + rootSteps c K l + c.loop ≤
      c.leaf + c.packed + c.cl + rootSteps c K (l + 1) + c.loop by omega)
    omega

theorem leafSteps_mono (c : StepConsts) (K : Nat) : ∀ l, leafSteps c K l ≤ leafSteps c K (l + 1)
  | 0 => by simp only [leafSteps]; omega
  | l + 1 => by
    have := rootSteps_mono c K l
    show c.leaf + c.packed + c.cl + rootSteps c K l ≤ c.leaf + c.packed + c.cl + rootSteps c K (l + 1)
    omega

theorem steps_sub_leaf (c : StepConsts) (K l : Nat) : c.sub + K * (leafSteps c K l + c.loop) ≤ subSteps c K l := by
  unfold subSteps; omega

end Ssz.Proofs.Reference.CallSite.Bounds
