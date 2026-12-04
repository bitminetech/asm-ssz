import SszProofs.Reference.CallSiteMeasure
import SszProofs.Reference.CallSiteProgressiveBounds
import SszProofs.Reference.FrameContractRoot
import SszReference.Contract.ssz_level_root
import SszReference.Contract.ssz_subtree_root
import SszReference.Contract.ssz_level_leaf
import SszReference.Contract.ssz_hash_pair
import SszReference.Contract.ssz_child_level
import SszReference.Contract.ssz_progressive_root

/-!
Call-site lemmas, part 6b: cumulative stack and step bounds of the recursion
`ssz_level_root` → `ssz_progressive_root` → `ssz_subtree_root` → `ssz_level_leaf` → `ssz_level_root`
(a level below `SSZ_DEPTH_SPINE` goes from `ssz_level_root` straight to `ssz_subtree_root`), as
functions of the nesting `ℓ = levelsOf D node` (`CallSiteMeasure.lean`).

- The stack bounds `rootStack`, `progStack`, `subStack`, `leafStack` and the `stack_*` inequalities (callee
  bound + own frame ≤ caller bound, one per call edge) are those of `CallSiteProgressiveBounds`, exported
  here; `*_le_contract`: for `ℓ ≤ 12` each bound is at most the contracts' `stackBound`
  (`recursiveStack`);
- `levelsOf_root_le`: the root node of a valid descriptor has `ℓ ≤ 12`, and
  `Measure.child_levels_lt` lowers `ℓ` along every `ssz_level_leaf` → `ssz_level_root` edge.
  Each L0 entry bounds `ℓ` of its own node (its last conjunct, `Frame.MerkleExtra`), so
  `root_stack`, `sub_stack`, `leaf_stack` hold for every entry with no side condition.
- `rootSteps`, `subSteps`, `leafSteps`: step bounds over ISA constants `c` and a bound `K`
  on the leaf count of every level, with the inequalities `steps_*`.
-/
namespace Ssz.Proofs.Reference.CallSite.Bounds

open Ssz.Contract Ssz.Contract.L0 Ssz.Layout Ssz.Proofs.Reference.CallSite.Measure

/-! ## Stack bounds of the cycle with `ssz_progressive_root`

The definitions and the inequalities are those of `CallSiteProgressiveBounds` (four frames in the
cycle: `ssz_level_root`, `ssz_progressive_root`, `ssz_subtree_root`, `ssz_level_leaf`); this namespace
keeps the names the call-site lemmas use. `subStack isa ℓ = rootStack isa ℓ − fRoot isa − fProg isa`, so
`stack_root_sub` (a level below `SSZ_DEPTH_SPINE` calls `ssz_subtree_root` directly) holds with room
to spare. -/

export Ssz.Proofs.Reference.CallSite.ProgressiveBounds
  (fRoot fProg fSub fLeaf hpStack clStack afStack hpStack_eq clStack_eq afStack_eq cycle_eq deepest_eq
   rootStack progStack subStack leafStack
   stack_root_prog stack_root_sub stack_root_hash stack_root_active stack_prog_sub stack_prog_hash
   stack_sub_leaf stack_sub_hash stack_leaf_child stack_leaf_root stack_leaf_own
   rootStack_le_contract progStack_le_contract subStack_le_contract leafStack_le_contract)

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

For every entry the four contracts admit, `1 ≤ ℓ ≤ 12` for `ℓ = levelsOf D node`, so the
`stack_*` inequalities apply and each cumulative bound is at most `recursiveStack`.

The joint induction the ISA proofs run (strong induction on `n`; `EqualAt` as in the ISA `LocalCall`
files, with the stack bound read as `rootStack`/`progStack`/`subStack`/`leafStack isa ℓ` of the node,
which is at most `stackBound` by the lemmas below), with the measure `MeasureP.measure4`:

  ∀ n, (the four conjuncts for `ssz_level_root`, `ssz_progressive_root`, `ssz_subtree_root`,
        `ssz_level_leaf`, each for every entry of measure below `n`) → (the same at `n + 1`).

The step of each conjunct uses at its calls (call lemma, measure, stack, steps):
- `ssz_level_root` → `ssz_subtree_root` (depth below 64): `LevelRootCall.subtreeRoot_call`,
  `MeasureP.measure4_root_sub`, `stack_root_sub`, `ProgressiveBounds.steps_root_sub`;
  → `ssz_progressive_root` (depth 64): `LevelRootCall.progressiveRoot_call`, `MeasureP.measure4_root_prog`,
  `stack_root_prog`, `ProgressiveBounds.steps_root_prog`; → `ssz_active_fields_word` (mixin 2):
  `LevelRootCall.activeFields_call`, `stack_root_active`; → `ssz_hash_pair` (mixin ≠ 0):
  `LevelRootCall.hashPair_call`, `stack_root_hash`;
- `ssz_progressive_root` → `ssz_subtree_root`: `ProgressiveCall.subtreeRoot_call`, `MeasureP.measure4_prog_sub`,
  `stack_prog_sub`, `ProgressiveBounds.steps_prog_sub`; → `ssz_hash_pair`: `ProgressiveCall.hashPair_call`,
  `stack_prog_hash`;
- `ssz_subtree_root` → `ssz_level_leaf`: `SubtreeCall.levelLeaf_call`, `MeasureP.measure4_sub_leaf`,
  `stack_sub_leaf`, `ProgressiveBounds.steps_sub_leaf`; → `ssz_hash_pair`: `SubtreeCall.hashPair_call`,
  `stack_sub_hash`;
- `ssz_level_leaf` → `ssz_child_level`: `LeafCall.childLevel_call`, `stack_leaf_child`;
  → `ssz_level_root` (a leaf that is not a gap): `LeafCall.levelRoot_call`, `Measure.measure4_leaf_root`,
  `Measure.child_levels_lt` with `stack_leaf_root`, `ProgressiveBounds.steps_leaf_root`; packed or a gap:
  `stack_leaf_own`, `ProgressiveBounds.steps_leaf_packed`;
- every entry: `root_stack`, `prog_stack`, `sub_stack`, `leaf_stack` (this section) for `1 ≤ ℓ` and the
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

theorem prog_extra {m : Crypto.Baseline.Memory} {a : ProgressiveRoot.Args} (he : ProgressiveRoot.entry m a) :
    Frame.MerkleExtra m a.ctx a.desc a.node := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, e2, e3, e4, _⟩ := he
  exact ⟨e1, e2, e3, e4⟩

/-- The gap C and gap D conjuncts of the `ssz_progressive_root` entry. -/
theorem prog_shaWork {m : Crypto.Baseline.Memory} {a : ProgressiveRoot.Args} (he : ProgressiveRoot.entry m a) :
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

/-- `ssz_progressive_root`: `1 ≤ ℓ` and `progStack isa ℓ ≤ stackBound`. -/
theorem prog_stack (isa : Isa) {m : Crypto.Baseline.Memory} {a : ProgressiveRoot.Args} (he : ProgressiveRoot.entry m a) :
    1 ≤ levelsOf (ProgressiveRoot.D m a) a.node ∧
      progStack isa (levelsOf (ProgressiveRoot.D m a) a.node) ≤ ProgressiveRoot.spec.stackBound isa m a :=
  ⟨levelsOf_pos he.1.1 he.2.1, progStack_le_contract isa (prog_extra he).2.2.2⟩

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
