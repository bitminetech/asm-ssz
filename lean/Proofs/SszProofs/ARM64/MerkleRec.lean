import SszProofs.ARM64.MerkleRecSteps

/-!
The joint induction of `ssz_level_root`, `ssz_progressive_root`, `ssz_subtree_root` and
`ssz_level_leaf` (MerkleRec), at the tight stack bounds `tR`, `tP`, `tS`, `tL` of `MerkleRecDefs`.

Statement `Joint n`: for each of the four, `EqualAt` (under the tight stack bound of
`MerkleRecDefs`) at every entry, admissible environment and memory whose measure
`MeasureP.measure4 D node f` (4 × workNeed + rank) is below `n`. `joint` proves it for every `n`
by induction from the four steps of `MerkleRecSteps`; each step takes the `EqualAt` of its
recursive callees at a smaller measure.

`adm_lift` takes an entry admissible under the contract's stack bound to the tight one, and
`equal_*_of` lift the result to the contracts' constant bound with `equalAt_lift`
(MerkleRecBase). Callers with a grant between the tight and the contract bound use the tight
form `joint` and `adm_lift` directly.
-/

namespace Ssz.ARM64.MerkleRec

open Ssz.Contract Ssz.ARM64.Contract Ssz.Proofs.Reference.CallSite.MeasureP

/-- The induction statement. -/
def Joint (n : Nat) : Prop :=
  (∀ e m a, LevelRoot.entry m a → measure4 (LevelRoot.D m a) a.node .root < n → rootM.admissible e m a →
    EqualAt rootSpec stRoot rootM e m a) ∧
  (∀ e m a, ProgressiveRoot.entry m a → measure4 (ProgressiveRoot.D m a) a.node .progressive < n →
    progM.admissible e m a → EqualAt progSpec stProg progM e m a) ∧
  (∀ e m a, SubtreeRoot.entry m a → measure4 (SubtreeRoot.D m a) a.node .subtree < n → subM.admissible e m a →
    EqualAt subSpec stSub subM e m a) ∧
  (∀ e m a, LevelLeaf.entry m a → measure4 (LevelLeaf.D m a) a.node .leaf < n → leafM.admissible e m a →
    EqualAt leafSpec stLeaf leafM e m a)

theorem joint (rootStep : RootStep) (progStep : ProgStep) (subStep : SubStep) (leafStep : LeafStep) :
    ∀ n, Joint n
  | 0 => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ihR, ihP, ihS, ihL⟩ := joint rootStep progStep subStep leafStep n
    refine ⟨fun e m a he hn adm => ?_, fun e m a he hn adm => ?_, fun e m a he hn adm => ?_,
      fun e m a he hn adm => ?_⟩
    · exact rootStep e m a he adm (fun e' m' a' he' lt adm' => ihS e' m' a' he' (by omega) adm')
        (fun e' m' a' he' lt adm' => ihP e' m' a' he' (by omega) adm')
    · exact progStep e m a he adm fun e' m' a' he' lt adm' => ihS e' m' a' he' (by omega) adm'
    · exact subStep e m a he adm fun e' m' a' he' lt adm' => ihL e' m' a' he' (by omega) adm'
    · exact leafStep e m a he adm fun e' m' a' he' lt adm' => ihR e' m' a' he' (by omega) adm'

/-- An entry admissible under the contract's stack bound is admissible under a smaller one. -/
theorem adm_lift {Args : Type} {spec : Spec Args} {B : Bytes → Args → Nat} {names' : List String}
    {offset : Nat} {args : Args → List Nat} {e : Env} {m : Bytes} {a : Args}
    (adm : (machine spec offset args).admissible e m a) (hB : B m a ≤ spec.stackBound .arm64 m a) :
    (machine (withStack spec B names') offset args).admissible { e with stackBytes := B m a } m a := by
  have A : Admissible offset (args a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m := adm
  have sub : ∀ p, stack { e with stackBytes := B m a } p → stack e p := by
    intro p hp; unfold stack at hp ⊢; simp only at hp; rw [A.stackBytes]; omega
  exact { linked := A.linked, placed := A.placed, running := A.running, pc := A.pc, memory := A.memory,
          argRegs := A.argRegs, argFit := A.argFit, spAligned := A.spAligned, stackBytes := rfl,
          stackRoom := Nat.le_trans hB A.stackRoom,
          stackApart := fun p hp => A.stackApart p (sub p hp), dataApart := A.dataApart,
          stackPerm := fun p hp => A.stackPerm p (sub p hp), readPerm := A.readPerm, writePerm := A.writePerm }

theorem names_sub_root : ∀ c ∈ names, c ∈ LevelRoot.spec.callees := by decide
theorem names_sub_prog : ∀ c ∈ names, c ∈ ProgressiveRoot.spec.callees := by decide
theorem names_sub_sub : ∀ c ∈ names, c ∈ SubtreeRoot.spec.callees := by decide
theorem names_sub_leaf : ∀ c ∈ names, c ∈ LevelLeaf.spec.callees := by decide

/-- `ssz_level_root` against its contract, from the four steps. -/
theorem equal_root_of (rootStep : RootStep) (progStep : ProgStep) (subStep : SubStep) (leafStep : LeafStep) :
    LevelRoot.spec.Equal .arm64 stRoot (machine LevelRoot.spec 1216 rootArgs) := by
  intro e m a he adm
  have hB := (root_stackT he).2
  exact equalAt_lift (B := fun m a => tR (rootLv m a)) adm hB names_sub_root (Nat.le_refl _)
    ((joint rootStep progStep subStep leafStep _).1 _ m a he (Nat.lt_succ_self _) (adm_lift adm hB))

/-- `ssz_progressive_root` against its contract, from the four steps. -/
theorem equal_prog_of (rootStep : RootStep) (progStep : ProgStep) (subStep : SubStep) (leafStep : LeafStep) :
    ProgressiveRoot.spec.Equal .arm64 stProg (machine ProgressiveRoot.spec 1920 progArgs) := by
  intro e m a he adm
  have hB := (prog_stackT he).2
  exact equalAt_lift (B := fun m a => tP (progLv m a)) adm hB names_sub_prog (Nat.le_refl _)
    ((joint rootStep progStep subStep leafStep _).2.1 _ m a he (Nat.lt_succ_self _) (adm_lift adm hB))

/-- `ssz_subtree_root` against its contract, from the four steps. -/
theorem equal_sub_of (rootStep : RootStep) (progStep : ProgStep) (subStep : SubStep) (leafStep : LeafStep) :
    SubtreeRoot.spec.Equal .arm64 stSub (machine SubtreeRoot.spec 1424 subArgs) := by
  intro e m a he adm
  have hB := (sub_stackT he).2
  exact equalAt_lift (B := fun m a => tS (subLv m a)) adm hB names_sub_sub (Nat.le_refl _)
    ((joint rootStep progStep subStep leafStep _).2.2.1 _ m a he (Nat.lt_succ_self _) (adm_lift adm hB))

/-- `ssz_level_leaf` against its contract, from the four steps. -/
theorem equal_leaf_of (rootStep : RootStep) (progStep : ProgStep) (subStep : SubStep) (leafStep : LeafStep) :
    LevelLeaf.spec.Equal .arm64 stLeaf (machine LevelLeaf.spec 976 leafArgs) := by
  intro e m a he adm
  have hB := (leaf_stackT he).2
  exact equalAt_lift (B := fun m a => tL (leafLv m a)) adm hB names_sub_leaf (Nat.le_refl _)
    ((joint rootStep progStep subStep leafStep _).2.2.2 _ m a he (Nat.lt_succ_self _) (adm_lift adm hB))

end Ssz.ARM64.MerkleRec
