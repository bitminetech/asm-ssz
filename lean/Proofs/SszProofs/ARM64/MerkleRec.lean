import SszProofs.ARM64.ssz_level_root.Equal

/-!
The joint induction of `ssz_level_root`, `ssz_subtree_root` and `ssz_level_leaf`.

Statement `Joint n`: for each of the three, `EqualAt` (under the cumulative stack
bound of `MerkleRecDefs`) at every entry, admissible environment and memory whose
measure `CallSite.Measure.measure D node f` (3 × workNeed + rank) is below `n`.
`joint` proves it for every `n` by induction, from one step per function; each step
takes the `EqualAt` of its recursive callee at a smaller measure. `root_step` is
proved; the steps of `ssz_subtree_root` and `ssz_level_leaf` are parameters here
(`SubStep`, `LeafStep`) until their machine proofs land.

`equal_root_of` lifts to the contract's constant stack bound with `equalAt_lift`.
-/

namespace Ssz.ARM64.MerkleRec

open Ssz.Contract Ssz.ARM64.Contract Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

/-- The step of `ssz_subtree_root`: from the leaf calls at a smaller measure. -/
def SubStep : Prop :=
  ∀ e m a, SubtreeRoot.entry m a → subM.admissible e m a →
    (∀ e' m' a', LevelLeaf.entry m' a' →
      measure (LevelLeaf.D m' a') a'.node .leaf < measure (SubtreeRoot.D m a) a.node .subtree →
      leafM.admissible e' m' a' → EqualAt leafSpec stLeaf leafM e' m' a') →
    EqualAt subSpec stSub subM e m a

/-- The step of `ssz_level_leaf`: from the child root call at a smaller measure. -/
def LeafStep : Prop :=
  ∀ e m a, LevelLeaf.entry m a → leafM.admissible e m a →
    (∀ e' m' a', LevelRoot.entry m' a' →
      measure (LevelRoot.D m' a') a'.node .root < measure (LevelLeaf.D m a) a.node .leaf →
      rootM.admissible e' m' a' → EqualAt rootSpec stRoot rootM e' m' a') →
    EqualAt leafSpec stLeaf leafM e m a

/-- The induction statement. -/
def Joint (n : Nat) : Prop :=
  (∀ e m a, LevelRoot.entry m a → measure (LevelRoot.D m a) a.node .root < n → rootM.admissible e m a →
    EqualAt rootSpec stRoot rootM e m a) ∧
  (∀ e m a, SubtreeRoot.entry m a → measure (SubtreeRoot.D m a) a.node .subtree < n → subM.admissible e m a →
    EqualAt subSpec stSub subM e m a) ∧
  (∀ e m a, LevelLeaf.entry m a → measure (LevelLeaf.D m a) a.node .leaf < n → leafM.admissible e m a →
    EqualAt leafSpec stLeaf leafM e m a)

theorem joint (subStep : SubStep) (leafStep : LeafStep) : ∀ n, Joint n
  | 0 => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ihR, ihS, ihL⟩ := joint subStep leafStep n
    refine ⟨fun e m a he hn adm => ?_, fun e m a he hn adm => ?_, fun e m a he hn adm => ?_⟩
    · exact ssz_level_root.root_step he adm fun e' m' a' he' lt adm' => ihS e' m' a' he' (by omega) adm'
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
theorem names_sub_sub : ∀ c ∈ names, c ∈ SubtreeRoot.spec.callees := by decide
theorem names_sub_leaf : ∀ c ∈ names, c ∈ LevelLeaf.spec.callees := by decide

/-- `ssz_level_root` against its contract, from the two other steps. -/
theorem equal_root_of (subStep : SubStep) (leafStep : LeafStep) :
    LevelRoot.spec.Equal .arm64 stRoot (machine LevelRoot.spec 1056 rootArgs) := by
  intro e m a he adm
  have hB := (root_stack .arm64 he).2
  exact equalAt_lift (B := fun m a => rootStack .arm64 (rootLv m a)) adm hB names_sub_root (Nat.le_refl _)
    ((joint subStep leafStep _).1 _ m a he (Nat.lt_succ_self _) (adm_lift adm hB))

end Ssz.ARM64.MerkleRec
