import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TRoot.Equal
import SszProofs.ARM64.MerkleRec

/-!
The joint induction of `ssz_level_root`, `ssz_subtree_root` and `ssz_level_leaf` at
the tight stack bounds of `TDefs` (`rootT`, `subT`, `leafT`).

`JointT n`: each of the three meets `EqualAt` under its tight bound at every entry
whose measure is below `n`. `jointT` proves it from the three steps; the step of
`ssz_level_root` is `ssz_level_root.T.root_step`, the other two are the parameters
`SubStepT`, `LeafStepT` (proved in `TSub/Equal.lean` and `TLeaf/Equal.lean`).
-/

namespace Ssz.ARM64.MerkleRec

open Ssz.Contract Ssz.ARM64.Contract Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

/-- The step of `ssz_subtree_root` at the tight bounds. -/
def SubStepT : Prop :=
  ∀ e m a, SubtreeRoot.entry m a → subMT.admissible e m a →
    (∀ e' m' a', LevelLeaf.entry m' a' →
      measure (LevelLeaf.D m' a') a'.node .leaf < measure (SubtreeRoot.D m a) a.node .subtree →
      leafMT.admissible e' m' a' → EqualAt leafSpecT stLeaf leafMT e' m' a') →
    EqualAt subSpecT stSub subMT e m a

/-- The step of `ssz_level_leaf` at the tight bounds. -/
def LeafStepT : Prop :=
  ∀ e m a, LevelLeaf.entry m a → leafMT.admissible e m a →
    (∀ e' m' a', LevelRoot.entry m' a' →
      measure (LevelRoot.D m' a') a'.node .root < measure (LevelLeaf.D m a) a.node .leaf →
      rootMT.admissible e' m' a' → EqualAt rootSpecT stRoot rootMT e' m' a') →
    EqualAt leafSpecT stLeaf leafMT e m a

/-- The induction statement at the tight bounds. -/
def JointT (n : Nat) : Prop :=
  (∀ e m a, LevelRoot.entry m a → measure (LevelRoot.D m a) a.node .root < n → rootMT.admissible e m a →
    EqualAt rootSpecT stRoot rootMT e m a) ∧
  (∀ e m a, SubtreeRoot.entry m a → measure (SubtreeRoot.D m a) a.node .subtree < n → subMT.admissible e m a →
    EqualAt subSpecT stSub subMT e m a) ∧
  (∀ e m a, LevelLeaf.entry m a → measure (LevelLeaf.D m a) a.node .leaf < n → leafMT.admissible e m a →
    EqualAt leafSpecT stLeaf leafMT e m a)

theorem jointT (subStep : SubStepT) (leafStep : LeafStepT) : ∀ n, JointT n
  | 0 => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ihR, ihS, ihL⟩ := jointT subStep leafStep n
    refine ⟨fun e m a he hn adm => ?_, fun e m a he hn adm => ?_, fun e m a he hn adm => ?_⟩
    · exact ssz_level_root.T.root_step he adm fun e' m' a' he' lt adm' => ihS e' m' a' he' (by omega) adm'
    · exact subStep e m a he adm fun e' m' a' he' lt adm' => ihL e' m' a' he' (by omega) adm'
    · exact leafStep e m a he adm fun e' m' a' he' lt adm' => ihR e' m' a' he' (by omega) adm'

end Ssz.ARM64.MerkleRec
