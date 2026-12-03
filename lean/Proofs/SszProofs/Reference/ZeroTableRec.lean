import EthLib.Serialization.Ssz.Merkle.Tree

/-! The recurrence of EthLib's zero roots, read from the definition of
`zeroRoots` without evaluating a hash: `zeroSubtree 0` is the zero chunk and
`zeroSubtree (d + 1) = combine (zeroSubtree d) (zeroSubtree d)`. -/

namespace Ssz.Proofs.Reference.ZeroTable

open EthLib.Serialization.Ssz

/-- The root of the all-zero tree of depth `d`, folded level by level. -/
abbrev Z (d : Nat) : ByteArray := zeroRoot combine zeroChunk d

theorem Z_succ (d : Nat) : Z (d + 1) = combine (Z d) (Z d) := rfl

/-- The recording step of `zeroRoots`. -/
private def record (left right : ByteArray) : StateM (Array ByteArray) ByteArray :=
  modifyGet fun table => let parent := combine left right; (parent, table.push parent)

/-- Running the recorded fold of depth `n` returns `Z n` and appends `Z 1` to `Z n`. -/
private theorem run_record (n : Nat) (t : Array ByteArray) :
    (zeroRootM record zeroChunk n).run t =
      (Z n, ⟨t.toList ++ (List.range n).map fun i => Z (i + 1)⟩) := by
  induction n generalizing t with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.append_nil]
    rfl
  | succ n ih =>
    have h : (zeroRootM record zeroChunk (n + 1)).run t =
        (record (Z n) (Z n)).run ((zeroRootM record zeroChunk n).run t).2 := by
      simp only [zeroRootM]
      rw [StateT.run_bind, ih]
      rfl
    rw [h, ih]
    simp only [record, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      List.range_succ, List.map_append, List.map_cons, List.map_nil]
    show (combine (Z n) (Z n), _) = (Z (n + 1), _)
    refine Prod.ext rfl ?_
    apply Array.ext'
    simp [Z_succ]

/-- EthLib's table holds `Z 0` to `Z 64`. -/
theorem zeroRoots_eq : zeroRoots = ⟨(List.range 65).map Z⟩ := by
  have h := congrArg Prod.snd (run_record maxZeroDepth #[zeroChunk])
  simp only [zeroRoots]
  refine h.trans ?_
  apply Array.ext'
  show [zeroChunk] ++ List.map (fun i => Z (i + 1)) (List.range 64) = List.map Z (List.range 65)
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

/-- `zeroSubtree` is the folded root at every depth. -/
theorem zeroSubtree_eq_Z (d : Nat) : zeroSubtree d = Z d := by
  unfold zeroSubtree
  rw [zeroRoots_eq]
  by_cases hd : d < 65
  · simp [hd]
  · simp [hd]

theorem zeroSubtree_zero : zeroSubtree 0 = zeroChunk := by
  rw [zeroSubtree_eq_Z]; rfl

/-- The recurrence of the zero roots, at every depth. -/
theorem zeroSubtree_succ (d : Nat) :
    zeroSubtree (d + 1) = combine (zeroSubtree d) (zeroSubtree d) := by
  rw [zeroSubtree_eq_Z, zeroSubtree_eq_Z]; rfl

end Ssz.Proofs.Reference.ZeroTable
