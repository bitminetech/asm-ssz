import SszProofs.X86_64.ssz_build_proof.Levels2

/-! The contract result of `ssz_build_proof` on the machine's exits, through
`BuildProof.result_iff_walk` (`walkRef`, the loop-level reference on the caller's level):
- `walk_zero`, `walk_one`, `walk_scr`: the refusals before pass 0;
- `walk_err`, `walk_ok`: past them, `walkRef` is the top level of `proofLevels` (`topR`) and the
  branch size check;
- `levels_len`: the nodes of `topR` number `D` (`BuildProofWalk.walk_length`);
- `nodes_eq`: the nodes written by pass 1 (`Written`) read back as `branchNodes`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

/-- The loop-level reference of `ssz_build_proof` (`BuildProof.result_iff_walk`). -/
abbrev walkRef (m : Bytes) (a : Args) : Except Nat (List ByteArray) :=
  buildProofWalk (descriptorAt m a.type) m
    (valueLevelWalk (descriptorAt m a.type) m (descriptorAt m a.type).root (topSlotRef m a.type a.value))
    (index m a) (decide (scratchNeed m a.type ≤ scratchSize m a.scratch)) (branchSize m a.branch)

/-- The passes from the top level: `proofLevels` on the level of the caller's value. -/
abbrev topR (m : Bytes) (a : Args) : Except Nat (List ByteArray) :=
  proofLevels (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type))
    (refL m a (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value)) (index m a) (dOf m a)

section
variable {m : Bytes} {a : Args}

theorem res_error (he : entry m a) {c : Nat} (hw : walkRef m a = .error c) (M : Bytes) : result m a c M := by
  have := BuildProofWalk.BuildProof.result_iff_walk m a c M he
  dsimp only [walkRef] at hw
  rw [hw] at this
  exact this.mpr rfl

theorem walk_zero (h0 : index m a = 0) : walkRef m a = .error Status.NOT_A_GINDEX := by
  unfold walkRef buildProofWalk; rw [if_pos h0]

theorem walk_one (h1 : index m a = 1) : walkRef m a = .error Status.ROOT_HAS_NO_BRANCH := by
  unfold walkRef buildProofWalk; rw [if_neg (by omega), if_pos h1]

theorem walk_scr (h2 : 2 ≤ index m a) (hs : scratchSize m a.scratch < (rootNode m a.type).scratch) :
    walkRef m a = .error Status.BUFFER_TOO_SMALL := by
  have d : decide (scratchNeed m a.type ≤ scratchSize m a.scratch) = false :=
    decide_eq_false (by unfold scratchNeed; omega)
  unfold walkRef buildProofWalk; rw [if_neg (by omega), if_neg (by omega), d, if_pos (show (!false) = true from rfl)]

/-- Past the refusals before pass 0, a refusal of the top level is the result. -/
theorem walk_err (he : entry m a) (h2 : 2 ≤ index m a) (hb : Big m a) {c : Nat} (hr : topR m a = .error c) :
    walkRef m a = .error c := by
  have hk := ValueLevelWalk.kind_ne_zero m a.type he.1.1
  have hsp := ValueLevelWalk.spineOk m a.type he.1.1
  have d : decide (scratchNeed m a.type ≤ scratchSize m a.scratch) = true :=
    decide_eq_true (by unfold scratchNeed; unfold Big at hb; omega)
  have hr' : proofLevels (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type))
      (valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root (topSlotRef m a.type a.value))
      (index m a) (Nat.log2 (index m a)) = .error c := hr
  unfold walkRef buildProofWalk
  rw [if_neg (by omega), if_neg (by omega), d, if_neg (by decide)]
  simp only [ValueLevelWalk.valueLevelWalk_eq _ hk hsp, hr']

/-- Past the refusals before pass 0, the nodes of the top level and the branch size check. -/
theorem walk_ok (he : entry m a) (h2 : 2 ≤ index m a) (hb : Big m a) {rest : List ByteArray}
    (hr : topR m a = .ok rest) :
    walkRef m a = if branchSize m a.branch < 24 + 32 * Nat.log2 (index m a) then .error Status.BUFFER_TOO_SMALL
      else .ok rest.reverse := by
  have hk := ValueLevelWalk.kind_ne_zero m a.type he.1.1
  have hsp := ValueLevelWalk.spineOk m a.type he.1.1
  have d : decide (scratchNeed m a.type ≤ scratchSize m a.scratch) = true :=
    decide_eq_true (by unfold scratchNeed; unfold Big at hb; omega)
  have hr' : proofLevels (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type))
      (valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root (topSlotRef m a.type a.value))
      (index m a) (Nat.log2 (index m a)) = .ok rest := hr
  unfold walkRef buildProofWalk
  rw [if_neg (by omega), if_neg (by omega), d, if_neg (by decide)]
  simp only [ValueLevelWalk.valueLevelWalk_eq _ hk hsp, hr']

/-- The nodes of the top level number `D`. -/
theorem levels_len (he : entry m a) (h2 : 2 ≤ index m a) {rest : List ByteArray} (hr : topR m a = .ok rest) :
    rest.length = dOf m a := by
  obtain ⟨htv, _⟩ := he
  have hv := htv.1
  have hk := ValueLevelWalk.kind_ne_zero m a.type hv
  have hsp := ValueLevelWalk.spineOk m a.type hv
  obtain ⟨desc, v, _, hd, hval⟩ := HashTreeRootWalk.typedValue_some m a.type a.value htv
  unfold topR at hr
  rw [BuildProofWalk.levels_eq _ hk hsp m _ _ _ _] at hr
  cases hw : walkLevel (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type))
      (valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value))
      (index m a) (dOf m a) with
  | error c => rw [hw] at hr; cases hr
  | ok nodes =>
    rw [hw] at hr
    simp only [Except.map, Except.ok.injEq] at hr
    rw [← hr, List.length_reverse]
    exact BuildProofWalk.walk_length m a.type a.value desc v hv hval hd _ h2 nodes hw

/-- The nodes pass 1 wrote, read back through the branch header. -/
theorem nodes_eq {M : Mem} {rest : List ByteArray} (hl : rest.length = dOf m a) (w : Written m a M rest)
    (off : u64At (fun p => M.read p) (a.branch + 8) = 24)
    (cnt : u64At (fun p => M.read p) (a.branch + 16) = dOf m a) :
    branchNodes (fun p => M.read p) a.branch = rest.reverse := by
  unfold branchNodes branchCount branchOffset
  rw [off, cnt]
  apply List.ext_getElem
  · simp [hl]
  · intro k h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse]
    have := w (rest.length - 1 - k) (by omega)
    unfold rootAt nodeAt at this
    rw [show a.branch + 24 + 32 * (dOf m a - 1 - (rest.length - 1 - k)) = a.branch + 24 + 32 * k by
      rw [hl]; congr 2; omega] at this
    exact this

/-- A word read as `nv v` holds `v`. -/
theorem holds_of {M : Mem} {x v : Nat} (hv : v < 2 ^ 64) (h : M.readSize .q (nv x) = nv v) :
    HoldsU64 (fun p => M.read p) x v := by
  rw [u64_read_local (fun p => M.read p) M x (fun _ _ => rfl)] at h
  have := congrArg BitVec.toNat h
  rw [toNat_ofNat_lt (MerkleWalkBounds.u64At_lt _ _), toNat_ofNat_lt hv] at this
  exact ⟨hv, this⟩

end

end Ssz.X86_64.ssz_build_proof
