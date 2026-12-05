import SszProofs.RISCV64.ssz_subtree_root.PubX

/-! Reference facts for the two-run leaf call of `ssz_subtree_root` (the same as the x86-64
`PubLeafFrame` and `byte_of_u64eq`): `LevelLeafFrame.result_frame` with agreement on `RdL`
only, and equal 8-byte words have equal bytes. -/
namespace Ssz.RISCV64.MerkleRec
open Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
open Ssz.Contract.LevelLeaf

theorem leaf_slotAgreeN {m m' : Ssz.RISCV64.Machine.Bytes} {a : Args} (he : entry m a) (ha : AgreeOn (RdL m a) m m') :
    SlotAgree m m' a.desc a.node a.slot :=
  ⟨he.1.1, he.2.1.1, ha.mono fun p hp => Or.inl hp, ha.mono fun p hp => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))⟩

theorem leaf_args_frameN {m m' : Ssz.RISCV64.Machine.Bytes} {a : Args} (he : entry m a) (ha : AgreeOn (RdL m a) m m') :
    DescSame (D m a) (D m' a) ∧ L m' a = L m a ∧ idx m' a = idx m a := by
  have hS := (leaf_slotAgreeN he ha).same
  obtain ⟨_, _, _, hlf, _, hif, _⟩ := he
  refine ⟨hS, levelAt_same ?_, u64At_same ?_⟩
  · exact sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inr (Or.inl hp)))) (by have := hlf; unfold Fits levelSize at this; omega)
  · exact sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))) hif

/-- A leaf result stated at `m'` gives the references computed at `m`. -/
theorem leaf_result_frameN {m m' m'' : Ssz.RISCV64.Machine.Bytes} {a : Args} {st : Nat} (he : entry m a) (ha : AgreeOn (RdL m a) m m')
    (hr : result m' a st m'') :
    let L₀ := L m a
    let walk := if L₀.mode = modePacked then (L₀.walkI, L₀.walkV) else (childLevel (D m a) m L₀ (idx m a)).2
    st = Status.OK ∧ rootAt m'' a.out = leafRoot (D m a) m (valueFuel (D m a)) L₀ (idx m a) ∧
      HoldsU64 m'' (a.level + 64) walk.1 ∧ HoldsU64 m'' (a.level + 72) walk.2 ∧
      (L₀.mode ≠ modePacked → workSize m'' a.work = workSize m' a.work) := by
  have hA := leaf_slotAgreeN he ha
  obtain ⟨hS, hl, hi⟩ := leaf_args_frameN he ha
  have hL := he.2.1
  have hk := he.2.2.2.2.2.2.1
  have e1 : leafRoot (D m' a) m' (valueFuel (D m a)) (L m a) (idx m a) =
      leafRoot (D m a) m (valueFuel (D m a)) (L m a) (idx m a) :=
    leafRoot_frame hA hL _ (Nat.le_of_succ_le (valueFuel_ge _)) _ hk
  have e2 : (L m a).mode ≠ modePacked →
      (childLevel (D m' a) m' (L m a) (idx m a)).2 = (childLevel (D m a) m (L m a) (idx m a)).2 := fun hm =>
    congrArg Prod.snd (childLevel_frame hA hL hm hk)
  unfold result at hr
  simp only at hr ⊢
  rw [hl, hi, valueFuel_same hS, e1] at hr
  obtain ⟨r1, r2, r3, r4, r5⟩ := hr
  refine ⟨r1, r2, ?_⟩
  by_cases hm : (L m a).mode = modePacked
  · simp only [hm, if_true] at r3 r4 ⊢; exact ⟨r3, r4, fun h => absurd rfl h⟩
  · simp only [hm, if_false] at r3 r4 ⊢; rw [e2 hm] at r3 r4; exact ⟨r3, r4, fun _ => r5 hm⟩


/-- Equal 8-byte words have equal bytes. -/
theorem byte_of_u64eq {M M' : Ssz.RISCV64.Machine.Bytes} {A : Nat} (h : u64At M A = u64At M' A) (i : Nat) (hi : i < 8) :
    M (addr (A + i)) = M' (addr (A + i)) := by
  have e1 := Ssz.Proofs.Reference.MerklePacked.readLE_byte M 8 A i hi
  have e2 := Ssz.Proofs.Reference.MerklePacked.readLE_byte M' 8 A i hi
  unfold u64At at h
  rw [h, e2] at e1
  exact BitVec.eq_of_toNat_eq e1.symm

end Ssz.RISCV64.MerkleRec
