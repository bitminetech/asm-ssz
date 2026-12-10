import SszProofs.Reference.FrameRoot
import SszProofs.Reference.FrameContractLevel
import SszReference.Contract.ssz_level_leaf
import SszReference.Contract.ssz_subtree_root
import SszReference.Contract.ssz_level_root
import SszReference.Contract.ssz_hash_pair

/-!
Frame lemmas, part 5b: the contracts of `ssz_level_leaf`, `ssz_subtree_root`,
`ssz_level_root` and `ssz_hash_pair`.

The entries of `ssz_level_leaf`, `ssz_subtree_root` and `ssz_level_root` read the size
field of `work` (`WorkFor m a.work _`, and the work end below 2^64), whose 8 bytes are
writable, not readable. Their entry transport therefore asks for agreement on
`readable m a` and on the 8 bytes at `a.work` (`SameBytes m m' a.work 8`). The results of
`ssz_level_leaf` and `ssz_subtree_root` state the size field of `work` at the final memory
against the call memory.
-/
namespace Ssz.Proofs.Reference.Frame

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0

theorem SlotAgree.apart {m m' : Memory} {d i : Nat} {s : SlotRef} (h : SlotAgree m m' d i s) (w n : Nat) :
    ApartFromValue (descriptorAt m' d) m' i s w n ↔ ApartFromValue (descriptorAt m d) m i s w n := by
  unfold ApartFromValue; rw [h.slotSame.span]

/-- A `WalkOf` stated at `m'` holds at `m`. -/
theorem walkOf_back {m m' : Memory} {d i : Nat} {s : SlotRef} {L : Level} (h : SlotAgree m m' d i s)
    (hw : WalkOf m' (valueLevel (descriptorAt m' d) m' i s) L) : WalkOf m (valueLevel (descriptorAt m d) m i s) L := by
  rw [valueLevel_frame h] at hw
  rcases hw with hEq | ⟨hm, k, hk, hEq⟩
  · exact Or.inl hEq
  · refine Or.inr ⟨hm, k, hk, ?_⟩
    rw [← walk_frame h hm k (by omega)]; exact hEq

theorem workFor_frame {m m' : Memory} {w need : Nat} (hs : SameBytes m m' w 8) :
    WorkFor m' w need ↔ WorkFor m w need := by
  unfold WorkFor; rw [show workSize m' w = workSize m w from u64At_same hs]

theorem rootAt_same {m m' : Memory} {a : Nat} (h : SameBytes m m' a 32) : rootAt m' a = rootAt m a :=
  bytesAt_same h

/-- The four last conjuncts of the entries of `ssz_level_leaf`, `ssz_subtree_root` and
`ssz_level_root`: the `Ctx` apart from the `sha` ByteList, the zero roots 8-aligned and apart
from it, and at most 12 levels for node `i`. -/
def MerkleExtra (m : Memory) (c d i : Nat) : Prop :=
  Apart c 64 (ctxSha m c) 88 ∧
  ctxZero m c % 8 = 0 ∧ Apart (ctxZero m c) (65 * 32) (ctxSha m c) 88 ∧
  ((Builder.info (descriptorAt m d) (descriptorAt m d).fuel i).map (·.levels)).getD 0 ≤ Builder.maxLevels

theorem merkleExtra_frame {m m' : Memory} {c d i : Nat} (hx : Contract.L0.Context m c d)
    (hsh : AgreeOn (sharedReads m c d) m m') (h : MerkleExtra m c d i) : MerkleExtra m' c d i := by
  have hD := context_descSame hx hsh
  have hs : SameBytes m m' c 64 := sameBytes_of_agree (hsh.mono fun p hp => Or.inr (Or.inl hp)) hx.2.2.1
  obtain ⟨_, _, _, _, e5, e6⟩ := ctx_fields_frame hs
  unfold MerkleExtra; rw [e5, e6, fuel_same hD, info_same hD]; exact h

/-- Two of the last conjuncts of the entries of `ssz_level_leaf`, `ssz_subtree_root` and
`ssz_level_root` (contract gap C): the descriptor and the value of node `i` in slot `s` are
apart from the whole `sha` ByteList, which every `ssz_hash_pair` call writes. -/
def ShaApart (m : Memory) (c d i : Nat) (s : SlotRef) : Prop :=
  Apart d (descriptorAt m d).size (ctxSha m c) 88 ∧ ApartFromValue (descriptorAt m d) m i s (ctxSha m c) 88

theorem shaApart_frame {m m' : Memory} {c d i : Nat} {s : SlotRef} (hx : Contract.L0.Context m c d)
    (hsh : AgreeOn (sharedReads m c d) m m') (hA : SlotAgree m m' d i s) (h : ShaApart m c d i s) :
    ShaApart m' c d i s := by
  have hD := context_descSame hx hsh
  have hs : SameBytes m m' c 64 := sameBytes_of_agree (hsh.mono fun p hp => Or.inr (Or.inl hp)) hx.2.2.1
  obtain ⟨_, _, _, _, e5, _⟩ := ctx_fields_frame hs
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [e5, hD.size]; exact h1
  · rw [e5]; exact (hA.apart _ _).mpr h2

/-! ## `ssz_level_leaf` -/

namespace LevelLeafFrame

open Ssz.Contract.LevelLeaf

theorem slotAgree {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    SlotAgree m m' a.desc a.node a.slot :=
  ⟨he.1.1, he.2.1.1, ha.mono fun p hp => Or.inl (Or.inl hp), ha.mono fun p hp => Or.inr (Or.inr (Or.inr hp))⟩

theorem args_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    DescSame (D m a) (D m' a) ∧ L m' a = L m a ∧ idx m' a = idx m a := by
  have hS := (slotAgree he ha).same
  obtain ⟨_, _, _, hlf, _, hif, _⟩ := he
  refine ⟨hS, levelAt_same ?_, u64At_same ?_⟩
  · exact sb_sub (sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl hp)) hlf) (Nat.le_refl _)
      (by unfold levelSize; omega)
  · exact sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inl hp))) hif

/-- The entry holds in `m'` when `m'` agrees with `m` on `readable m a` (the descriptor, the
`Ctx`, the `sha` header, the zero roots, `level`, `index`, the value) and on the 8 bytes of
`work.size`. -/
theorem entry_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m')
    (hw : SameBytes m m' a.work 8) : entry m' a := by
  have hA := slotAgree he ha
  obtain ⟨hS, hl, hi⟩ := args_frame he ha
  have hsh : AgreeOn (sharedReads m a.ctx a.desc) m m' := ha.mono fun p hp => Or.inl hp
  have hws : workSize m' a.work = workSize m a.work := u64At_same hw
  obtain ⟨hx, hL, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, e1, e2, e3, e4, c1, c2, hW⟩ := he
  have hAS := apartFromShared_frame hx.1 hx.2 hsh
  obtain ⟨f1, f2, f3, f4⟩ := merkleExtra_frame hx hsh ⟨e1, e2, e3, e4⟩
  obtain ⟨g1, g2⟩ := shaApart_frame hx hsh hA ⟨c1, c2⟩
  refine ⟨context_frame hx hsh, ?_, h1, h2, h3, h4, ?_, ?_, h7, h8, h9, (hAS _ _).mpr h10, (hAS _ _).mpr h11,
    (hA.apart _ _).mpr h12, (hA.apart _ _).mpr h13, f1, f2, f3, f4, g1, g2, ?_⟩
  · show LevelOf (D m' a) m' a.node a.slot (L m' a)
    rw [hl]; exact levelOf_frame hA hL
  · show idx m' a < (L m' a).count
    rw [hl, hi]; exact h5
  · show (L m' a).mode ≠ modePacked → _
    rw [hl, hws, leafWorkNeed_same hS, workFor_frame hw]
    intro hm
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := h6 hm
    exact ⟨w1, w2, w3, w4, (hAS _ _).mpr w5, (hA.apart _ _).mpr w6⟩
  · show (L m' a).mode ≠ modePacked → a.work + workSize m' a.work < 2 ^ 64
    rw [hl, hws]; exact hW

/-- A result stated at `m'` gives the references computed at `m`. -/
theorem result_frame {m m' m'' : Memory} {a : Args} {st : Nat} (he : entry m a) (ha : AgreeOn (readable m a) m m')
    (hr : result m' a st m'') :
    let L₀ := L m a
    let walk := if L₀.mode = modePacked then (L₀.walkI, L₀.walkV) else (childLevel (D m a) m L₀ (idx m a)).2
    st = Status.OK ∧ rootAt m'' a.out = leafRoot (D m a) m (valueFuel (D m a)) L₀ (idx m a) ∧
      HoldsU64 m'' (a.level + 64) walk.1 ∧ HoldsU64 m'' (a.level + 72) walk.2 ∧
      (L₀.mode ≠ modePacked → workSize m'' a.work = workSize m' a.work) := by
  have hA := slotAgree he ha
  obtain ⟨hS, hl, hi⟩ := args_frame he ha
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

end LevelLeafFrame

/-! ## `ssz_subtree_root` -/

namespace SubtreeRootFrame

open Ssz.Contract.SubtreeRoot

theorem slotAgree {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    SlotAgree m m' a.desc a.node a.slot :=
  ⟨he.1.1, he.2.1.1, ha.mono fun p hp => Or.inl (Or.inl hp), ha.mono fun p hp => Or.inr (Or.inr (Or.inr hp))⟩

theorem args_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    DescSame (D m a) (D m' a) ∧ L m' a = L m a ∧ lo m' a = lo m a ∧ depth m' a = depth m a := by
  have hS := (slotAgree he ha).same
  obtain ⟨_, _, _, hlf, _, hrf, _⟩ := he
  have hr := sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inl hp))) hrf
  refine ⟨hS, levelAt_same ?_, u64At_same (sb_sub hr (Nat.le_refl _) (by omega)), u64_in hr 8 (by omega)⟩
  exact sb_sub (sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl hp)) hlf) (Nat.le_refl _)
    (by unfold levelSize; omega)

/-- The entry holds in `m'` when `m'` agrees with `m` on `readable m a` (the descriptor, the
`Ctx`, the `sha` header, the zero roots, `level`, `range`, the value) and on the 8 bytes of
`work.size`. -/
theorem entry_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m')
    (hw : SameBytes m m' a.work 8) : entry m' a := by
  have hA := slotAgree he ha
  obtain ⟨hS, hl, hlo, hd⟩ := args_frame he ha
  have hsh : AgreeOn (sharedReads m a.ctx a.desc) m m' := ha.mono fun p hp => Or.inl hp
  have hws : workSize m' a.work = workSize m a.work := u64At_same hw
  obtain ⟨hx, hL, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    e1, e2, e3, e4, c1, c2, hW⟩ := he
  have hAS := apartFromShared_frame hx.1 hx.2 hsh
  obtain ⟨f1, f2, f3, f4⟩ := merkleExtra_frame hx hsh ⟨e1, e2, e3, e4⟩
  obtain ⟨g1, g2⟩ := shaApart_frame hx hsh hA ⟨c1, c2⟩
  refine ⟨context_frame hx hsh, ?_, h1, h2, h3, h4, ?_, ?_, ?_, h8, ?_, ?_, h11, ?_, h13, ?_, (hAS _ _).mpr h15,
    (hAS _ _).mpr h16, ?_, (hA.apart _ _).mpr h18, (hA.apart _ _).mpr h19,
    f1, f2, f3, f4, g1, g2, ?_⟩
  · show LevelOf (D m' a) m' a.node a.slot (L m' a)
    rw [hl]; exact levelOf_frame hA hL
  · show depth m' a ≤ (L m' a).depth
    rw [hl, hd]; exact h5
  · show RangeStart (L m' a).depth (lo m' a) (depth m' a)
    rw [hl, hlo, hd]; exact h6
  · show WorkFor m' a.work (workNeed (D m' a) a.node)
    rw [workNeed_same hS, workFor_frame hw]; exact h7
  · show Apart a.work (workSize m' a.work) a.out 32
    rw [hws]; exact h9
  · show Apart a.work (workSize m' a.work) a.level levelSize
    rw [hws]; exact h10
  · show Apart a.work (workSize m' a.work) a.range 16
    rw [hws]; exact h12
  · show ApartFromShared m' a.ctx a.desc a.work (workSize m' a.work)
    rw [hws]; exact (hAS _ _).mpr h14
  · show ApartFromValue (D m' a) m' a.node a.slot a.work (workSize m' a.work)
    rw [hws]; exact (hA.apart _ _).mpr h17
  · show a.work + workSize m' a.work < 2 ^ 64
    rw [hws]; exact hW

/-- A result stated at `m'` gives the references computed at `m`. -/
theorem result_frame {m m' m'' : Memory} {a : Args} {st : Nat} (he : entry m a) (ha : AgreeOn (readable m a) m m')
    (hr : result m' a st m'') :
    st = Status.OK ∧
      rootAt m'' a.out = Reference.subtreeRoot (D m a) m (valueFuel (D m a)) (L m a) (lo m a) (depth m a) ∧
      WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt m'' a.level) ∧
      workSize m'' a.work = workSize m' a.work := by
  have hA := slotAgree he ha
  obtain ⟨hS, hl, hlo, hd⟩ := args_frame he ha
  have e1 : Reference.subtreeRoot (D m' a) m' (valueFuel (D m a)) (L m a) (lo m a) (depth m a) =
      Reference.subtreeRoot (D m a) m (valueFuel (D m a)) (L m a) (lo m a) (depth m a) :=
    subtreeRoot_frame hA he.2.1 _ (Nat.le_of_succ_le (valueFuel_ge _)) _ _
  obtain ⟨r1, r2, r3, r4⟩ := hr
  rw [hl, hlo, hd, valueFuel_same hS, e1] at r2
  exact ⟨r1, r2, walkOf_back hA r3, r4⟩

end SubtreeRootFrame

/-! ## `ssz_level_root` -/

namespace LevelRootFrame

open Ssz.Contract.LevelRoot

theorem slotAgree {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    SlotAgree m m' a.desc a.node a.slot :=
  ⟨he.1.1, he.2.1.1, ha.mono fun p hp => Or.inl (Or.inl hp), ha.mono fun p hp => Or.inr (Or.inr hp)⟩

theorem args_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    DescSame (D m a) (D m' a) ∧ L m' a = L m a := by
  have hS := (slotAgree he ha).same
  obtain ⟨_, _, _, hlf, _⟩ := he
  refine ⟨hS, levelAt_same ?_⟩
  exact sb_sub (sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl hp)) hlf) (Nat.le_refl _)
    (by unfold levelSize; omega)

/-- The entry holds in `m'` when `m'` agrees with `m` on `readable m a` (the descriptor, the
`Ctx`, the `sha` header, the zero roots, `level`, the value) and on the 8 bytes of `work.size`. -/
theorem entry_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m')
    (hw : SameBytes m m' a.work 8) : entry m' a := by
  have hA := slotAgree he ha
  obtain ⟨hS, hl⟩ := args_frame he ha
  have hsh : AgreeOn (sharedReads m a.ctx a.desc) m m' := ha.mono fun p hp => Or.inl hp
  have hws : workSize m' a.work = workSize m a.work := u64At_same hw
  obtain ⟨hx, hL, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, e1, e2, e3, e4, c1, c2, hW⟩ := he
  have hAS := apartFromShared_frame hx.1 hx.2 hsh
  obtain ⟨f1, f2, f3, f4⟩ := merkleExtra_frame hx hsh ⟨e1, e2, e3, e4⟩
  obtain ⟨g1, g2⟩ := shaApart_frame hx hsh hA ⟨c1, c2⟩
  refine ⟨context_frame hx hsh, ?_, h1, h2, ?_, h4, ?_, ?_, h7, ?_, (hAS _ _).mpr h9, (hAS _ _).mpr h10, ?_,
    (hA.apart _ _).mpr h12, (hA.apart _ _).mpr h13, f1, f2, f3, f4, g1, g2, ?_⟩
  · show LevelOf (D m' a) m' a.node a.slot (L m' a)
    rw [hl]; exact levelOf_frame hA hL
  · show WorkFor m' a.work (workNeed (D m' a) a.node)
    rw [workNeed_same hS, workFor_frame hw]; exact h3
  · show Apart a.work (workSize m' a.work) a.out 32
    rw [hws]; exact h5
  · show Apart a.work (workSize m' a.work) a.level levelSize
    rw [hws]; exact h6
  · show ApartFromShared m' a.ctx a.desc a.work (workSize m' a.work)
    rw [hws]; exact (hAS _ _).mpr h8
  · show ApartFromValue (D m' a) m' a.node a.slot a.work (workSize m' a.work)
    rw [hws]; exact (hA.apart _ _).mpr h11
  · show a.work + workSize m' a.work < 2 ^ 64
    rw [hws]; exact hW

/-- A result stated at `m'` gives the references computed at `m`. -/
theorem result_frame {m m' m'' : Memory} {a : Args} {st : Nat} (he : entry m a) (ha : AgreeOn (readable m a) m m')
    (hr : result m' a st m'') :
    st = Status.OK ∧ rootAt m'' a.out = levelRoot (D m a) m (valueFuel (D m a)) (L m a) ∧
      WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt m'' a.level) := by
  have hA := slotAgree he ha
  obtain ⟨hS, hl⟩ := args_frame he ha
  have e1 : levelRoot (D m' a) m' (valueFuel (D m a)) (L m a) = levelRoot (D m a) m (valueFuel (D m a)) (L m a) :=
    levelRoot_frame hA he.2.1 _ (valueFuel_ge _)
  obtain ⟨r1, r2, r3⟩ := hr
  rw [hl, valueFuel_same hS, e1] at r2
  exact ⟨r1, r2, walkOf_back hA r3⟩

end LevelRootFrame

/-! ## `ssz_hash_pair` -/

namespace HashPairFrame

open Ssz.Contract.HashPair

theorem sha_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    sha m' a = sha m a := by
  have hb := sameBytes_of_agree (ha.mono fun p hp => Or.inl hp) (by have := he.2.1; unfold Fits at this; omega)
  exact u64At_same hb

/-- The entry holds in `m'` when `m'` agrees with `m` on `readable m a`: `ctx.sha`, the
`sha` ByteList, `left` and `right`. -/
theorem entry_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    entry m' a := by
  have hs := sha_frame he ha
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := he
  refine ⟨h1, h2, ?_, h4, h5, h6, h7, ?_, ?_, ?_, ?_⟩ <;> rw [hs]
  · exact shaList_frame h3 (ha.mono fun p hp => Or.inr (Or.inl hp))
  · exact h8
  · exact h9
  · exact h10
  · exact h11

/-- A result stated at `m'` hashes the bytes of `left` and `right` at `m`. -/
theorem result_frame {m m' m'' : Memory} {a : Args} {st : Nat} (he : entry m a) (ha : AgreeOn (readable m a) m m')
    (hr : result m' a st m'') :
    st = Status.OK ∧ rootAt m'' a.out = Reference.hashPair (rootAt m a.left) (rootAt m a.right) := by
  obtain ⟨_, _, _, ⟨_, hl⟩, ⟨_, hr'⟩, _⟩ := he
  obtain ⟨r1, r2⟩ := hr
  rw [rootAt_same (sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inl hp))) hl),
    rootAt_same (sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inr hp))) hr')] at r2
  exact ⟨r1, r2⟩

end HashPairFrame

end Ssz.Proofs.Reference.Frame
