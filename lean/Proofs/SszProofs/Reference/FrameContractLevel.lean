import SszProofs.Reference.FrameMerkle
import SszProofs.Reference.ChildPositions
import SszReference.Contract.ssz_value_level
import SszReference.Contract.ssz_child_level

/-!
Frame lemmas, part 5a: the contracts of `ssz_value_level` and `ssz_child_level`.

For each contract: the entry holds in `m'` when `m'` agrees with `m` on the contract's
`readable` bytes (`*_entry_frame`), and a result stated at `m'` gives the reference value
computed at `m` (`*_result_frame`). `calleeFrame` proves the frame need of
`ssz_child_level` at its call of `ssz_value_level` (`CalleeFrameStmt`, the content of
`Ssz.RISCV64.ssz_child_level.CalleeFrame`).
-/
namespace Ssz.Proofs.Reference.Frame

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.ChildSlot

theorem levelAt_same {m m' : Memory} {a : Nat} (h : SameBytes m m' a 80) : levelAt m' a = levelAt m a := by
  have h0 : u64At m' a = u64At m a := u64At_same (sb_sub h (Nat.le_refl a) (by omega))
  simp only [levelAt, h0, u64_in h 8 (by omega), u64_in h 16 (by omega), u64_in h 24 (by omega),
    u64_in h 32 (by omega), u64_in h 40 (by omega), u64_in h 48 (by omega), u64_in h 56 (by omega),
    u64_in h 64 (by omega), u64_in h 72 (by omega)]

theorem slotAt_same {m m' : Memory} {a : Nat} (h : SameBytes m m' a 24) : slotAt m' a = slotAt m a := by
  have h0 : u64At m' a = u64At m a := u64At_same (sb_sub h (Nat.le_refl a) (by omega))
  simp only [slotAt, slotP, slotB, slotForm, h0, u64_in h 8 (by omega), u64_in h 16 (by omega)]

/-- Two ranges below 2^64 with no common address are apart. -/
theorem apart_of_disjoint {a n b k : Nat} (hf1 : Fits a n) (hf2 : Fits b k) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ p, Within a n p → ¬Within b k p) : Apart a n b k := by
  unfold Apart
  by_cases c1 : a + n ≤ b
  · exact Or.inl c1
  by_cases c2 : b + k ≤ a
  · exact Or.inr c2
  exfalso
  have hx : max a b < 2 ^ 64 := by unfold Fits at hf1 hf2; omega
  have := h (addr (max a b))
  unfold Within addr at this
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  omega

/-! ## `ssz_value_level` -/

namespace ValueLevelFrame

open Ssz.Contract.ValueLevel

/-- The agreement on `readable` that the frame lemmas of `ssz_value_level` use. -/
theorem slotAgree {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    SlotAgree m m' a.desc (nodeIndex m a) (slotRef m a) :=
  ⟨he.1.1, he.2.2.2.2.1, ha.mono fun p hp => Or.inl (Or.inl hp), ha.mono fun p hp => Or.inr (Or.inr hp)⟩

theorem args_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    DescSame (D m a) (D m' a) ∧ nodeIndex m' a = nodeIndex m a ∧ slotRef m' a = slotRef m a := by
  have hS := (slotAgree he ha).same
  refine ⟨hS, nodeIndex_same hS a.node, slotAt_same ?_⟩
  exact sb_sub (sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl hp)) he.2.2.2.1) (Nat.le_refl _) (by omega)

/-- The entry of `ssz_value_level` holds in `m'` when `m'` agrees with `m` on `readable m a`:
the descriptor, the `Ctx`, the `sha` header, the zero roots, the slot's 32 bytes and the value's bytes. -/
theorem entry_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    entry m' a := by
  have hA := slotAgree he ha
  obtain ⟨hS, hi, hr⟩ := args_frame he ha
  have hsh : AgreeOn (sharedReads m a.ctx a.desc) m m' := ha.mono fun p hp => Or.inl hp
  obtain ⟨hx, hnode, h8, hf, hsv, hl8, hlf, hapS, hap, hapV⟩ := he
  refine ⟨context_frame hx hsh, (isNodeAddr_same hS a.node).mpr hnode, h8, hf, ?_, hl8, hlf,
    (apartFromShared_frame hx.1 hx.2 hsh _ _).mpr hapS, hap, ?_⟩
  · show SlotValid (D m' a) m' (nodeIndex m' a) (slotRef m' a)
    rw [hi, hr]; exact slotValid_frame_at hA.valid hA.desc hA.slot hA.span
  · show ApartFromValue (D m' a) m' (nodeIndex m' a) (slotRef m' a) a.level levelSize
    rw [hi, hr]
    unfold ApartFromValue
    rw [show D m' a = descriptorAt m' a.desc from rfl, hA.slotSame.span]; exact hapV

/-- The readable bytes are the same in `m'`. -/
theorem readable_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    readable m' a = readable m a := by
  have hA := slotAgree he ha
  obtain ⟨_, hi, hr⟩ := args_frame he ha
  have hsh : AgreeOn (sharedReads m a.ctx a.desc) m m' := ha.mono fun p hp => Or.inl hp
  unfold readable
  rw [sharedReads_frame he.1.1 he.1.2 hsh, hi, hr]
  show (fun p => _ ∨ _ ∨ slotSpan (descriptorAt m' a.desc) m' _ _ p) = _
  rw [hA.slotSame.span]; rfl

/-- The reference value of `ssz_value_level` is the same in `m'`. -/
theorem ref_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    valueLevel (D m' a) m' (nodeIndex m' a) (slotRef m' a) = valueLevel (D m a) m (nodeIndex m a) (slotRef m a) := by
  obtain ⟨_, hi, hr⟩ := args_frame he ha
  rw [hi, hr]; exact valueLevel_frame (slotAgree he ha)

/-- A result stated at `m'` writes the reference `Level` computed at `m`. -/
theorem result_frame {m m' m'' : Memory} {a : Args} {st : Nat} (he : entry m a) (ha : AgreeOn (readable m a) m m')
    (hr : result m' a st m'') :
    st = Status.OK ∧ HoldsLevel m'' a.level (valueLevel (D m a) m (nodeIndex m a) (slotRef m a)) := by
  obtain ⟨h1, h2⟩ := hr
  rw [ref_frame he ha] at h2
  exact ⟨h1, h2⟩

end ValueLevelFrame

/-! ## `ssz_child_level` -/

namespace ChildLevelFrame

open Ssz.Contract.ChildLevel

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

/-- The entry of `ssz_child_level` holds in `m'` when `m'` agrees with `m` on `readable m a`:
the descriptor, the `Ctx`, the `sha` header, the zero roots, `level`, `index` and the value's bytes. -/
theorem entry_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    entry m' a := by
  have hA := slotAgree he ha
  obtain ⟨hS, hl, hi⟩ := args_frame he ha
  have hsh : AgreeOn (sharedReads m a.ctx a.desc) m m' := ha.mono fun p hp => Or.inl hp
  obtain ⟨hx, hL, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := he
  refine ⟨context_frame hx hsh, ?_, h1, h2, h3, h4, ?_, ?_, h7, h8, h9, h10,
    (apartFromShared_frame hx.1 hx.2 hsh _ _).mpr h11, (apartFromShared_frame hx.1 hx.2 hsh _ _).mpr h12, ?_, ?_⟩
  · show LevelOf (D m' a) m' a.node a.slot (L m' a)
    rw [hl]; exact levelOf_frame hA hL
  · show (L m' a).mode ≠ modePacked
    rw [hl]; exact h5
  · show idx m' a < (L m' a).count
    rw [hl, hi]; exact h6
  · unfold ApartFromValue
    rw [show D m' a = descriptorAt m' a.desc from rfl, hA.slotSame.span]; exact h13
  · unfold ApartFromValue
    rw [show D m' a = descriptorAt m' a.desc from rfl, hA.slotSame.span]; exact h14

/-- The readable bytes are the same in `m'`. -/
theorem readable_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    readable m' a = readable m a := by
  have hA := slotAgree he ha
  have hsh : AgreeOn (sharedReads m a.ctx a.desc) m m' := ha.mono fun p hp => Or.inl hp
  unfold readable
  rw [sharedReads_frame he.1.1 he.1.2 hsh]
  show (fun p => _ ∨ _ ∨ _ ∨ slotSpan (descriptorAt m' a.desc) m' _ _ p) = _
  rw [hA.slotSame.span]; rfl

/-- The reference value of `ssz_child_level` is the same in `m'`. -/
theorem ref_frame {m m' : Memory} {a : Args} (he : entry m a) (ha : AgreeOn (readable m a) m m') :
    childLevel (D m' a) m' (L m' a) (idx m' a) = childLevel (D m a) m (L m a) (idx m a) := by
  obtain ⟨_, hl, hi⟩ := args_frame he ha
  rw [hl, hi]
  exact childLevel_frame (slotAgree he ha) he.2.1 he.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.1

/-- A result stated at `m'` writes the reference values computed at `m`, at a gap and not. -/
theorem result_frame_both {m m' m'' : Memory} {a : Args} {st : Nat} (he : entry m a)
    (ha : AgreeOn (readable m a) m m') (hr : result m' a st m'') :
    let r := childLevel (D m a) m (L m a) (idx m a)
    (childGap (D m a) (L m a) (idx m a) = true →
      st = Status.PATH_INTO_GAP ∧ (∀ p, Within a.child levelSize p → m'' p = m' p) ∧
        HoldsU64 m'' (a.level + 64) r.2.1 ∧ HoldsU64 m'' (a.level + 72) r.2.2) ∧
    (childGap (D m a) (L m a) (idx m a) = false →
      st = Status.OK ∧ HoldsLevel m'' a.child r.1 ∧ HoldsU64 m'' (a.level + 64) r.2.1 ∧
        HoldsU64 m'' (a.level + 72) r.2.2) := by
  obtain ⟨hS, hl, hi⟩ := args_frame he ha
  have hr' := hr
  unfold result at hr'
  rw [ref_frame he ha, hl, hi, childGap_same hS] at hr'
  exact hr'

/-- A result stated at `m'` writes the reference values computed at `m` (the leaf is not a gap). -/
theorem result_frame {m m' m'' : Memory} {a : Args} {st : Nat} (he : entry m a) (ha : AgreeOn (readable m a) m m')
    (hgap : childGap (D m a) (L m a) (idx m a) = false) (hr : result m' a st m'') :
    let r := childLevel (D m a) m (L m a) (idx m a)
    st = Status.OK ∧ HoldsLevel m'' a.child r.1 ∧ HoldsU64 m'' (a.level + 64) r.2.1 ∧
      HoldsU64 m'' (a.level + 72) r.2.2 :=
  (result_frame_both he ha hr).2 hgap

/-- A result stated at `m'` at a gap: `PATH_INTO_GAP`, `child` not written, the walk fields as `m`. -/
theorem result_frame_gap {m m' m'' : Memory} {a : Args} {st : Nat} (he : entry m a)
    (ha : AgreeOn (readable m a) m m') (hgap : childGap (D m a) (L m a) (idx m a) = true)
    (hr : result m' a st m'') :
    let r := childLevel (D m a) m (L m a) (idx m a)
    st = Status.PATH_INTO_GAP ∧ (∀ p, Within a.child levelSize p → m'' p = m' p) ∧
      HoldsU64 m'' (a.level + 64) r.2.1 ∧ HoldsU64 m'' (a.level + 72) r.2.2 :=
  (result_frame_both he ha hr).1 hgap

end ChildLevelFrame

/-! ## The frame need of `ssz_child_level` at its call of `ssz_value_level` -/

/-- The callee arguments of the call: the child node address `node`, the slot at `slot`
(as `Ssz.RISCV64.ssz_child_level.calleeArgs`). -/
def calleeArgs (a : Ssz.Contract.ChildLevel.Args) (node slot : Nat) : Ssz.Contract.ValueLevel.Args :=
  ⟨a.ctx, node, slot, a.child, a.desc⟩

/-- The frame need of `ssz_child_level` at its call of `ssz_value_level`, for any child slot `c`
that is valid, inside the parent's bytes, and whose level is the reference child. -/
theorem calleeFrameSlot (m mc : Memory) (a : Ssz.Contract.ChildLevel.Args) (slot : Nat)
    (changed : Address → Prop) (c : Nat × SlotRef) :
    Ssz.Contract.ChildLevel.entry m a →
    (∀ p, changed p → ¬sharedReads m a.ctx a.desc p ∧
      ¬slotSpan (Ssz.Contract.ChildLevel.D m a) m a.node a.slot p ∧ ¬Within a.child levelSize p) →
    (∀ p, ¬changed p → mc p = m p) →
    (∀ p, Within slot 32 p → changed p) →
    slot % 8 = 0 → Fits slot 32 →
    SlotValid (Ssz.Contract.ChildLevel.D m a) m c.1 c.2 →
    (∀ p, slotSpan (Ssz.Contract.ChildLevel.D m a) m c.1 c.2 p →
      slotSpan (Ssz.Contract.ChildLevel.D m a) m a.node a.slot p) →
    (childLevel (Ssz.Contract.ChildLevel.D m a) m (Ssz.Contract.ChildLevel.L m a)
        (Ssz.Contract.ChildLevel.idx m a)).1 = valueLevel (Ssz.Contract.ChildLevel.D m a) m c.1 c.2 →
    slotAt mc slot = c.2 →
    let D := Ssz.Contract.ChildLevel.D m a
    let b := calleeArgs a (D.nodeAddr c.1) slot
    Ssz.Contract.ValueLevel.entry mc b ∧
      valueLevel (Ssz.Contract.ValueLevel.D mc b) mc (Ssz.Contract.ValueLevel.nodeIndex mc b)
          (Ssz.Contract.ValueLevel.slotRef mc b) =
        (childLevel D m (Ssz.Contract.ChildLevel.L m a) (Ssz.Contract.ChildLevel.idx m a)).1 ∧
      ∀ p, Ssz.Contract.ValueLevel.readable mc b p →
        Ssz.Contract.ChildLevel.readable m a p ∨ Within slot 32 p := by
  intro he hch hun hsl h8 hf hcv hcs hcl hslot
  dsimp only
  have hsh : AgreeOn (sharedReads m a.ctx a.desc) m mc := fun p hp => hun p fun hc => (hch p hc).1 hp
  have hsp : AgreeOn (slotSpan (Ssz.Contract.ChildLevel.D m a) m a.node a.slot) m mc :=
    fun p hp => hun p fun hc => (hch p hc).2.1 hp
  obtain ⟨hx, hL, _, _, _, _, hmode, hk, hc8, hcf, _, _, hcS, _, hcV, _⟩ := he
  have hA : SlotAgree m mc a.desc a.node a.slot := ⟨hx.1, hL.1, hsh.mono fun p hp => Or.inl hp, hsp⟩
  have hC : SlotAgree m mc a.desc c.1 c.2 := hA.sub _ _ hcv hcs
  have hS := hA.same
  have hni : (descriptorAt mc a.desc).nodeIndex ((descriptorAt m a.desc).nodeAddr c.1) = c.1 := by
    rw [nodeIndex_same hS, MerkleLevels.nodeIndex_nodeAddr]
  have hni' : Ssz.Contract.ValueLevel.nodeIndex mc (calleeArgs a ((Ssz.Contract.ChildLevel.D m a).nodeAddr c.1) slot) =
      c.1 := hni
  have hsr : Ssz.Contract.ValueLevel.slotRef mc (calleeArgs a ((Ssz.Contract.ChildLevel.D m a).nodeAddr c.1) slot) =
      c.2 := hslot
  have hDc : Ssz.Contract.ValueLevel.D mc (calleeArgs a ((Ssz.Contract.ChildLevel.D m a).nodeAddr c.1) slot) =
      descriptorAt mc a.desc := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨context_frame hx hsh, ?_, h8, hf, ?_, hc8, hcf, ?_, ?_, ?_⟩
    · show (descriptorAt mc a.desc).IsNodeAddr _
      rw [isNodeAddr_same hS]
      exact ⟨_, hcv.1, rfl⟩
    · rw [hni', hsr, hDc]
      exact slotValid_frame_at hC.valid hC.desc hC.slot hC.span
    · exact (apartFromShared_frame hx.1 hx.2 hsh _ _).mpr hcS
    · show Apart a.child levelSize slot 32
      exact apart_of_disjoint hcf hf (by unfold levelSize; omega) (by omega) fun p hp hq => (hch p (hsl p hq)).2.2 hp
    · rw [hni', hsr, hDc]
      unfold ApartFromValue
      rw [hC.slotSame.span]
      exact fun p hp => hcV p (hcs p hp)
  · rw [hni', hsr, hDc, valueLevel_frame hC]
    exact hcl.symm
  · intro p hp
    rcases hp with hp | hp | hp
    · left; left
      change sharedReads mc a.ctx a.desc p at hp
      rw [sharedReads_frame hx.1 hx.2 hsh] at hp; exact hp
    · right; exact hp
    · left; right; right; right
      rw [hni', hsr, hDc, hC.slotSame.span] at hp
      exact hcs p hp

/-- The content of `Ssz.RISCV64.ssz_child_level.CalleeFrame`, restated here (the leaf is not a gap:
at a gap `ssz_child_level` does not call `ssz_value_level`). -/
def CalleeFrameStmt : Prop :=
  ∀ (m mc : Memory) (a : Ssz.Contract.ChildLevel.Args) (slot : Nat) (changed : Address → Prop),
    Ssz.Contract.ChildLevel.entry m a →
    childGap (Ssz.Contract.ChildLevel.D m a) (Ssz.Contract.ChildLevel.L m a) (Ssz.Contract.ChildLevel.idx m a) = false →
    (∀ p, changed p → ¬sharedReads m a.ctx a.desc p ∧
      ¬slotSpan (Ssz.Contract.ChildLevel.D m a) m a.node a.slot p ∧ ¬Within a.child levelSize p) →
    (∀ p, ¬changed p → mc p = m p) →
    (∀ p, Within slot 32 p → changed p) →
    slot % 8 = 0 → Fits slot 32 →
    let D := Ssz.Contract.ChildLevel.D m a
    let c := childSlot D m (Ssz.Contract.ChildLevel.L m a) (Ssz.Contract.ChildLevel.idx m a)
    slotAt mc slot = c.2 →
    let b := calleeArgs a (D.nodeAddr c.1) slot
    Ssz.Contract.ValueLevel.entry mc b ∧
      valueLevel (Ssz.Contract.ValueLevel.D mc b) mc (Ssz.Contract.ValueLevel.nodeIndex mc b)
          (Ssz.Contract.ValueLevel.slotRef mc b) =
        (childLevel D m (Ssz.Contract.ChildLevel.L m a) (Ssz.Contract.ChildLevel.idx m a)).1 ∧
      ∀ p, Ssz.Contract.ValueLevel.readable mc b p →
        Ssz.Contract.ChildLevel.readable m a p ∨ Within slot 32 p

theorem calleeFrame : CalleeFrameStmt := by
  intro m mc a slot changed he hgap hch hun hsl h8 hf
  dsimp only
  intro hslot
  have he0 := he
  obtain ⟨hx, hL, _, _, _, _, hmode, hk, _⟩ := he
  obtain ⟨hcl, hcv, hcs⟩ := Ssz.Proofs.Reference.ChildPositions.child_slot_any m a.desc a.node a.slot _ _ hx.1 hL
    hmode hk hgap
  exact calleeFrameSlot m mc a slot changed _ he0 hch hun hsl h8 hf hcv hcs hcl hslot

end Ssz.Proofs.Reference.Frame
