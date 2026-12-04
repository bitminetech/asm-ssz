import SszProofs.Reference.CallSiteDecodeRef
import SszProofs.Reference.CallSiteDecodeFacts
import SszProofs.Reference.CallSiteBase

/-!
Call-site lemmas, decode part 4: the call memory of a child call of `ssz_decode_value` and
the conjuncts of the child's entry that need no mode.

`DE_CHILD` (asm/core/arm64/ssz.s) writes the child slot at `sp + 96` of the caller's frame
(`sl`) and passes the caller's `ctx` and `cursor`. `ChildSetup m m' a sl t sc st'` states the
call memory `m'`: the shared reads and the encoding bytes as at the caller's entry `m`, the
child slot holding `(t, sc)`, the cursor holding the walk state `st'` at the call, and the
caller's stack slot aligned, within memory, apart from `cursor` and (write mode) from the
caller's value region.

- `child_nums`: the numbers the child's entry and result read at `m'`.
- `child_entry_core`: the child's entry from the walk-level conditions of the call (`CallOk`
  at the caller's cursor start), the levels bound, the three named parts that depend
  on the mode (`WriteRegion`, `WriteOk`, `MeasureOk`), `WriteAligned`, and the child slot's
  offset base (`hPB`, from `DecodeAlign.call_placeBase`); the descriptor end comes from the
  caller's entry.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.DecodeChild

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes
  Ssz.Proofs.Reference.DecodeEntry Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.CallSite.Measure

abbrev DArgs := DecodeValue.Args

/-- The arguments of the child call `(j, sl)`; `room` is the ghost room. -/
def childArgs (m : Memory) (a : DArgs) (j sl room : Nat) : DArgs :=
  ⟨a.ctx, (DecodeValue.D m a).nodeAddr j, sl, a.cursor, a.desc, room⟩

/-- The call memory of a child call: slot `(t, sc)` at `sl`, cursor `st'`. -/
structure ChildSetup (m m' : Memory) (a : DArgs) (sl : Nat) (t : SlotRef) (sc : Nat) (st' : DState) : Prop where
  shared : AgreeOn (sharedReads m a.ctx a.desc) m m'
  enc : AgreeOn (Within (DecodeValue.pos m a) (DecodeValue.endAddr m a - DecodeValue.pos m a)) m m'
  slot : slotAt m' sl = t
  slotSc : slotScope m' sl = sc
  sl8 : sl % 8 = 0
  slFits : Fits sl 32
  cSl : Apart a.cursor 16 sl 32
  slVal : DecodeValue.writes m a = true → ∀ p, DecodeValue.valueRegion m a p → ¬Within sl 32 p
  cpos : HoldsU64 m' a.cursor st'.pos
  cnext : HoldsU64 m' (a.cursor + 8) st'.next

section
variable {m m' : Memory} {a : DArgs} {j sl room : Nat} {t : SlotRef} {sc : Nat} {st' : DState}

/-- The numbers the child reads at `m'`. -/
theorem child_nums (hx : Context m a.ctx a.desc) (hs : ChildSetup m m' a sl t sc st') :
    DescSame (DecodeValue.D m a) (DecodeValue.D m' (childArgs m a j sl room)) ∧
      DecodeValue.nodeIndex m' (childArgs m a j sl room) = j ∧
      DecodeValue.slotRef m' (childArgs m a j sl room) = t ∧
      DecodeValue.scope m' (childArgs m a j sl room) = sc ∧
      DecodeValue.pos m' (childArgs m a j sl room) = st'.pos ∧
      DecodeValue.next m' (childArgs m a j sl room) = st'.next ∧
      DecodeValue.endAddr m' (childArgs m a j sl room) = DecodeValue.endAddr m a ∧
      DecodeValue.writes m' (childArgs m a j sl room) = DecodeValue.writes m a := by
  have hS : DescSame (descriptorAt m a.desc) (descriptorAt m' a.desc) :=
    descSame_of_agree hx.1 (hs.shared.mono fun p hp => Or.inl hp)
  have hctx : SameBytes m m' a.ctx 64 :=
    sameBytes_of_agree (hs.shared.mono fun p hp => Or.inr (Or.inl hp)) hx.2.2.1
  obtain ⟨_, _, hw, he, _, _⟩ := ctx_fields_frame hctx
  refine ⟨hS, ?_, hs.slot, hs.slotSc, hs.cpos.2, hs.cnext.2, he, ?_⟩
  · show (descriptorAt m' a.desc).nodeIndex ((descriptorAt m a.desc).nodeAddr j) = j
    rw [nodeIndex_same hS, MerkleLevels.nodeIndex_nodeAddr]
  · show decide (ctxWrite m' a.ctx = 1) = decide (ctxWrite m a.ctx = 1)
    rw [hw]

theorem child_D (m : Memory) (a : DArgs) (j sl room : Nat) :
    DecodeValue.D m' (childArgs m a j sl room) = descriptorAt m' a.desc := rfl

set_option maxHeartbeats 1000000 in
/-- The child's entry from the walk-level conditions of the call and the three named parts. -/
theorem child_entry_core (he : DecodeValue.entry m a) (hs : ChildSetup m m' a sl t sc st')
    (hW : WEntry2 (DecodeValue.D m a) (DecodeValue.endAddr m a) (DecodeValue.pos m a) j t sc st')
    (hlev : levelsOf (DecodeValue.D m a) j ≤ levelsOf (DecodeValue.D m a) (DecodeValue.nodeIndex m a))
    (hWR : DecodeValue.WriteRegion m' (childArgs m a j sl room))
    (hWO : DecodeValue.WriteOk m' (childArgs m a j sl room))
    (hMO : DecodeValue.MeasureOk m' (childArgs m a j sl room))
    (hWA : DecodeValue.WriteAligned m' (childArgs m a j sl room))
    (hPB : t.form = formPlace → (nodeRec (DecodeValue.D m a) j).sszSize = 0 → t.b ≤ t.p) :
    DecodeValue.entry m' (childArgs m a j sl room) := by
  obtain ⟨hx, _, _, _, c8, cF, _, hpf, _, hASc, _, hap2, _, _, _, _, _, hnb, _, _, _, hlv, _, _, hde⟩ := id he
  obtain ⟨hS, hi, hr, hsc, hp, hn, hend, _⟩ := child_nums (j := j) (room := room) hx hs
  obtain ⟨⟨hj, hform, hwf, hpe, hpart⟩, hp0, hb1, hb2, hsc'⟩ := hW
  have hsh := hs.shared
  have hAS := apartFromShared_frame hx.1 hx.2 hsh
  have hnr : ((DecodeValue.D m' (childArgs m a j sl room)).node?
      (DecodeValue.nodeIndex m' (childArgs m a j sl room))).getD default = nodeRec (DecodeValue.D m a) j := by
    rw [hi, ← (DescSame.node hS j).symm]
    show ((DecodeValue.D m a).node? j).getD default = _
    rw [DecodeEntry2.node_of_lt hj]; rfl
  have hS' : DescSame (descriptorAt m a.desc) (descriptorAt m' a.desc) := hS
  unfold DecodeValue.entry
  refine ⟨context_frame hx hsh, ?_, hs.sl8, hs.slFits, c8, cF, ?_, ?_, ?_, (hAS _ _).mpr hASc, hs.cSl, ?_, ?_,
    hWR, ?_, ?_, ?_, ?_, ?_, hWO, hMO, ?_, hWA, ?_, ?_⟩
  · show (descriptorAt m' a.desc).IsNodeAddr ((descriptorAt m a.desc).nodeAddr j)
    rw [isNodeAddr_same hS']; exact ⟨j, hj, rfl⟩
  · rw [hp, hend]; exact hpe
  · rw [hp, hend]; unfold Fits at hpf ⊢; omega
  · rw [hr, hnr]; exact hform
  · rw [hp, hend]
    exact apart_comm (apart_mono hp0 (by omega) (apart_comm hap2))
  · rw [hr, hn, hnr]; exact hpart
  · show ∃ d, (descriptorAt m' a.desc).descOf (DecodeValue.nodeIndex m' (childArgs m a j sl room)) = some d ∧ _
    rw [descOf_same hS', hi]; exact hwf
  · rw [hp, hend]; omega
  · rw [hend]; exact hb2
  · rw [DecodeValue.nodeBounds_iff] at hnb ⊢
    rw [child_D]
    simp only [hS'.node]
    exact hnb
  · rw [hsc, hnr]; exact hsc'
  · show ((Builder.info (descriptorAt m' a.desc) (descriptorAt m' a.desc).fuel
      (DecodeValue.nodeIndex m' (childArgs m a j sl room))).map (·.levels)).getD 0 ≤ Builder.maxLevels
    rw [hi, fuel_same hS', info_same hS']
    have h1 : levelsOf (DecodeValue.D m a) (DecodeValue.nodeIndex m a) ≤ Builder.maxLevels := hlv
    exact Nat.le_trans hlev h1
  · unfold DecodeValue.nodeOf
    rw [hr, hnr]; exact hPB
  · show a.desc + (descriptorAt m' a.desc).size < 2 ^ 64
    rw [hS'.size]; exact hde

end

end Ssz.Proofs.Reference.CallSite.DecodeChild
