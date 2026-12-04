import SszProofs.Reference.CallSiteDecodeWrite2
import SszProofs.Reference.CallSiteBounds

/-!
Call-site lemmas, decode part 9: the `DE_TOP` call of `ssz_decode_value` by the L2 entries
`ssz_deserialize_size` (one pass, value start 0) and `ssz_deserialize` (the measure pass at
value start 0, then the write pass at `value` after the zero fill).

`DE_TOP` (asm/core/arm64/ssz.s) stores `ctx.end = start + count` in the `Ctx` that
`SETUP_CTX` built in `scratch`, and on its stack the slot at `sl` (`p = b = v`, scope
`count`, form `SSZ_FORM_PLACE` for a fixed-size root, `SSZ_FORM_TOP` else) and the cursor at
`c` (`pos = start`; `next = v + mem_size` for a fixed-size root; for a variable-size root
`next` is not stored, so it is any `nx`). `TopSetup` states that call memory, with the
descriptor end below 2^64 (`descEnd`, from the L2 entries' last conjunct).

- `top_nums`: the numbers the callee reads.
- `top_walk_eq`: the callee's walk from `(start, nx)` is the walk `deTopWalk` runs (for a
  variable-size root the call sets `cursor.next` itself).
- `top_entry_core`: the callee's entry from the setup and the three named parts.
- `top_result` (part (b)): the callee's result as the verdict of the walk inside `deTopWalk`.
- `top_readable` (part (c), reads).
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.DecodeTop

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes
  Ssz.Proofs.Reference.DecodeEntry Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.CallSite.Measure
  Ssz.Proofs.Reference.CallSite.DecodeChild

/-- The top slot of `DE_TOP` for value start `v`. -/
def deSlot (D : Descriptor) (v : Nat) : SlotRef :=
  if (nodeRec D D.root).sszSize ≠ 0 then ⟨v, v, formPlace⟩ else ⟨v, v, formTop⟩

/-- The walk state `deTopWalk` starts from. -/
def deState (D : Descriptor) (v start : Nat) : DState :=
  ⟨start, if (nodeRec D D.root).sszSize ≠ 0 then v + (nodeRec D D.root).memSize else 0, []⟩

/-- Part (b) of a decode call: the verdict `W` of the caller's walk for the call, against
the callee's status and memory `m''` after the call: a refusal's status; on acceptance
status 0, the cursor words, and when `wr` (write mode) every image of the callee's
reference `R`. Irreducible: its first argument is a walk on memory reads, which `whnf`
must not run; `unfold Verdict` opens it. -/
@[irreducible] def Verdict (W : Except Nat DState) (status : Nat) (m'' : Memory) (c : Nat) (wr : Prop)
    (R : Except Nat Decoded) : Prop :=
  match W with
  | .error e => status = e
  | .ok st => status = Status.OK ∧ HoldsU64 m'' c st.pos ∧ HoldsU64 m'' (c + 8) st.next ∧
      (wr → ∃ r, R = .ok r ∧ ∀ w ∈ r.writes, HoldsWritten m'' w.1 w.2)

/-- The arguments of the `DE_TOP` call. -/
def topArgs (m : Memory) (d ctx sl c room : Nat) : DArgs :=
  ⟨ctx, (descriptorAt m d).nodeAddr (descriptorAt m d).root, sl, c, d, room⟩

/-- The call memory `m'` of `DE_TOP`'s call, for value start `v`. -/
structure TopSetup (m m' : Memory) (d ctx sl c start count v nx : Nat) : Prop where
  valid : DescriptorValid m d
  desc : AgreeOn (descriptorBytes m d) m m'
  enc : AgreeOn (Within start count) m m'
  ctxOk : CtxFor m' ctx d
  ctxEnd : ctxEnd m' ctx = start + count
  slot : slotAt m' sl = deSlot (descriptorAt m d) v
  slotSc : slotScope m' sl = count
  sl8 : sl % 8 = 0
  slFits : Fits sl 32
  c8 : c % 8 = 0
  cFits : Fits c 16
  cSl : Apart c 16 sl 32
  cShared : ApartFromShared m' ctx d c 16
  cEnc : Apart c 16 start count
  cpos : HoldsU64 m' c start
  cnext : HoldsU64 m' (c + 8) nx
  nxFix : (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0 →
    nx = v + (nodeRec (descriptorAt m d) (descriptorAt m d).root).memSize
  fits : Fits start count
  count32 : count < 2 ^ 32
  end63 : start + count ≤ 2 ^ 63
  bounds : (∀ j k, (descriptorAt m d).node? j = some k → k.sszSize < 2 ^ 62) ∧
    (∀ j k, (descriptorAt m d).node? j = some k → k.kind = kindVector → k.length < 2 ^ 62) ∧
    (∀ j k, (descriptorAt m d).node? j = some k → k.valueFixed < 2 ^ 62)
  /-- The descriptor ends below 2^64 (the L2 entries' last conjunct, `type + size < 2^64`). -/
  descEnd : d + (descriptorAt m d).size < 2 ^ 64

/-- The top slot has `b = p = v`. -/
theorem deSlot_bp (D : Descriptor) (v : Nat) : (deSlot D v).b = v ∧ (deSlot D v).p = v := by
  unfold deSlot; split <;> exact ⟨rfl, rfl⟩

section
variable {m m' : Memory} {d ctx sl c start count v nx room : Nat}

theorem top_nums (hs : TopSetup m m' d ctx sl c start count v nx) :
    DescSame (descriptorAt m d) (descriptorAt m' d) ∧
      DecodeValue.nodeIndex m' (topArgs m d ctx sl c room) = (descriptorAt m d).root ∧
      DecodeValue.slotRef m' (topArgs m d ctx sl c room) = deSlot (descriptorAt m d) v ∧
      DecodeValue.scope m' (topArgs m d ctx sl c room) = count ∧
      DecodeValue.pos m' (topArgs m d ctx sl c room) = start ∧
      DecodeValue.next m' (topArgs m d ctx sl c room) = nx ∧
      DecodeValue.endAddr m' (topArgs m d ctx sl c room) = start + count := by
  have hS := descSame_of_agree hs.valid hs.desc
  refine ⟨hS, ?_, hs.slot, hs.slotSc, hs.cpos.2, hs.cnext.2, hs.ctxEnd⟩
  show (descriptorAt m' d).nodeIndex ((descriptorAt m d).nodeAddr (descriptorAt m d).root) = _
  rw [nodeIndex_same hS, MerkleLevels.nodeIndex_nodeAddr]

theorem walk_next_irrel (D : Descriptor) (m : Memory) (e F i : Nat) (s : SlotRef) (hpl : s.form ≠ formPlace)
    (sc p n1 n2 : Nat) (w : List (Nat × ByteArray)) :
    decWalk D m e (F + 1) i s sc ⟨p, n1, w⟩ = decWalk D m e (F + 1) i s sc ⟨p, n2, w⟩ := by
  show decStep D m _ e i s sc _ = decStep D m _ e i s sc _
  unfold decStep; dsimp only
  rw [if_pos hpl, if_pos hpl]

/-- The callee's walk from `(start, nx)` is the walk inside `deTopWalk`. -/
theorem top_walk_eq (hs : TopSetup m m' d ctx sl c start count v nx) :
    decWalk (descriptorAt m d) m (start + count) (valueFuel (descriptorAt m d)) (descriptorAt m d).root
        (deSlot (descriptorAt m d) v) count ⟨start, nx, []⟩ =
      decWalk (descriptorAt m d) m (start + count) (valueFuel (descriptorAt m d)) (descriptorAt m d).root
        (deSlot (descriptorAt m d) v) count (deState (descriptorAt m d) v start) := by
  have hfix := hs.nxFix
  generalize descriptorAt m d = D at *
  unfold deState
  by_cases hs0 : (nodeRec D D.root).sszSize ≠ 0
  · rw [if_pos hs0, hfix hs0]
  · rw [if_neg hs0, valueFuel_eq]
    apply walk_next_irrel
    unfold deSlot; rw [if_neg hs0]; exact (by decide : formTop ≠ formPlace)

/-- The callee meets `CallOk` from `(start, nx)` (`top_callOk`). -/
theorem top_callOk' (hs : TopSetup m m' d ctx sl c start count v nx) :
    CallOk (descriptorAt m d) (start + count) start (valueFuel (descriptorAt m d)) (descriptorAt m d).root
      (deSlot (descriptorAt m d) v) count ⟨start, nx, []⟩ := by
  have h := DecodeEntry2.top_callOk m d v start count hs.valid hs.count32 hs.end63
  have hfix := hs.nxFix
  generalize descriptorAt m d = D at *
  obtain ⟨⟨⟨h1, h2, h3, h4, _⟩, h5⟩, h6⟩ := h
  refine ⟨⟨⟨h1, h2, h3, h4, fun hpl h0 => ?_⟩, h5⟩, h6⟩
  have hpl' : (deSlot D v).form = formPlace := hpl
  unfold deSlot at hpl'
  by_cases hs0 : (nodeRec D D.root).sszSize ≠ 0
  · exact absurd h0 hs0
  · rw [if_neg hs0] at hpl'; exact absurd hpl' (by decide : ¬formTop = formPlace)

set_option maxHeartbeats 1000000 in
/-- The callee's entry from the setup and the three named parts. -/
theorem top_entry_core (hs : TopSetup m m' d ctx sl c start count v nx)
    (hWR : DecodeValue.WriteRegion m' (topArgs m d ctx sl c room))
    (hWO : DecodeValue.WriteOk m' (topArgs m d ctx sl c room))
    (hMO : DecodeValue.MeasureOk m' (topArgs m d ctx sl c room))
    (hWA : DecodeValue.WriteAligned m' (topArgs m d ctx sl c room)) :
    DecodeValue.entry m' (topArgs m d ctx sl c room) := by
  obtain ⟨hS, hi, hr, hsc, hp, hn, hend⟩ := top_nums (room := room) hs
  have hco := top_callOk' hs
  obtain ⟨⟨⟨hj, hform, hwf, _, hpart⟩, _⟩, _⟩ := hco
  have hroot := hj
  have hnr : ((DecodeValue.D m' (topArgs m d ctx sl c room)).node?
      (DecodeValue.nodeIndex m' (topArgs m d ctx sl c room))).getD default =
      nodeRec (descriptorAt m d) (descriptorAt m d).root := by
    rw [hi]
    show ((descriptorAt m' d).node? _).getD default = _
    rw [hS.node, DecodeEntry2.node_of_lt hj]; rfl
  unfold DecodeValue.entry
  refine ⟨⟨descriptorValid_frame hs.valid hs.desc, hs.ctxOk⟩, ?_, hs.sl8, hs.slFits, hs.c8, hs.cFits, ?_, ?_, ?_,
    hs.cShared, hs.cSl, ?_, ?_, hWR, ?_, ?_, ?_, ?_, ?_, hWO, hMO, ?_, hWA, ?_, ?_⟩
  · show (descriptorAt m' d).IsNodeAddr ((descriptorAt m d).nodeAddr (descriptorAt m d).root)
    rw [isNodeAddr_same hS]; exact ⟨_, hroot, rfl⟩
  · rw [hp, hend]; omega
  · rw [hp, hend]; have := hs.fits; unfold Fits at this ⊢; omega
  · rw [hr, hnr]; exact hform
  · rw [hp, hend]; rw [Nat.add_sub_cancel_left]; exact hs.cEnc
  · rw [hr, hn, hnr]; exact hpart
  · show ∃ dd, (descriptorAt m' d).descOf (DecodeValue.nodeIndex m' (topArgs m d ctx sl c room)) = some dd ∧ _
    rw [descOf_same hS, hi]; exact hwf
  · rw [hp, hend, Nat.add_sub_cancel_left]; exact hs.count32
  · rw [hend]; exact hs.end63
  · rw [DecodeValue.nodeBounds_iff]
    obtain ⟨b1, b2, b3⟩ := hs.bounds
    refine ⟨fun j k h => ?_, fun j k h => ?_, fun j k h => ?_⟩
    · have h' : (descriptorAt m' d).node? j = some k := h
      rw [hS.node] at h'; exact b1 j k h'
    · have h' : (descriptorAt m' d).node? j = some k := h
      rw [hS.node] at h'; exact b2 j k h'
    · have h' : (descriptorAt m' d).node? j = some k := h
      rw [hS.node] at h'; exact b3 j k h'
  · rw [hsc]; exact Or.inl hs.count32
  · show ((Builder.info (descriptorAt m' d) (descriptorAt m' d).fuel
      (DecodeValue.nodeIndex m' (topArgs m d ctx sl c room))).map (·.levels)).getD 0 ≤ Builder.maxLevels
    rw [hi, fuel_same hS, info_same hS]
    exact Bounds.levelsOf_root_le m d hs.valid
  · intro _ _
    rw [hr]; exact Nat.le_of_eq ((deSlot_bp _ v).1.trans (deSlot_bp _ v).2.symm)
  · show d + (descriptorAt m' d).size < 2 ^ 64
    rw [hS.size]; exact hs.descEnd

/-- The callee's reference at `m'` is `decodeValue` at `m`. -/
theorem top_reference (hs : TopSetup m m' d ctx sl c start count v nx) :
    DecodeValue.reference m' (topArgs m d ctx sl c room) =
      decodeValue (descriptorAt m d) m (descriptorAt m d).root (deSlot (descriptorAt m d) v) count start nx
        (start + count) := by
  obtain ⟨hS, hi, hr, hsc, hp, hn, hend⟩ := top_nums (room := room) hs
  have hb : SameBytes m m' start (start + count - start) := by
    rw [Nat.add_sub_cancel_left]; exact sameBytes_of_agree hs.enc hs.fits
  unfold DecodeValue.reference
  rw [hi, hr, hsc, hp, hn, hend]
  exact decodeValue_frame hS _ _ _ _ _ _ hb

set_option maxHeartbeats 1000000 in
/-- Part (b): the callee's result as the verdict of the walk inside `deTopWalk`. -/
theorem top_result (hs : TopSetup m m' d ctx sl c start count v nx) (status : Nat) (m'' : Memory)
    (hres : DecodeValue.result m' (topArgs m d ctx sl c room) status m'') :
    Verdict (decWalk (descriptorAt m d) m (start + count) (valueFuel (descriptorAt m d)) (descriptorAt m d).root
        (deSlot (descriptorAt m d) v) count (deState (descriptorAt m d) v start)) status m'' c
      (DecodeValue.writes m' (topArgs m d ctx sl c room) = true)
      (decodeValue (descriptorAt m d) m (descriptorAt m d).root (deSlot (descriptorAt m d) v) count start nx
        (start + count)) := by
  have hN := DecodeComposes.allValid_of m d hs.valid
  have hE := DecodeComposes.noEmpty_of m d hs.valid
  obtain ⟨re, ro⟩ := DecodeRef.ref_walk (m := m) hN hE hs.valid rfl (top_callOk' hs)
  have href := top_reference (room := room) hs
  rw [← top_walk_eq hs]
  unfold DecodeValue.result at hres
  rw [href] at hres
  generalize decodeValue (descriptorAt m d) m (descriptorAt m d).root (deSlot (descriptorAt m d) v) count start nx
    (start + count) = R at re ro hres ⊢
  generalize decWalk (descriptorAt m d) m (start + count) (valueFuel (descriptorAt m d)) (descriptorAt m d).root
    (deSlot (descriptorAt m d) v) count ⟨start, nx, []⟩ = W at re ro
  cases W with
  | error e =>
    have := (re e).mpr rfl
    subst this
    unfold Verdict
    exact hres
  | ok st =>
    cases R with
    | error e => exact absurd ((re e).mp rfl) (by intro h; cases h)
    | ok r =>
      obtain ⟨st2, h2, p2, n2⟩ := ro r rfl
      cases h2
      obtain ⟨h1, h3, h4, h5⟩ := hres
      unfold Verdict
      exact ⟨h1, by rw [p2]; exact h3, by rw [n2]; exact h4, fun hw => ⟨r, rfl, h5 hw⟩⟩

end
section
variable {m m' : Memory} {d ctx sl c start count v nx room : Nat}

/-- Part (c), reads: the callee reads the shared reads, its slot, its cursor and the
encoding. -/
theorem top_readable (hs : TopSetup m m' d ctx sl c start count v nx) (p : Address)
    (hp : DecodeValue.readable m' (topArgs m d ctx sl c room) p) :
    sharedReads m' ctx d p ∨ Within sl 32 p ∨ Within c 16 p ∨ Within start count p := by
  obtain ⟨_, _, _, _, hpp, _, hend⟩ := top_nums (room := room) hs
  rcases hp with hp | hp | hp | hp
  · exact Or.inl hp
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl hp))
  · rw [hpp, hend, Nat.add_sub_cancel_left] at hp
    exact Or.inr (Or.inr (Or.inr hp))

end

/-- For a fixed-size root, the slot and state of `deTopWalk`'s call (`unfold deTopWalk`). -/
theorem deSlot_fixed (D : Descriptor) (v start : Nat) (hs0 : (nodeRec D D.root).sszSize ≠ 0) :
    deSlot D v = ⟨v, v, formPlace⟩ ∧ deState D v start = ⟨start, v + (nodeRec D D.root).memSize, []⟩ := by
  unfold deSlot deState; rw [if_pos hs0, if_pos hs0]; exact ⟨rfl, rfl⟩

/-- For a variable-size root, the slot and state of `deTopWalk`'s call. -/
theorem deSlot_var (D : Descriptor) (v start : Nat) (hs0 : (nodeRec D D.root).sszSize = 0) :
    deSlot D v = ⟨v, v, formTop⟩ ∧ deState D v start = ⟨start, 0, []⟩ := by
  have h : ¬(nodeRec D D.root).sszSize ≠ 0 := fun h => h hs0
  unfold deSlot deState; rw [if_neg h, if_neg h]; exact ⟨rfl, rfl⟩

section
variable {m m' : Memory} {d ctx sl c start count v nx : Nat}

set_option maxHeartbeats 1000000 in
/-- Measure mode (value start 0, `ctx.write` 0). -/
theorem top_measure (hs : TopSetup m m' d ctx sl c start count 0 nx) (hw0 : ctxWrite m' ctx = 0)
    (hV : VfB (descriptorAt m d)) (room : Nat) :
    DecodeValue.entry m' (topArgs m d ctx sl c room) ∧
    (∀ status m'', DecodeValue.result m' (topArgs m d ctx sl c room) status m'' →
      Verdict (decWalk (descriptorAt m d) m (start + count) (valueFuel (descriptorAt m d)) (descriptorAt m d).root
          (deSlot (descriptorAt m d) 0) count (deState (descriptorAt m d) 0 start)) status m'' c
        (DecodeValue.writes m' (topArgs m d ctx sl c room) = true)
        (decodeValue (descriptorAt m d) m (descriptorAt m d).root (deSlot (descriptorAt m d) 0) count start nx
          (start + count))) ∧
    (∀ p, DecodeValue.readable m' (topArgs m d ctx sl c room) p →
      sharedReads m' ctx d p ∨ Within sl 32 p ∨ Within c 16 p ∨ Within start count p) ∧
    (∀ p, DecodeValue.writable m' (topArgs m d ctx sl c room) p → Within c 16 p) := by
  have hwr : DecodeValue.writes m' (topArgs m d ctx sl c room) = false := by
    show decide (ctxWrite m' ctx = 1) = false
    rw [hw0]; rfl
  obtain ⟨hS, hi, hr, _, hp, hn, hend⟩ := top_nums (room := room) hs
  obtain ⟨_, hmb⟩ := measure_top m d start count hs.valid hs.count32 hs.end63 hV
  have hj : (descriptorAt m d).root < (descriptorAt m d).nodesCount := hs.valid.2.2.2.2.2.2.2.1
  have hnode : DecodeValue.nodeOf m' (topArgs m d ctx sl c room) = nodeRec (descriptorAt m d) (descriptorAt m d).root := by
    unfold DecodeValue.nodeOf
    rw [hi]
    show ((descriptorAt m' d).node? _).getD default = _
    rw [hS.node, DecodeEntry2.node_of_lt hj]; rfl
  refine ⟨top_entry_core hs ?_ ?_ ?_ (by rw [DecodeValue.writeAligned_iff, hwr]; intro h'; cases h'),
    fun status m'' hres => ?_, fun p hp' => top_readable hs p hp', fun p hp' => ?_⟩
  · rw [DecodeValue.writeRegion_iff, hwr]; intro h'; cases h'
  · rw [DecodeValue.writeOk_iff, hwr]; intro h'; cases h'
  · rw [DecodeValue.measureOk_iff, hnode, hr, hn, hp, hend]
    intro _
    clear hs hnode hS hi hr hp hn hend hwr
    generalize descriptorAt m d = D at *
    unfold MB at hmb
    by_cases hs0 : (nodeRec D D.root).sszSize = 0
    · obtain ⟨e1, _⟩ := deSlot_var D 0 start hs0
      have h' : ¬(nodeRec D D.root).sszSize ≠ 0 := fun h => h hs0
      rw [e1]
      rw [if_neg h', if_neg h'] at hmb
      have hT : ¬formTop = formPlace := by decide
      simp only [hT, if_false] at hmb ⊢
      exact ⟨fun h => absurd hs0 h, fun _ => hmb⟩
    · obtain ⟨e1, _⟩ := deSlot_fixed D 0 start hs0
      rw [e1]
      rw [if_pos hs0, if_pos hs0] at hmb
      exact ⟨fun _ => hmb, fun h => absurd h hs0⟩
  · exact top_result (m := m) (m' := m') (d := d) (ctx := ctx) (sl := sl) (c := c) (start := start) (count := count)
      (v := 0) (nx := nx) (room := room) hs status m'' hres
  · rcases hp' with hp' | ⟨hw1, _⟩
    · exact hp'
    · rw [hwr] at hw1; cases hw1

end

end Ssz.Proofs.Reference.CallSite.DecodeTop
