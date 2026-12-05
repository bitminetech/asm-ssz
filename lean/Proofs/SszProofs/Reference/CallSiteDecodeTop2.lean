import SszProofs.Reference.CallSiteDecodeTop

/-!
Call-site lemmas, decode part 10: the `DE_TOP` edge in both modes.

- `top_measure` (in `CallSiteDecodeTop`): `ssz_deserialize_size` → `ssz_decode_value` and the measure pass of
  `ssz_deserialize` (value start 0, `ctx.write` 0): (a) the callee's entry at `m'`, for any
  ghost room; (b) its result as the walk inside `deTopWalk`; (c) it writes only `cursor`.
- `top_write`: the write pass of `ssz_deserialize` (value start `v`, `ctx.write` 1), when
  the pass at `v` accepts with size `size` (`write_pass_room`), `v + size < 2^64`, and the
  bytes `[v, v + size)` lie apart from the cursor, the slot, the encoding and the shared
  reads; ghost room `topRoom` (none for a fixed-size root, `size` else): (a), (b), and (c)
  it writes `cursor` and `[v, v + size)`.

`deTopWalk` runs the walk of (b) (`deSlot_fixed`, `deSlot_var` give its slot and state);
`deserializeSize_link'` and `deserialize_link` then give `DeserializeSize.result` and
`Deserialize.result`.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.DecodeTop

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.DecodeWalk Ssz.Proofs.Reference.DecodeComposes
  Ssz.Proofs.Reference.DecodeEntry Ssz.Proofs.Reference.DecodeEntry2 Ssz.Proofs.Reference.CallSite.Measure
  Ssz.Proofs.Reference.CallSite.DecodeChild

/-- The ghost room of the write pass: none for a fixed-size root, `size` else. -/
def topRoom (D : Descriptor) (size : Nat) : Nat := if (nodeRec D D.root).sszSize ≠ 0 then 0 else size

section
variable {m m' : Memory} {d ctx sl c start count v nx : Nat}

theorem top_nodeOf (hs : TopSetup m m' d ctx sl c start count v nx) (room : Nat) :
    DecodeValue.nodeOf m' (topArgs m d ctx sl c room) = nodeRec (descriptorAt m d) (descriptorAt m d).root := by
  obtain ⟨hS, hi, _⟩ := top_nums (room := room) hs
  have hj : (descriptorAt m d).root < (descriptorAt m d).nodesCount := hs.valid.2.2.2.2.2.2.2.1
  unfold DecodeValue.nodeOf
  rw [hi]
  show ((descriptorAt m' d).node? _).getD default = _
  rw [hS.node, DecodeEntry2.node_of_lt hj]; rfl

/-! ### Facts on a plain descriptor `D` (no memory read to evaluate) -/

theorem top_vr_nat (D : Descriptor) (v nx size p : Nat)
    (hnx : (nodeRec D D.root).sszSize ≠ 0 → nx = v + (nodeRec D D.root).memSize)
    (hfsz : (nodeRec D D.root).sszSize ≠ 0 → size = (nodeRec D D.root).memSize) :
    (if (deSlot D v).form = formPlace then
        ((deSlot D v).p ≤ p ∧ p < (deSlot D v).p +
          (if (nodeRec D D.root).sszSize ≠ 0 then (nodeRec D D.root).memSize else 16)) ∨
          (nx ≤ p ∧ p < nx + topRoom D size)
      else (deSlot D v).p ≤ p ∧ p < (deSlot D v).p + topRoom D size) ↔ v ≤ p ∧ p < v + size := by
  unfold topRoom deSlot
  generalize nodeRec D D.root = n at *
  have hT : ¬formTop = formPlace := by decide
  rcases Classical.em (n.sszSize = 0) with hs0 | hs0
  · simp only [hs0, ne_eq, not_true_eq_false, if_false, hT]
  · simp only [hs0, ne_eq, not_false_eq_true, if_true]
    rw [hnx hs0, ← hfsz hs0]
    omega

theorem top_fits_nat (D : Descriptor) (v nx size : Nat)
    (hnx : (nodeRec D D.root).sszSize ≠ 0 → nx = v + (nodeRec D D.root).memSize)
    (hfsz : (nodeRec D D.root).sszSize ≠ 0 → size = (nodeRec D D.root).memSize) (hvs : v + size < 2 ^ 64) :
    if (deSlot D v).form = formPlace then
        Fits (deSlot D v).p (if (nodeRec D D.root).sszSize ≠ 0 then (nodeRec D D.root).memSize else 16) ∧
          Fits nx (topRoom D size)
      else Fits (deSlot D v).p (topRoom D size) := by
  unfold topRoom Fits deSlot
  generalize nodeRec D D.root = n at *
  have hT : ¬formTop = formPlace := by decide
  rcases Classical.em (n.sszSize = 0) with hs0 | hs0
  · simp only [hs0, ne_eq, not_true_eq_false, if_false, hT]
    omega
  · simp only [hs0, ne_eq, not_false_eq_true, if_true]
    have := hnx hs0
    have := hfsz hs0
    omega

theorem top_room_nat (D : Descriptor) (v nx size rn : Nat) (hn1 : rn ≤ v + size)
    (hn2 : (nodeRec D D.root).sszSize ≠ 0 → rn = nx) :
    if (deSlot D v).form = formPlace then rn ≤ nx + topRoom D size else rn ≤ (deSlot D v).p + topRoom D size := by
  unfold topRoom deSlot
  generalize nodeRec D D.root = n at *
  have hT : ¬formTop = formPlace := by decide
  rcases Classical.em (n.sszSize = 0) with hs0 | hs0
  · simp only [hs0, ne_eq, not_true_eq_false, if_false, hT]
    omega
  · simp only [hs0, ne_eq, not_false_eq_true, if_true]
    have := hn2 hs0
    omega

theorem top_in_nat (D : Descriptor) (v nx size rn q : Nat) (hn1 : rn ≤ v + size)
    (hn2 : (nodeRec D D.root).sszSize ≠ 0 → rn = nx)
    (hfsz : (nodeRec D D.root).sszSize ≠ 0 → size = (nodeRec D D.root).memSize)
    (hq : if (deSlot D v).form = formPlace then
        ((deSlot D v).p ≤ q ∧ q < (deSlot D v).p + inPlaceOf D D.root (deSlot D v)) ∨ (nx ≤ q ∧ q < rn)
      else (deSlot D v).p ≤ q ∧ q < rn) : v ≤ q ∧ q < v + size := by
  unfold inPlaceOf at hq
  unfold deSlot at hq
  generalize nodeRec D D.root = n at *
  have hT : ¬formTop = formPlace := by decide
  rcases Classical.em (n.sszSize = 0) with hs0 | hs0
  · simp only [hs0, ne_eq, not_true_eq_false, if_false, hT] at hq
    omega
  · simp only [hs0, ne_eq, not_false_eq_true, if_true] at hq
    have := hn2 hs0
    have := hfsz hs0
    omega


/-- The write pass's value region is `[v, v + size)`. -/
theorem top_vr (hs : TopSetup m m' d ctx sl c start count v nx) {size R : Nat}
    (hR : R = topRoom (descriptorAt m d) size)
    (hfsz : (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0 →
      size = (nodeRec (descriptorAt m d) (descriptorAt m d).root).memSize) (q : Address) :
    DecodeValue.valueRegion m' (topArgs m d ctx sl c R) q ↔ v ≤ q.toNat ∧ q.toNat < v + size := by
  obtain ⟨_, _, hr, _, _, hn, _⟩ := top_nums (room := R) hs
  have hnode := top_nodeOf hs R
  have hroom : (topArgs m d ctx sl c R).room = R := rfl
  unfold DecodeValue.valueRegion DecodeValue.inPlace
  rw [hr, hn, hroom]
  unfold DecodeValue.nodeOf at hnode
  dsimp only
  rw [hnode, hR]
  unfold Within
  exact top_vr_nat _ v nx size q.toNat hs.nxFix hfsz

private theorem restrictWritable {memory : Memory} {args : DecodeValue.Args} {v size : Nat}
    (region : ∀ p, DecodeValue.valueRegion memory args p ↔ v ≤ p.toNat ∧ p.toNat < v + size)
    (p : Address) (hp : DecodeValue.writable memory args p) :
    Within args.cursor 16 p ∨ (v ≤ p.toNat ∧ p.toNat < v + size) := by
  rcases hp with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr ((region p).mp h)

set_option maxHeartbeats 12000000 in
/-- Write pass: (a) the callee's entry at `m'` with room `topRoom`; (b) its result as the
walk inside `deTopWalk`; (c) reads as `top_readable`, writes `cursor` and `[v, v + size)`. -/
theorem top_write (hs : TopSetup m m' d ctx sl c start count v nx) (hw1 : ctxWrite m' ctx = 1) (st0 : DState)
    (size : Nat) (htop : deTopWalk (descriptorAt m d) m v start count = .ok (st0, size)) (hvs : v + size < 2 ^ 64)
    (hv8 : v % 8 = 0)
    (hval : ∀ p : Address, v ≤ p.toNat → p.toNat < v + size →
      ¬Within c 16 p ∧ ¬Within sl 32 p ∧ ¬Within start count p ∧ ¬sharedReads m' ctx d p) :
    DecodeValue.entry m' (topArgs m d ctx sl c (topRoom (descriptorAt m d) size)) ∧
    (∀ status m'', DecodeValue.result m' (topArgs m d ctx sl c (topRoom (descriptorAt m d) size)) status m'' →
      Verdict (decWalk (descriptorAt m d) m (start + count) (valueFuel (descriptorAt m d)) (descriptorAt m d).root
          (deSlot (descriptorAt m d) v) count (deState (descriptorAt m d) v start)) status m'' c
        (DecodeValue.writes m' (topArgs m d ctx sl c (topRoom (descriptorAt m d) size)) = true)
        (decodeValue (descriptorAt m d) m (descriptorAt m d).root (deSlot (descriptorAt m d) v) count start nx
          (start + count))) ∧
    (∀ p, DecodeValue.readable m' (topArgs m d ctx sl c (topRoom (descriptorAt m d) size)) p →
      sharedReads m' ctx d p ∨ Within sl 32 p ∨ Within c 16 p ∨ Within start count p) ∧
    (∀ p, DecodeValue.writable m' (topArgs m d ctx sl c (topRoom (descriptorAt m d) size)) p →
      Within c 16 p ∨ (v ≤ p.toNat ∧ p.toNat < v + size)) := by
  generalize hRm : topRoom (descriptorAt m d) size = R
  have hwr : DecodeValue.writes m' (topArgs m d ctx sl c R) = true := by
    show decide (ctxWrite m' ctx = 1) = true
    rw [hw1]; rfl
  have hN := DecodeComposes.allValid_of m d hs.valid
  have hE := DecodeComposes.noEmpty_of m d hs.valid
  have hfsz : (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0 →
      size = (nodeRec (descriptorAt m d) (descriptorAt m d).root).memSize :=
    fun h0 => top_size_fixed m d v start count h0 st0 size htop
  have hvr := top_vr hs hRm.symm hfsz
  have hacc : AccOk (descriptorAt m d) m (start + count) start v (v + size) (valueFuel (descriptorAt m d))
      (descriptorAt m d).root (deSlot (descriptorAt m d) v) count (deState (descriptorAt m d) v start) :=
    top_acc m d v start count hs.valid hs.count64 hs.end56 st0 size htop
  have hco0 : CallOk (descriptorAt m d) (start + count) start (valueFuel (descriptorAt m d))
      (descriptorAt m d).root (deSlot (descriptorAt m d) v) count (deState (descriptorAt m d) v start) := hacc.1
  obtain ⟨_, _, st'', hw'', hnx'', _⟩ := room_clause hN hE _ _ _ _ _ hacc (by omega)
  have href := top_reference (room := R) hs
  obtain ⟨re, ro⟩ := DecodeRef.ref_walk (m := m) hN hE hs.valid rfl (top_callOk' hs)
  rw [top_walk_eq hs] at re ro
  obtain ⟨r, hR, hrn⟩ : ∃ r, decodeValue (descriptorAt m d) m (descriptorAt m d).root (deSlot (descriptorAt m d) v)
      count start nx (start + count) = .ok r ∧ r.next = st''.next := by
    cases hR : decodeValue (descriptorAt m d) m (descriptorAt m d).root (deSlot (descriptorAt m d) v)
        count start nx (start + count) with
    | error e => rw [(re e).mp hR] at hw''; cases hw''
    | ok r =>
      obtain ⟨st2, h2, _, n2⟩ := ro r hR
      rw [hw''] at h2; cases h2
      exact ⟨r, rfl, n2.symm⟩
  have hn1 : r.next ≤ v + size := by
    rcases hnx'' with h1 | h1
    · have e2 := (fixed_acc hN hE _ _ _ _ _ _ hco0 h1 hw'').1
      have e3 := hfsz h1
      have : (deState (descriptorAt m d) v start).next = v + (nodeRec (descriptorAt m d) (descriptorAt m d).root).memSize := by
        rw [(deSlot_fixed _ v start h1).2]
      omega
    · omega
  have hn2 : (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0 → r.next = nx := by
    intro h1
    have e2 := (fixed_acc hN hE _ _ _ _ _ _ hco0 h1 hw'').1
    have : (deState (descriptorAt m d) v start).next = v + (nodeRec (descriptorAt m d) (descriptorAt m d).root).memSize := by
      rw [(deSlot_fixed _ v start h1).2]
    rw [hs.nxFix h1]; omega
  have key : if (deSlot (descriptorAt m d) v).form = formPlace then r.next ≤ nx + R
      else r.next ≤ (deSlot (descriptorAt m d) v).p + R := by
    have k := top_room_nat (descriptorAt m d) v nx size r.next hn1 hn2
    rw [hRm] at k
    exact k
  obtain ⟨_, _, hr, _, hp, hn, hend⟩ := top_nums (room := R) hs
  have hroom : (topArgs m d ctx sl c R).room = R := rfl
  have hnode := top_nodeOf hs R
  have hform := (top_callOk' hs).1.1.2.1
  have hwf := (top_callOk' hs).1.1.2.2.1
  have hj := (top_callOk' hs).1.1.1
  have hWA : DecodeValue.WriteAligned m' (topArgs m d ctx sl c R) := by
    rw [DecodeValue.writeAligned_iff, hr, hn, hnode]
    intro _
    unfold deSlot
    by_cases h0 : (nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0
    · rw [if_pos h0]; exact ⟨fun h => absurd rfl h, fun _ h => absurd h h0⟩
    · rw [if_neg h0]; exact ⟨fun _ => hv8, fun h => absurd h (show ¬formTop = formPlace by decide)⟩
  refine ⟨top_entry_core hs ?_ ?_ ?_ hWA, fun status m'' hres => top_result hs status m'' hres,
    fun p hp' => top_readable hs p hp', restrictWritable hvr⟩
  · -- WriteRegion
    rw [DecodeValue.writeRegion_iff]
    intro _
    refine ⟨?_, fun q hq => ?_, fun r' hr' w hw k hk => ?_⟩
    · rw [hr, hn, hroom]
      unfold DecodeValue.inPlace
      unfold DecodeValue.nodeOf at hnode
      dsimp only
      rw [hnode, ← hRm]
      exact top_fits_nat _ v nx size hs.nxFix hfsz hvs
    · obtain ⟨h1, h2⟩ := (hvr q).mp hq
      obtain ⟨n1, n2, n3, n4⟩ := hval q h1 h2
      rw [hp, hend, Nat.add_sub_cancel_left]
      exact ⟨n1, n2, n3, n4⟩
    · rw [href, hR] at hr'
      cases hr'
      have hq := DecodeRef.ref_region hN hE hj hform hwf (Nat.le_add_right start count) r hR w hw k hk
      have hin : v ≤ w.1 + k ∧ w.1 + k < v + size := by
        clear hvr href re ro hR hacc hco0 hw'' hrn hnode hform hwf hj key hval hs
        unfold inPlaceOf deSlot at hq
        generalize nodeRec (descriptorAt m d) (descriptorAt m d).root = n at hq hn2 hfsz
        have hT : ¬formTop = formPlace := by decide
        rcases Classical.em (n.sszSize = 0) with hs0 | hs0
        · simp only [hs0, ne_eq, not_true_eq_false, if_false, hT] at hq
          omega
        · simp only [hs0, ne_eq, not_false_eq_true, if_true] at hq
          have := hn2 hs0
          have := hfsz hs0
          omega
      have hq64 : w.1 + k < 2 ^ 64 := by omega
      apply (hvr (addr (w.1 + k))).mpr
      rw [addr_toNat _ hq64]
      exact hin
  · -- WriteOk
    rw [DecodeValue.writeOk_iff, href, hr, hn, hroom]
    intro _
    have h64 : r.next < 2 ^ 64 := by omega
    clear hvr href re ro hacc hco0 hw'' hrn hnode hform hwf hj hval hs
    generalize deSlot (descriptorAt m d) v = S at key hR ⊢
    exact ⟨r, hR, h64, key⟩
  · -- MeasureOk: write mode
    rw [DecodeValue.measureOk_iff, hwr]; intro h'; cases h'

end

end Ssz.Proofs.Reference.CallSite.DecodeTop
