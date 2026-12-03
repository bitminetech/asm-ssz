import SszProofs.Reference.CallSiteSubtree

/-!
Call-site lemmas, part 3c: `ssz_subtree_root` → `ssz_hash_pair` (the merge loop, label 21,
and the closing loop, label 41).

Every call is `ssz_hash_pair(ctx, left, right, h)` with `h` = `subtreeNodeAt work depth`
and each of `left`, `right` a `Node`: a frontier slot `subtreeSlotAt work j` (`j ≤ depth`),
`h` itself, or a zero root `zero + 32 j` (`j ≤ 64`).

The `Ctx` apart from the `sha` ByteList, the zero roots 8-aligned and apart from it come
from the caller's entry (its last conjuncts, `MerkleExtra`: `extraOf`).
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.SubtreeCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

local notation "sdp" => Ssz.Contract.SubtreeRoot.depth

/-- The arguments of a hash call into `h`. -/
def hashArgs (m : Memory) (a : SArgs) (left right : Nat) : Ssz.Contract.HashPair.Args :=
  ⟨a.ctx, left, right, subtreeNodeAt a.work (sdp m a)⟩

/-- The 32-byte nodes a hash call of the loops reads. -/
def Node (m : Memory) (a : SArgs) (p : Nat) : Prop :=
  (∃ j, j ≤ sdp m a ∧ p = subtreeSlotAt a.work j) ∨ p = subtreeNodeAt a.work (sdp m a) ∨
    (∃ j, j ≤ 64 ∧ p = ctxZero m a.ctx + 32 * j)

/-- The call memory of a hash call: the shared reads the entries need (`HashSetup.of_kept`
gives it from `Kept`). -/
structure HashSetup (m m' : Memory) (a : SArgs) : Prop where
  agree : L0Agree m m' a.ctx a.desc

section
variable {m m' : Memory} {a : SArgs}

/-- The last four conjuncts of the entry. -/
theorem extraOf (he : Ssz.Contract.SubtreeRoot.entry m a) : MerkleExtra m a.ctx a.desc a.node := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, e2, e3, e4, _⟩ := he
  exact ⟨e1, e2, e3, e4⟩

/-- A hash call memory from what the loops wrote: every byte the caller reads and may not
write is as at entry (`Kept`, the form a loop invariant gives). -/
theorem HashSetup.of_kept (he : Ssz.Contract.SubtreeRoot.entry m a) (hk : Kept m m' a) : HashSetup m m' a :=
  ⟨(kept_agree he hk).1⟩

/-- A node is a `Root` buffer apart from the `sha` ByteList, and its bytes are the caller's
readable (a zero root) or writable (the work area) bytes. -/
theorem node_facts (he : Ssz.Contract.SubtreeRoot.entry m a) (hs : HashSetup m m' a) {p : Nat} (hp : Node m a p) :
    RootBuffer p ∧ Apart p 32 (ctxSha m a.ctx) 88 ∧
      ∀ q, Within p 32 q → Ssz.Contract.SubtreeRoot.readable m a q ∨ Ssz.Contract.SubtreeRoot.writable m a q := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := SubtreeContract.SubtreeRoot.subtree_work m a he
  obtain ⟨hx, _, _, _, _, _, _, _, ⟨hw8, _, hwF⟩, _, _, _, _, _, _, h14, _, _, _, _, _⟩ := id he
  have hWF : a.work + workSize m a.work ≤ 2 ^ 64 := hwF
  unfold subtreeOwnBytes at w1 w2
  have inWork : ∀ b, a.work ≤ b → b + 32 ≤ a.work + workSize m a.work → b % 8 = 0 →
      RootBuffer b ∧ Apart b 32 (ctxSha m a.ctx) 88 ∧
        ∀ q, Within b 32 q → Ssz.Contract.SubtreeRoot.readable m a q ∨ Ssz.Contract.SubtreeRoot.writable m a q := by
    intro b hb1 hb2 hb8
    refine ⟨⟨hb8, by unfold Fits; omega⟩, apart_mono hb1 hb2 h14.2.2.1, fun q hq => ?_⟩
    exact Or.inr (Or.inr (Or.inl (within_mono hb1 hb2 hq)))
  rcases hp with ⟨j, hj, rfl⟩ | rfl | ⟨j, hj, rfl⟩
  · obtain ⟨e1, e2⟩ := w5 j hj
    exact inWork _ (by omega) (by omega) (by unfold subtreeSlotAt; omega)
  · exact inWork _ (by unfold subtreeNodeAt; omega) (by omega) (by unfold subtreeNodeAt; omega)
  · have hz := hx.2.2.2.2.2.2.1.1
    have hz8 := (extraOf he).2.1
    unfold Fits at hz
    refine ⟨⟨by omega, by unfold Fits; omega⟩, apart_mono (by omega) (by omega) (extraOf he).2.2.1, fun q hq => ?_⟩
    exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (within_mono (by omega) (by omega) hq)))))

/-- The zero root `j` at the call memory. -/
theorem zero_root (he : Ssz.Contract.SubtreeRoot.entry m a) (hs : HashSetup m m' a) (j : Nat) (hj : j ≤ 64) :
    rootAt m' (ctxZero m a.ctx + 32 * j) = EthLib.Serialization.Ssz.zeroSubtree j := by
  have hz' := zeroTable_frame he.1.2.2.2.2.2.2.1 hs.agree.zero
  exact hz'.2 j hj

/-- A hash call into `h` of the merge or closing loop: (a) its entry at `m'`; (b) its result
is the hash of the two nodes at `m'`; (c) its readable bytes are the caller's readable or
writable bytes, its writable bytes the caller's. -/
theorem hashPair_call (he : Ssz.Contract.SubtreeRoot.entry m a) (hs : HashSetup m m' a) {left right : Nat}
    (hl : Node m a left) (hr : Node m a right) :
    Ssz.Contract.HashPair.entry m' (hashArgs m a left right) ∧
    (∀ st m'', Ssz.Contract.HashPair.result m' (hashArgs m a left right) st m'' →
      st = Status.OK ∧ rootAt m'' (subtreeNodeAt a.work (sdp m a)) = hashPair (rootAt m' left) (rootAt m' right)) ∧
    (∀ p, Ssz.Contract.HashPair.readable m' (hashArgs m a left right) p →
      Ssz.Contract.SubtreeRoot.readable m a p ∨ Ssz.Contract.SubtreeRoot.writable m a p) ∧
    (∀ p, Ssz.Contract.HashPair.writable m' (hashArgs m a left right) p → Ssz.Contract.SubtreeRoot.writable m a p) := by
  have hsha : Ssz.Contract.HashPair.sha m' (hashArgs m a left right) = ctxSha m a.ctx := hs.agree.shaEq
  obtain ⟨hlR, hlS, hlQ⟩ := node_facts he hs hl
  obtain ⟨hrR, hrS, hrQ⟩ := node_facts he hs hr
  obtain ⟨hoR, hoS, hoQ⟩ := node_facts he hs (p := subtreeNodeAt a.work (sdp m a)) (Or.inr (Or.inl rfl))
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := SubtreeContract.SubtreeRoot.subtree_work m a he
  obtain ⟨hx, _, _, _, _, _, _, _, ⟨hw8, _, hwF⟩, _, _, _, _, _, _, h14, _, _, _, _, _⟩ := id he
  obtain ⟨c8, cF, _, _, hshl, _, _⟩ := hx.2
  have hoW : a.work ≤ subtreeNodeAt a.work (sdp m a) ∧
      subtreeNodeAt a.work (sdp m a) + 32 ≤ a.work + workSize m a.work := by
    unfold subtreeOwnBytes at w1 w2; unfold subtreeNodeAt at w4 ⊢; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨c8, cF, ?_, hlR, hrR, hoR, ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [hsha])
    · exact shaList_head hshl hs.agree.sha
    · exact apart_mono hoW.1 hoW.2 h14.2.1
    · exact hoS
    · exact hlS
    · exact hrS
    · exact (extraOf he).1
  · intro st m'' h
    exact h
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · have hp' : Within (a.ctx + 32) 8 p := hp
      exact Or.inl (Or.inl (Or.inr (Or.inl (within_mono (by omega) (by omega) hp'))))
    · have hp' : Within (Ssz.Contract.HashPair.sha m' (hashArgs m a left right)) 88 p := hp
      rw [hsha] at hp'
      exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hp'))))
    · exact hlQ p hp
    · exact hrQ p hp
  · intro p hp
    rcases hp with hp | hp
    · have hp' : Within (subtreeNodeAt a.work (sdp m a)) 32 p := hp
      exact Or.inr (Or.inl (within_mono hoW.1 hoW.2 hp'))
    · have hp' : Within (Ssz.Contract.HashPair.sha m' (hashArgs m a left right) + 24) 64 p := hp
      rw [hsha] at hp'
      exact Or.inr (Or.inr (Or.inr hp'))

end

end Ssz.Proofs.Reference.CallSite.SubtreeCall
