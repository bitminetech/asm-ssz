import SszProofs.Reference.CallSiteBase
import SszProofs.Reference.LevelWalk
import SszProofs.Reference.MerkleLinks

/-!
Call-site lemmas, part 2: the two calls of `ssz_level_root(ctx, level, work, out)`
(asm/core/arm64/ssz.s).

- `subtreeRoot_call`: `ssz_subtree_root(ctx, level, range, work, out)` on a level below
  `SSZ_DEPTH_SPINE`, with the `Range` `(0, level.depth)` the function wrote on its stack at
  `range`. Before this call the function has written only its stack, so the call memory `m'`
  agrees with `m` on the caller's `readable` bytes and on `work.size`. `out` then holds the
  data root of the level (`dataRoot`).
- `hashPair_call` (`CallSiteLevelRoot2`): `ssz_hash_pair(ctx, out, right, out)` when `mixin` ≠ 0, with
  the 32 bytes at `right` (on the stack) holding the length word (mixin 1) or the active
  fields word (mixin 2), and `out` holding the data root of the first call.
- The calls of a level of depth `SSZ_DEPTH_SPINE` (`ssz_progressive_root`) and of mixin 2
  (`ssz_active_fields_word`) are in `CallSiteProgressiveCalls`.

The `ssz_hash_pair` entry asks `Apart ctx 64 sha 88`. No L0 entry gives it: `Context`
is `DescriptorValid ∧ CtxFor`, and `CtxFor` does not say that the `Ctx` is apart from the
`sha` ByteList. `hashPair_call` takes it as the hypothesis `ctxSha` (a contract gap; every
L2 entry places `sha` at `scratch + 8` and the `Ctx` at `scratch + 96`, which are apart).
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.LevelRootCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

abbrev RArgs := Ssz.Contract.LevelRoot.Args

/-- The arguments of the call of `ssz_subtree_root`, with the range at `r`. -/
def stArgs (a : RArgs) (r : Nat) : Ssz.Contract.SubtreeRoot.Args :=
  ⟨a.ctx, a.level, r, a.work, a.out, a.desc, a.node, a.slot⟩

/-- The arguments of the call of `ssz_hash_pair`, with the length bytes at `x`. -/
def hpArgs (a : RArgs) (x : Nat) : Ssz.Contract.HashPair.Args := ⟨a.ctx, a.out, x, a.out⟩

/-- The range the function writes on its stack at `r`, and the call memory `m'`. -/
structure RangeSetup (m m' : Memory) (a : RArgs) (r : Nat) : Prop where
  agree : AgreeOn (Ssz.Contract.LevelRoot.readable m a) m m'
  work : SameBytes m m' a.work 8
  r8 : r % 8 = 0
  rFits : Fits r 16
  rWork : Apart a.work (workSize m a.work) r 16
  rOut : Apart a.out 32 r 16
  lo : HoldsU64 m' r 0
  depth : HoldsU64 m' (r + 8) (Ssz.Contract.LevelRoot.L m a).depth

section
variable {m m' : Memory} {a : RArgs} {r : Nat}

theorem slotAgree (he : Ssz.Contract.LevelRoot.entry m a) (ha : AgreeOn (Ssz.Contract.LevelRoot.readable m a) m m') :
    SlotAgree m m' a.desc a.node a.slot := LevelRootFrame.slotAgree he ha

/-- The data root of the level is the level root when nothing is mixed in. -/
theorem levelRoot_of_noMixin (he : Ssz.Contract.LevelRoot.entry m a) (h0 : (Ssz.Contract.LevelRoot.L m a).mixin = 0) :
    levelRoot (Ssz.Contract.LevelRoot.D m a) m (valueFuel (Ssz.Contract.LevelRoot.D m a)) (Ssz.Contract.LevelRoot.L m a) =
      dataRoot (Ssz.Contract.LevelRoot.D m a) m (valueFuel (Ssz.Contract.LevelRoot.D m a)) (Ssz.Contract.LevelRoot.L m a) := by
  unfold Ssz.Contract.LevelRoot.D
  rw [MerkleLinks.levelRoot_contract m a.desc a.node a.slot _ he.1.1 he.2.1, if_neg (by omega), if_neg (by omega)]

/-! ## `ssz_level_root` → `ssz_subtree_root` -/

/-- The call of `ssz_subtree_root` on a level below `SSZ_DEPTH_SPINE`: (a) its entry at `m'`; (b) its
result gives `out` as the data root of the level at `m`, the level still a level of the value, and,
when nothing is mixed in, the caller's contract result; (c) its readable bytes are the caller's and
the range, its writable bytes the caller's. -/
theorem subtreeRoot_call (he : Ssz.Contract.LevelRoot.entry m a) (hs : RangeSetup m m' a r)
    (hnsp : (Ssz.Contract.LevelRoot.L m a).depth ≠ depthSpine) :
    Ssz.Contract.SubtreeRoot.entry m' (stArgs a r) ∧
    (∀ st m'', Ssz.Contract.SubtreeRoot.result m' (stArgs a r) st m'' →
      st = Status.OK ∧
      rootAt m'' a.out = dataRoot (Ssz.Contract.LevelRoot.D m a) m (valueFuel (Ssz.Contract.LevelRoot.D m a))
        (Ssz.Contract.LevelRoot.L m a) ∧
      WalkOf m (valueLevel (Ssz.Contract.LevelRoot.D m a) m a.node a.slot) (levelAt m'' a.level) ∧
      ((Ssz.Contract.LevelRoot.L m a).mixin = 0 → Ssz.Contract.LevelRoot.result m a Status.OK m'')) ∧
    (∀ p, Ssz.Contract.SubtreeRoot.readable m' (stArgs a r) p → Ssz.Contract.LevelRoot.readable m a p ∨ Within r 16 p) ∧
    (∀ p, Ssz.Contract.SubtreeRoot.writable m' (stArgs a r) p → Ssz.Contract.LevelRoot.writable m a p) := by
  have hA := slotAgree he hs.agree
  obtain ⟨hS, hl⟩ := LevelRootFrame.args_frame he hs.agree
  have he' := LevelRootFrame.entry_frame he hs.agree hs.work
  have hsh : AgreeOn (sharedReads m a.ctx a.desc) m m' := hs.agree.mono fun p hp => Or.inl hp
  have hws : workSize m' a.work = workSize m a.work := u64At_same hs.work
  have hctx : SameBytes m m' a.ctx 64 := sameBytes_of_agree (hsh.mono fun p hp => Or.inr (Or.inl hp)) he.1.2.2.1
  have hsha : ctxSha m' a.ctx = ctxSha m a.ctx := (ctx_fields_frame hctx).2.2.2.2.1
  have hlo : Ssz.Contract.SubtreeRoot.lo m' (stArgs a r) = 0 := hs.lo.2
  have hd : Ssz.Contract.SubtreeRoot.depth m' (stArgs a r) = (Ssz.Contract.LevelRoot.L m a).depth := hs.depth.2
  have hL' : Ssz.Contract.SubtreeRoot.L m' (stArgs a r) = Ssz.Contract.LevelRoot.L m a := hl
  have hD' : Ssz.Contract.SubtreeRoot.D m' (stArgs a r) = descriptorAt m' a.desc := rfl
  obtain ⟨hx, hLv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := he'
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨hx, hLv, h1, h2, hs.r8, hs.rFits, ?_, ?_, h3, h4, h5, h6, h7, ?_, ?_, h8, h9, h10, h11, h12, h13⟩
    · show Ssz.Contract.SubtreeRoot.depth m' (stArgs a r) ≤ (Ssz.Contract.SubtreeRoot.L m' (stArgs a r)).depth
      rw [hd, hL']
    · show RangeStart (Ssz.Contract.SubtreeRoot.L m' (stArgs a r)).depth (Ssz.Contract.SubtreeRoot.lo m' (stArgs a r))
        (Ssz.Contract.SubtreeRoot.depth m' (stArgs a r))
      exact Or.inl (by simp only [hlo, Nat.zero_mod])
    · show Apart a.work (workSize m' a.work) r 16
      rw [hws]; exact hs.rWork
    · exact hs.rOut
  · intro st m'' hr
    obtain ⟨r1, r2, r3, -⟩ := hr
    have r2' : rootAt m'' a.out = subtreeRoot (descriptorAt m' a.desc) m' (valueFuel (descriptorAt m' a.desc))
        (Ssz.Contract.SubtreeRoot.L m' (stArgs a r)) (Ssz.Contract.SubtreeRoot.lo m' (stArgs a r))
        (Ssz.Contract.SubtreeRoot.depth m' (stArgs a r)) := r2
    rw [hL', hlo, hd, valueFuel_same hA.same, subtreeRoot_frame hA he.2.1 _ (Nat.le_of_succ_le (valueFuel_ge _))] at r2'
    have r3' := walkOf_back hA r3
    rw [← dataRoot_of_ne_spine _ _ _ _ hnsp] at r2'
    refine ⟨r1, r2', r3', fun h0 => ⟨rfl, ?_, r3'⟩⟩
    rw [levelRoot_of_noMixin he h0]; exact r2'
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · left; left
      have hp' : sharedReads m' a.ctx a.desc p := hp
      rw [sharedReads_frame he.1.1 he.1.2 hsh] at hp'; exact hp'
    · left; right; left; exact hp
    · right; exact hp
    · left; right; right
      have hN : (stArgs a r).node = a.node := rfl
      have hS' : (stArgs a r).slot = a.slot := rfl
      rw [hD', hN, hS', hA.slotSame.span] at hp; exact hp
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · exact Or.inl hp
    · have hp' : Within a.work (workSize m' a.work) p := hp
      rw [hws] at hp'; exact Or.inr (Or.inl hp')
    · exact Or.inr (Or.inr (Or.inl hp))
    · have hp' : Within (ctxSha m' a.ctx + 24) 64 p := hp
      rw [hsha] at hp'; exact Or.inr (Or.inr (Or.inr hp'))

end

end Ssz.Proofs.Reference.CallSite.LevelRootCall
