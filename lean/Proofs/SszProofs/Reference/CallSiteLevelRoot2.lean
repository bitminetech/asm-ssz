import SszProofs.Reference.CallSiteLevelRoot

/-!
Call-site lemmas, part 2b: `ssz_level_root` → `ssz_hash_pair` (the length or active fields mix-in).

At the call memory `m'` (after `ssz_subtree_root` or `ssz_progressive_root`): the 64 `Ctx` bytes
and the 24 header bytes of the `sha` ByteList are as at entry (`ctxSame`, `shaHead`), `out` holds
the data root of the level (`hout`, from `subtreeRoot_call` or `progressiveRoot_call`), and the 32
stack bytes at `x` hold the mix-in word (`mixWordOf`: `mixinBytes length` for mixin 1, the active
fields word for mixin 2; `hx`). The `Ctx` is apart from the `sha` ByteList by the caller's entry
(`MerkleExtra`).
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame

/-- A `sha` ByteList header survives when its 24 header bytes do. -/
theorem shaList_head {m m' : Memory} {a : Nat} (hs : ShaList m a) (hh : SameBytes m m' a 24) : ShaList m' a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [u64At_same (sb_sub hh (Nat.le_refl a) (by omega))]; exact h3
  · rw [u64_in hh 8 (by omega)]; exact h4
  · rw [u64_in hh 16 (by omega)]; exact h5

end Ssz.Proofs.Reference.CallSite

namespace Ssz.Proofs.Reference.CallSite.LevelRootCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

/-- The 32 bytes the function keeps at `x` for the mix-in call: the length word as `ssz_level_root`
writes it (mixin 1) or the active fields word (mixin 2). -/
def mixWordOf (D : Descriptor) (L : Level) : ByteArray :=
  if L.mixin = 1 then mixinBytes L.length
  else activeWordOf (D.positionsOf ((D.node? (D.nodeIndex L.a)).getD default))

/-- The call memory of the mix-in call. -/
structure MixSetup (m m' : Memory) (a : RArgs) (x : Nat) : Prop where
  ctxSame : SameBytes m m' a.ctx 64
  shaHead : SameBytes m m' (ctxSha m a.ctx) 24
  xRoot : RootBuffer x
  xSha : Apart x 32 (ctxSha m a.ctx) 88
  hx : rootAt m' x = mixWordOf (Ssz.Contract.LevelRoot.D m a) (Ssz.Contract.LevelRoot.L m a)
  hout : rootAt m' a.out = dataRoot (Ssz.Contract.LevelRoot.D m a) m (valueFuel (Ssz.Contract.LevelRoot.D m a))
    (Ssz.Contract.LevelRoot.L m a)

section
variable {m m' : Memory} {a : RArgs} {x : Nat}

/-- The call of `ssz_hash_pair` when `mixin` ≠ 0: (a) its entry at `m'`; (b) its result
gives `out` as the level root at `m`, and the caller's contract result once the level is
still a level of the value; (c) its readable bytes are the caller's readable or writable
bytes or `x`, its writable bytes the caller's. -/
theorem hashPair_call (he : Ssz.Contract.LevelRoot.entry m a) (hs : MixSetup m m' a x)
    (hmix : (Ssz.Contract.LevelRoot.L m a).mixin ≠ 0) :
    Ssz.Contract.HashPair.entry m' (hpArgs a x) ∧
    (∀ st m'', Ssz.Contract.HashPair.result m' (hpArgs a x) st m'' →
      st = Status.OK ∧
      rootAt m'' a.out = levelRoot (Ssz.Contract.LevelRoot.D m a) m (valueFuel (Ssz.Contract.LevelRoot.D m a))
        (Ssz.Contract.LevelRoot.L m a) ∧
      (WalkOf m (valueLevel (Ssz.Contract.LevelRoot.D m a) m a.node a.slot) (levelAt m'' a.level) →
        Ssz.Contract.LevelRoot.result m a Status.OK m'')) ∧
    (∀ p, Ssz.Contract.HashPair.readable m' (hpArgs a x) p →
      Ssz.Contract.LevelRoot.readable m a p ∨ Ssz.Contract.LevelRoot.writable m a p ∨ Within x 32 p) ∧
    (∀ p, Ssz.Contract.HashPair.writable m' (hpArgs a x) p → Ssz.Contract.LevelRoot.writable m a p) := by
  have hsha : Ssz.Contract.HashPair.sha m' (hpArgs a x) = ctxSha m a.ctx := (ctx_fields_frame hs.ctxSame).2.2.2.2.1
  obtain ⟨hx, hLv, _, _, _, hob, _, _, _, _, hoS, _, _, _, _, hE⟩ := id he
  obtain ⟨_, hoC, hoH, _⟩ := hoS
  obtain ⟨c8, cF, _, _, hshl, _, _⟩ := hx.2
  have hml := LevelWalk.level_mixin _ m a.node a.slot _ hLv
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨c8, cF, ?_, hob, hs.xRoot, hob, hoC, ?_, ?_, ?_, ?_⟩ <;> rw [hsha]
    · exact shaList_head hshl hs.shaHead
    · exact hoH
    · exact hoH
    · exact hs.xSha
    · exact hE.1
  · intro st m'' hr
    obtain ⟨r1, r2⟩ := hr
    have r2' : rootAt m'' a.out = hashPair (rootAt m' a.out) (rootAt m' x) := r2
    rw [hs.hout, hs.hx] at r2'
    have hroot : levelRoot (Ssz.Contract.LevelRoot.D m a) m (valueFuel (Ssz.Contract.LevelRoot.D m a))
        (Ssz.Contract.LevelRoot.L m a) = hashPair (dataRoot (Ssz.Contract.LevelRoot.D m a) m
          (valueFuel (Ssz.Contract.LevelRoot.D m a)) (Ssz.Contract.LevelRoot.L m a))
          (mixWordOf (Ssz.Contract.LevelRoot.D m a) (Ssz.Contract.LevelRoot.L m a)) := by
      unfold Ssz.Contract.LevelRoot.D
      rw [MerkleLinks.levelRoot_contract m a.desc a.node a.slot _ he.1.1 he.2.1]
      unfold mixWordOf
      by_cases hm1 : (Ssz.Contract.LevelRoot.L m a).mixin = 1
      · rw [if_pos hm1, if_pos hm1, LevelWalk.mixinBytes_eq _ hml.2]
      · have hm2 : (Ssz.Contract.LevelRoot.L m a).mixin = 2 := by omega
        rw [if_neg hm1, if_neg hm1, if_pos hm2]
    rw [← hroot] at r2'
    exact ⟨r1, r2', fun hw => ⟨rfl, r2', hw⟩⟩
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · have hp' : Within (a.ctx + 32) 8 p := hp
      exact Or.inl (Or.inl (Or.inr (Or.inl (within_mono (by omega) (by omega) hp'))))
    · have hp' : Within (Ssz.Contract.HashPair.sha m' (hpArgs a x)) 88 p := hp
      rw [hsha] at hp'
      exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hp'))))
    · exact Or.inr (Or.inl (Or.inl hp))
    · exact Or.inr (Or.inr hp)
  · intro p hp
    rcases hp with hp | hp
    · exact Or.inl hp
    · have hp' : Within (Ssz.Contract.HashPair.sha m' (hpArgs a x) + 24) 64 p := hp
      rw [hsha] at hp'
      exact Or.inr (Or.inr (Or.inr hp'))

end

end Ssz.Proofs.Reference.CallSite.LevelRootCall
