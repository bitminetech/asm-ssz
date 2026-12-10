import SszProofs.Reference.CallSiteProgressive
import SszProofs.Reference.CallSiteLevelRoot2
import SszProofs.Reference.CallSiteShared

/-!
Call-site lemmas for the new edges of the Merkle recursion, framed: the call memory `m'` differs
from the entry memory `m` of the caller (the caller has written only its stack since), and each
lemma has the shape of the existing framed edges (`LevelRootCall.subtreeRoot_call`,
`LevelRootCall.hashPair_call`).

Every lemma has four parts: (a) the callee's entry at `m'`; (b) the callee's result, stated at `m'`,
gives the reference value computed at `m`; (c) the callee's readable bytes are bytes the caller reads
(or its own stack buffer); (d) the callee's writable bytes are bytes the caller may write (or its own
stack buffer).

- `LevelRootCall.progressiveRoot_call`: `ssz_level_root` → `ssz_progressive_root`, range `(0, 0)`,
  level depth `SSZ_DEPTH_SPINE`. `out` then holds `dataRoot`.
- `LevelRootCall.activeFields_call`: `ssz_level_root` → `ssz_active_fields_word` (mixin 2); the word
  at `x` is `mixWordOf`, the input of `LevelRootCall.hashPair_call` (mixin 2).
- `ProgressiveCall.subtreeRoot_call`: `ssz_progressive_root` → `ssz_subtree_root` at a spine range
  `(lo, d)` that the function wrote at `r`, subtree root into `t`.
- `ProgressiveCall.hashPair_call`: `ssz_progressive_root` → `ssz_hash_pair`, `out := hash(t, out)`.
- `ProgressiveCall.PRFrame.{slotAgree, args_frame, entry_frame, result_frame}`: the framing lemmas
  of the contract of `ssz_progressive_root` (as `Frame.SubtreeRootFrame`).
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.ProgressiveCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

/-! ## The contract of `ssz_progressive_root` under framing -/

namespace PRFrame

open Ssz.Contract.ProgressiveRoot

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

/-- The entry holds in `m'` when `m'` agrees with `m` on `readable m a` (the descriptor, the `Ctx`, the
`sha` header, the zero roots, `level`, `range`, the value) and on the 8 bytes of `work.size`. -/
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
  · show (L m' a).depth = depthSpine
    rw [hl]; exact h5
  · show SpineStart (lo m' a) (depth m' a)
    rw [hlo, hd]; exact h6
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
theorem result_frame {m m' m'' : Memory} {a : Args} {st : Nat} (he : entry m a)
    (ha : AgreeOn (readable m a) m m') (hr : result m' a st m'') :
    st = Status.OK ∧
      rootAt m'' a.out = spineWith (leafRoot (D m a) m (valueFuel (D m a)) (L m a)) (L m a).count (lo m a) (depth m a) ∧
      WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt m'' a.level) ∧
      workSize m'' a.work = workSize m' a.work := by
  have hA := slotAgree he ha
  obtain ⟨hS, hl, hlo, hd⟩ := args_frame he ha
  have e1 : spineWith (leafRoot (D m' a) m' (valueFuel (D m a)) (L m a)) (L m a).count (lo m a) (depth m a) =
      spineWith (leafRoot (D m a) m (valueFuel (D m a)) (L m a)) (L m a).count (lo m a) (depth m a) :=
    MerkleLinks.spineWith_congr _ _ _
      (fun k hk => leafRoot_frame hA he.2.1 _ (Nat.le_of_succ_le (valueFuel_ge _)) k hk) _ _ _ (Nat.sub_le _ _)
  obtain ⟨r1, r2, r3, r4⟩ := hr
  rw [hl, hlo, hd, valueFuel_same hS, e1] at r2
  exact ⟨r1, r2, walkOf_back hA r3, r4⟩

end PRFrame

/-! ## `ssz_progressive_root` → `ssz_subtree_root` -/

/-- Every byte `ssz_progressive_root` reads and may not write is as at entry gives the shared reads
(`L0Agree`) and the value's bytes. -/
theorem pkept_agree {m m' : Memory} {a : PArgs} (he : Ssz.Contract.ProgressiveRoot.entry m a)
    (hk : ∀ p, Ssz.Contract.ProgressiveRoot.readable m a p → ¬Ssz.Contract.ProgressiveRoot.writable m a p →
      m' p = m p) :
    L0Agree m m' a.ctx a.desc ∧ AgreeOn (slotSpan (Ssz.Contract.ProgressiveRoot.D m a) m a.node a.slot) m m' := by
  obtain ⟨hx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s16, s17, s18, v19, v20, v21, e1, _, e3, _, c1, c2, _⟩ := he
  exact ⟨l0agree_of_kept hx (fun p hp hw => hk p (Or.inl hp) hw) s17 s16 s18 e1 e3 c1,
    span_of_kept (fun p hp hw => hk p (Or.inr (Or.inr (Or.inr hp))) hw) v20 v19 v21 c2⟩

/-- Two levels of the same value (in the sense of `WalkOf`) have the same subtree roots. -/
theorem subtreeRoot_walkOf (D : Descriptor) (m : Memory) (i : Nat) (s : SlotRef) (L1 L2 : Level) (f lo d : Nat)
    (h1 : WalkOf m (valueLevel D m i s) L1) (h2 : WalkOf m (valueLevel D m i s) L2) :
    subtreeRoot D m f L1 lo d = subtreeRoot D m f L2 lo d := by
  have c1 := (SubtreeContract.walkOf_same m _ _ h1).2.1
  have c2 := (SubtreeContract.walkOf_same m _ _ h2).2.1
  unfold subtreeRoot
  rw [c1, ← c2]
  exact MerkleLinks.subtreeWith_congr _ _ _
    (fun k _ => (SubtreeContract.leafRoot_walkOf D m i s L1 f k h1).trans
      (SubtreeContract.leafRoot_walkOf D m i s L2 f k h2).symm) d lo

/-- The call memory of a call of `ssz_subtree_root` from `ssz_progressive_root`: the range `(lo, d)`
(a spine level) that the function wrote at `r`, and the buffer `t` for the subtree root, both on its
stack. Every byte the caller reads and may not write is as at entry (`agree`; the earlier callees
wrote only `out`, `work`, the walk fields of `level`, the `sha` input bytes and the stack), and the
level at `m'` is a level of the value (`walk`: its walk fields moved by the earlier calls). The facts
about `r` and `t` are stated at the entry memory `m` (`ApartFromShared` and `ApartFromValue` depend
on the memory; they transport). -/
structure SubSetup (m m' : Memory) (a : PArgs) (r t lo d : Nat) : Prop where
  agree : AgreeOn (fun p => Ssz.Contract.ProgressiveRoot.readable m a p ∧
    ¬Ssz.Contract.ProgressiveRoot.writable m a p) m m'
  walk : WalkOf m (valueLevel (Ssz.Contract.ProgressiveRoot.D m a) m a.node a.slot) (levelAt m' a.level)
  work : SameBytes m m' a.work 8
  spine : SpineStart lo d
  r8 : r % 8 = 0
  rFits : Fits r 16
  rLo : HoldsU64 m' r lo
  rDepth : HoldsU64 m' (r + 8) d
  tRoot : RootBuffer t
  wt : Apart a.work (workSize m a.work) t 32
  lt : Apart t 32 a.level levelSize
  wr : Apart a.work (workSize m a.work) r 16
  tr : Apart t 32 r 16
  tShared : ApartFromShared m a.ctx a.desc t 32
  tValue : ApartFromValue (Ssz.Contract.ProgressiveRoot.D m a) m a.node a.slot t 32

section
variable {m m' : Memory} {a : PArgs} {r t lo d : Nat}

/-- The call of `ssz_subtree_root` at spine range `(lo, d)`: (a) its entry at `m'`; (b) its result
gives `t` as the subtree root at `m` of the range `(lo, d)` of the level, the level still a level of
the value, and `work.size` as at `m`; (c) its readable bytes are the caller's or the range at `r`;
(d) its writable bytes are the caller's or the buffer `t`. -/
theorem subtreeRoot_call (he : Ssz.Contract.ProgressiveRoot.entry m a) (hs : SubSetup m m' a r t lo d) :
    Ssz.Contract.SubtreeRoot.entry m' (stArgs a r t) ∧
    (∀ st m'', Ssz.Contract.SubtreeRoot.result m' (stArgs a r t) st m'' →
      st = Status.OK ∧
      rootAt m'' t = subtreeRoot (Ssz.Contract.ProgressiveRoot.D m a) m (valueFuel (Ssz.Contract.ProgressiveRoot.D m a))
        (Ssz.Contract.ProgressiveRoot.L m a) lo d ∧
      WalkOf m (valueLevel (Ssz.Contract.ProgressiveRoot.D m a) m a.node a.slot) (levelAt m'' a.level) ∧
      workSize m'' a.work = workSize m a.work) ∧
    (∀ p, Ssz.Contract.SubtreeRoot.readable m' (stArgs a r t) p →
      Ssz.Contract.ProgressiveRoot.readable m a p ∨ Within r 16 p) ∧
    (∀ p, Ssz.Contract.SubtreeRoot.writable m' (stArgs a r t) p →
      Ssz.Contract.ProgressiveRoot.writable m a p ∨ Within t 32 p) := by
  obtain ⟨hag, hspan⟩ := pkept_agree he (fun p hr hw => hs.agree p ⟨hr, hw⟩)
  have hA : SlotAgree m m' a.desc a.node a.slot := ⟨he.1.1, he.2.1.1, hag.desc, hspan⟩
  have hS := hA.same
  have hx := he.1
  have hLm : LevelOf (descriptorAt m a.desc) m a.node a.slot (levelAt m' a.level) := ⟨he.2.1.1, hs.walk⟩
  have hws : workSize m' a.work = workSize m a.work := u64At_same hs.work
  have hdm' : (levelAt m' a.level).depth = depthSpine := by
    have h1 := (SubtreeContract.walkOf_same m _ _ hs.walk).2.2.2.2.1
    have h2 := (SubtreeContract.walkOf_same m _ _ he.2.1.2).2.2.2.2.1
    have h3 : (levelAt m a.level).depth = depthSpine := he.2.2.2.2.2.2.1
    rw [h1, ← h2]; exact h3
  have hD' : Ssz.Contract.SubtreeRoot.D m' (stArgs a r t) = descriptorAt m' a.desc := rfl
  have e1 : u64At m' r = lo := hs.rLo.2
  have e2 : u64At m' (r + 8) = d := hs.rDepth.2
  have hsp : SpineStart (rangeLo m' r) (rangeDepth m' r) := by
    show SpineStart (u64At m' r) (u64At m' (r + 8)); rw [e1, e2]; exact hs.spine
  have hAS := apartFromShared_agree hx hag
  obtain ⟨-, -, c3, c4, -, -, -, -, c9, -, -, c12, -, -, -, c16, -, c18, c19, -, c21, c22, c23, c24, c25,
    c26, c27, c28⟩ := id he
  obtain ⟨f1, f2, f3, f4⟩ := merkleExtra_agree hx hag (j := a.node) ⟨c22, c23, c24, c25⟩ (Nat.le_refl _)
  obtain ⟨g1, g2⟩ := shaApart_agree hx hag hA ⟨c26, c27⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨context_agree hx hag, levelOf_frame hA hLm, c3, c4, hs.r8, hs.rFits, ?_, ?_, ?_, hs.tRoot, ?_, ?_,
      hs.lt, ?_, hs.tr, ?_, (hAS _ _).mpr hs.tShared, (hAS _ _).mpr c18, ?_, (hA.apart _ _).mpr hs.tValue,
      (hA.apart _ _).mpr c21, f1, f2, f3, f4, g1, g2, ?_⟩
    · show rangeDepth m' r ≤ (levelAt m' a.level).depth
      rw [hdm']; exact (rangeStart_of_spineStart hsp).1
    · show RangeStart (levelAt m' a.level).depth (rangeLo m' r) (rangeDepth m' r)
      rw [hdm']; exact (rangeStart_of_spineStart hsp).2
    · show WorkFor m' a.work (workNeed (descriptorAt m' a.desc) a.node)
      rw [workNeed_same hS, workFor_frame hs.work]; exact c9
    · show Apart a.work (workSize m' a.work) t 32
      rw [hws]; exact hs.wt
    · show Apart a.work (workSize m' a.work) a.level levelSize
      rw [hws]; exact c12
    · show Apart a.work (workSize m' a.work) r 16
      rw [hws]; exact hs.wr
    · show ApartFromShared m' a.ctx a.desc a.work (workSize m' a.work)
      rw [hws]; exact (hAS _ _).mpr c16
    · show ApartFromValue (descriptorAt m' a.desc) m' a.node a.slot a.work (workSize m' a.work)
      rw [hws]; exact (hA.apart _ _).mpr c19
    · show a.work + workSize m' a.work < 2 ^ 64
      rw [hws]; exact c28
  · intro st m'' hr
    obtain ⟨r1, r2, r3, r4⟩ := hr
    have r2' : rootAt m'' t = subtreeRoot (descriptorAt m' a.desc) m' (valueFuel (descriptorAt m' a.desc))
        (levelAt m' a.level) (u64At m' r) (u64At m' (r + 8)) := r2
    have r4' : workSize m'' a.work = workSize m' a.work := r4
    rw [e1, e2, valueFuel_same hS, subtreeRoot_frame hA hLm _ (Nat.le_of_succ_le (valueFuel_ge _))] at r2'
    rw [subtreeRoot_walkOf (descriptorAt m a.desc) m a.node a.slot _ _ _ _ _ hs.walk he.2.1.2] at r2'
    exact ⟨r1, r2', walkOf_back hA r3, r4'.trans hws⟩
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · left; left
      have hp' : sharedReads m' a.ctx a.desc p := hp
      rw [sharedReads_agree hx hag] at hp'; exact hp'
    · left; right; left; exact hp
    · right; exact hp
    · left; right; right; right
      have hN : (stArgs a r t).node = a.node := rfl
      have hS' : (stArgs a r t).slot = a.slot := rfl
      rw [hD', hN, hS', hA.slotSame.span] at hp; exact hp
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · exact Or.inr hp
    · have hp' : Within a.work (workSize m' a.work) p := hp
      rw [hws] at hp'; exact Or.inl (Or.inr (Or.inl hp'))
    · exact Or.inl (Or.inr (Or.inr (Or.inl hp)))
    · have hp' : Within (ctxSha m' a.ctx + 24) 64 p := hp
      rw [hag.shaEq] at hp'; exact Or.inl (Or.inr (Or.inr (Or.inr hp')))

end

/-! ## `ssz_progressive_root` → `ssz_hash_pair` -/

/-- The call memory of `ssz_hash_pair(ctx, t, out, out)`: the subtree root at `t` (on the stack,
apart from the `sha` ByteList), the `Ctx` and the `sha` header as at entry. -/
structure HashSetup (m m' : Memory) (a : PArgs) (t : Nat) : Prop where
  ctxSame : SameBytes m m' a.ctx 64
  shaHead : SameBytes m m' (ctxSha m a.ctx) 24
  tRoot : RootBuffer t
  tSha : Apart t 32 (ctxSha m a.ctx) 88

section
variable {m m' : Memory} {a : PArgs} {t : Nat}

/-- The call of `ssz_hash_pair` with `out := hash(t, out)`: (a) its entry at `m'`; (b) its result is
the hash of the bytes at `t` and at `out` at `m'`; (c) its readable bytes are the caller's readable or
writable bytes or `t`; (d) its writable bytes are the caller's. -/
theorem hashPair_call (he : Ssz.Contract.ProgressiveRoot.entry m a) (hs : HashSetup m m' a t) :
    Ssz.Contract.HashPair.entry m' (hpArgs a t) ∧
    (∀ st m'', Ssz.Contract.HashPair.result m' (hpArgs a t) st m'' →
      st = Status.OK ∧ rootAt m'' a.out = hashPair (rootAt m' t) (rootAt m' a.out)) ∧
    (∀ p, Ssz.Contract.HashPair.readable m' (hpArgs a t) p →
      Ssz.Contract.ProgressiveRoot.readable m a p ∨ Ssz.Contract.ProgressiveRoot.writable m a p ∨ Within t 32 p) ∧
    (∀ p, Ssz.Contract.HashPair.writable m' (hpArgs a t) p → Ssz.Contract.ProgressiveRoot.writable m a p) := by
  have hsha : Ssz.Contract.HashPair.sha m' (hpArgs a t) = ctxSha m a.ctx := (ctx_fields_frame hs.ctxSame).2.2.2.2.1
  obtain ⟨hx, _, _, _, _, _, _, _, _, hob, _, _, _, _, _, _, hAo, _, _, _, _, hcs, _, _, _, _, _, _⟩ := id he
  obtain ⟨_, hoC, hoS, _⟩ := hAo
  obtain ⟨c8, cF, _, _, hshl, _, _⟩ := hx.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨c8, cF, ?_, hs.tRoot, hob, hob, hoC, ?_, ?_, ?_, ?_⟩ <;> rw [hsha]
    · exact shaList_head hshl hs.shaHead
    · exact hoS
    · exact hs.tSha
    · exact hoS
    · exact hcs
  · intro st m'' h
    exact h
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · have hp' : Within (a.ctx + 32) 8 p := hp
      exact Or.inl (Or.inl (Or.inr (Or.inl (within_mono (by omega) (by omega) hp'))))
    · have hp' : Within (Ssz.Contract.HashPair.sha m' (hpArgs a t)) 88 p := hp
      rw [hsha] at hp'
      exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hp'))))
    · exact Or.inr (Or.inr hp)
    · exact Or.inr (Or.inl (Or.inl hp))
  · intro p hp
    rcases hp with hp | hp
    · exact Or.inl hp
    · have hp' : Within (Ssz.Contract.HashPair.sha m' (hpArgs a t) + 24) 64 p := hp
      rw [hsha] at hp'
      exact Or.inr (Or.inr (Or.inr hp'))

end

end Ssz.Proofs.Reference.CallSite.ProgressiveCall

/-! ## `ssz_level_root` → `ssz_progressive_root` and `ssz_active_fields_word` -/

namespace Ssz.Proofs.Reference.CallSite.LevelRootCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

/-- The call memory of `ssz_progressive_root` from `ssz_level_root`: the `Range` `(0, 0)` that the
function wrote on its stack at `r`; only its stack was written since the entry. -/
structure ProgSetup (m m' : Memory) (a : RArgs) (r : Nat) : Prop where
  agree : AgreeOn (Ssz.Contract.LevelRoot.readable m a) m m'
  work : SameBytes m m' a.work 8
  r8 : r % 8 = 0
  rFits : Fits r 16
  rWork : Apart a.work (workSize m a.work) r 16
  rOut : Apart a.out 32 r 16
  lo : HoldsU64 m' r 0
  depth : HoldsU64 m' (r + 8) 0

section
variable {m m' : Memory} {a : RArgs} {r : Nat}

/-- The call of `ssz_progressive_root` on a level of depth `SSZ_DEPTH_SPINE`: (a) its entry at `m'`;
(b) its result gives `out` as the data root of the level at `m`, the level still a level of the value,
`work.size` as at `m`, and, when nothing is mixed in, the caller's contract result; (c) its readable
bytes are the caller's or the range at `r`; (d) its writable bytes are the caller's. -/
theorem progressiveRoot_call (he : Ssz.Contract.LevelRoot.entry m a) (hs : ProgSetup m m' a r)
    (hsp : (Ssz.Contract.LevelRoot.L m a).depth = depthSpine) :
    Ssz.Contract.ProgressiveRoot.entry m' (ProgressiveCall.prArgs a r) ∧
    (∀ st m'', Ssz.Contract.ProgressiveRoot.result m' (ProgressiveCall.prArgs a r) st m'' →
      st = Status.OK ∧
      rootAt m'' a.out = dataRoot (Ssz.Contract.LevelRoot.D m a) m (valueFuel (Ssz.Contract.LevelRoot.D m a))
        (Ssz.Contract.LevelRoot.L m a) ∧
      WalkOf m (valueLevel (Ssz.Contract.LevelRoot.D m a) m a.node a.slot) (levelAt m'' a.level) ∧
      workSize m'' a.work = workSize m a.work ∧
      ((Ssz.Contract.LevelRoot.L m a).mixin = 0 → Ssz.Contract.LevelRoot.result m a Status.OK m'')) ∧
    (∀ p, Ssz.Contract.ProgressiveRoot.readable m' (ProgressiveCall.prArgs a r) p →
      Ssz.Contract.LevelRoot.readable m a p ∨ Within r 16 p) ∧
    (∀ p, Ssz.Contract.ProgressiveRoot.writable m' (ProgressiveCall.prArgs a r) p →
      Ssz.Contract.LevelRoot.writable m a p) := by
  have hA := LevelRootFrame.slotAgree he hs.agree
  obtain ⟨-, hl⟩ := LevelRootFrame.args_frame he hs.agree
  have he' := LevelRootFrame.entry_frame he hs.agree hs.work
  have hsh : AgreeOn (sharedReads m a.ctx a.desc) m m' := hs.agree.mono fun p hp => Or.inl hp
  have hws : workSize m' a.work = workSize m a.work := u64At_same hs.work
  have hctx : SameBytes m m' a.ctx 64 := sameBytes_of_agree (hsh.mono fun p hp => Or.inr (Or.inl hp)) he.1.2.2.1
  have hsha : ctxSha m' a.ctx = ctxSha m a.ctx := (ctx_fields_frame hctx).2.2.2.2.1
  have hD' : Ssz.Contract.ProgressiveRoot.D m' (ProgressiveCall.prArgs a r) = descriptorAt m' a.desc := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ProgressiveCall.progressiveEntry he' (by rw [hl]; exact hsp) hs.lo.2 hs.depth.2 hs.r8 hs.rFits
      (by rw [hws]; exact hs.rWork) hs.rOut
  · intro st m'' hr
    obtain ⟨r1, r2, r3, r4⟩ := hr
    have r2' : rootAt m'' a.out = spineWith (leafRoot (descriptorAt m' a.desc) m' (valueFuel (descriptorAt m' a.desc))
        (Ssz.Contract.LevelRoot.L m' a)) (Ssz.Contract.LevelRoot.L m' a).count (u64At m' r) (u64At m' (r + 8)) := r2
    have r4' : workSize m'' a.work = workSize m' a.work := r4
    have e1 : spineWith (leafRoot (descriptorAt m' a.desc) m' (valueFuel (descriptorAt m a.desc))
          (Ssz.Contract.LevelRoot.L m a)) (Ssz.Contract.LevelRoot.L m a).count 0 0 =
        spineWith (leafRoot (descriptorAt m a.desc) m (valueFuel (descriptorAt m a.desc))
          (Ssz.Contract.LevelRoot.L m a)) (Ssz.Contract.LevelRoot.L m a).count 0 0 :=
      MerkleLinks.spineWith_congr _ _ _
        (fun k hk => leafRoot_frame hA he.2.1 _ (Nat.le_of_succ_le (valueFuel_ge _)) k hk) _ _ _ (Nat.sub_le _ _)
    rw [hs.lo.2, hs.depth.2, hl, valueFuel_same hA.same, e1] at r2'
    rw [← dataRoot_of_spine _ _ _ _ hsp] at r2'
    have r3' := walkOf_back hA r3
    refine ⟨r1, r2', r3', r4'.trans hws, fun h0 => ⟨rfl, ?_, r3'⟩⟩
    rw [levelRoot_of_noMixin he h0]; exact r2'
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · left; left
      have hp' : sharedReads m' a.ctx a.desc p := hp
      rw [sharedReads_frame he.1.1 he.1.2 hsh] at hp'; exact hp'
    · left; right; left; exact hp
    · right; exact hp
    · left; right; right
      have hN : (ProgressiveCall.prArgs a r).node = a.node := rfl
      have hS' : (ProgressiveCall.prArgs a r).slot = a.slot := rfl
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

/-! ### `ssz_active_fields_word` -/

/-- The arguments of the call of `ssz_active_fields_word`: the node address `level.a`, the word at `x`. -/
def afArgs (m : Memory) (a : RArgs) (x : Nat) : Ssz.Contract.ActiveFieldsWord.Args :=
  ⟨a.ctx, (Ssz.Contract.LevelRoot.L m a).a, x, a.desc⟩

/-- The call memory of `ssz_active_fields_word`: the buffer `x` for the word is on the stack, apart
from the `Ctx` and the descriptor. -/
structure ActiveSetup (m m' : Memory) (a : RArgs) (x : Nat) : Prop where
  agree : AgreeOn (fun p => Ssz.Contract.LevelRoot.readable m a p ∧ ¬Ssz.Contract.LevelRoot.writable m a p) m m'
  work : SameBytes m m' a.work 8
  xRoot : RootBuffer x
  xCtx : Apart x 32 a.ctx 64
  xDesc : Apart x 32 a.desc (descriptorAt m a.desc).size

/-- A node of the descriptor, read at another memory with the same descriptor. -/
theorem nodeAt_of_descSame {D D' : Descriptor} (h : DescSame D D') {j : Nat} {n : TypeNode}
    (hn : D.node? j = some n) : nodeAt D'.mem (D.nodeAddr j) = n := by
  have h1 := h.node j
  rw [hn] at h1
  unfold Descriptor.node? at h1
  split at h1
  · have h2 := Option.some.inj h1
    rw [← h2]
    simp only [Descriptor.nodeAddr, h.base, h.nodesOffset]
  · cases h1

/-- The entry of `ssz_active_fields_word` reads only the `Ctx`, the `sha` header, the zero roots and the
descriptor, so it holds at every memory that agrees with `m` on them. -/
theorem activeEntry_agree {m m' : Memory} {a' : Ssz.Contract.ActiveFieldsWord.Args}
    (he : Ssz.Contract.ActiveFieldsWord.entry m a') (hag : L0Agree m m' a'.ctx a'.desc) :
    Ssz.Contract.ActiveFieldsWord.entry m' a' := by
  obtain ⟨hx, ⟨j, hj, ha⟩, hk, hc, hr, h1, h2⟩ := he
  have hS := descSame_of_agree hx.1 hag.desc
  have hj' : j < (descriptorAt m a'.desc).nodesCount := hj
  have hn : (descriptorAt m a'.desc).node? j = some (nodeAt m ((descriptorAt m a'.desc).nodeAddr j)) := by
    unfold Descriptor.node?; exact if_pos hj'
  have hnn : nodeAt m' a'.node = nodeAt m a'.node := by
    rw [ha]; exact nodeAt_of_descSame hS hn
  refine ⟨context_agree hx hag, ⟨j, by show j < (descriptorAt m' a'.desc).nodesCount; rw [hS.nodesCount]; exact hj',
    by show a'.node = (descriptorAt m' a'.desc).nodeAddr j; rw [ha, nodeAddr_same hS]; rfl⟩, ?_, ?_, hr, h1, ?_⟩
  · show (nodeAt m' a'.node).kind = kindContainer
    rw [hnn]; exact hk
  · show (nodeAt m' a'.node).chunks = chunksSpine
    rw [hnn]; exact hc
  · show Apart a'.out 32 a'.desc (descriptorAt m' a'.desc).size
    rw [hS.size]; exact h2

section
variable {m m' : Memory} {a : RArgs} {x : Nat}

/-- The call of `ssz_active_fields_word` on a level of mixin 2: (a) its entry at `m'`; (b) its result
puts the word of `mixWordOf` at `x`; (c) its readable bytes are the caller's; (d) its writable bytes
are the buffer `x`. -/
theorem activeFields_call (he : Ssz.Contract.LevelRoot.entry m a) (hs : ActiveSetup m m' a x)
    (hm2 : (Ssz.Contract.LevelRoot.L m a).mixin = 2) :
    Ssz.Contract.ActiveFieldsWord.entry m' (afArgs m a x) ∧
    (∀ st m'', Ssz.Contract.ActiveFieldsWord.result m' (afArgs m a x) st m'' →
      st = Status.OK ∧
      rootAt m'' x = mixWordOf (Ssz.Contract.LevelRoot.D m a) (Ssz.Contract.LevelRoot.L m a)) ∧
    (∀ p, Ssz.Contract.ActiveFieldsWord.readable m' (afArgs m a x) p → Ssz.Contract.LevelRoot.readable m a p) ∧
    (∀ p, Ssz.Contract.ActiveFieldsWord.writable m' (afArgs m a x) p → Within x 32 p) := by
  obtain ⟨hag, -⟩ := kept_agree he (fun p hr hw => hs.agree p ⟨hr, hw⟩)
  have hS := descSame_of_agree he.1.1 hag.desc
  have hentry := activeEntry_agree
    (ProgressiveCall.activeFieldsEntry he hm2 hs.xRoot hs.xCtx hs.xDesc) (m' := m') hag
  obtain ⟨j, n, hn, ha, -⟩ := ProgressiveCall.levelOf_mixin_two he.2.1 hm2
  refine ⟨hentry, ?_, ?_, fun p hp => hp⟩
  · intro st m'' hr
    obtain ⟨r1, r2⟩ := hr
    refine ⟨r1, ?_⟩
    have r2' : rootAt m'' x = activeWordOf ((descriptorAt m' a.desc).positionsOf
        (nodeAt m' (Ssz.Contract.LevelRoot.L m a).a)) := r2
    have hnode : nodeAt m' (Ssz.Contract.LevelRoot.L m a).a = n := by
      rw [ha]; exact nodeAt_of_descSame hS hn
    have hpos : (descriptorAt m' a.desc).positionsOf n = (descriptorAt m a.desc).positionsOf n := by
      unfold Descriptor.positionsOf; rw [fieldsOf_same hS n]
    rw [hnode, hpos] at r2'
    rw [r2']
    unfold mixWordOf
    have hne : ¬ (Ssz.Contract.LevelRoot.L m a).mixin = 1 := by omega
    rw [if_neg hne, ha, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
    have hn' : (Ssz.Contract.LevelRoot.D m a).node? j = some n := hn
    rw [hn']
    rfl
  · intro p hp
    rcases hp with hp | hp
    · have hp' : Within (a.ctx + 8) 8 p := hp
      exact Or.inl (Or.inr (Or.inl (within_mono (by omega) (by omega) hp')))
    · have hp' : Within a.desc (descriptorAt m' a.desc).size p := hp
      rw [hS.size] at hp'
      exact Or.inl (Or.inl hp')

end

end Ssz.Proofs.Reference.CallSite.LevelRootCall
