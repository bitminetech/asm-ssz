import SszProofs.Reference.CallSiteShared
import SszProofs.Reference.SubtreeContract
import SszProofs.Reference.ChildShape

/-!
Call-site lemmas, part 3b: `ssz_subtree_root` → `ssz_level_leaf` (the frontier loop).

At leaf `k` (label 20) the call is `ssz_level_leaf(ctx, level, x, leafWork, h)` with
`x` the stack word that holds `lo + k`, `h` = `subtreeNodeAt work depth` and the leaf work
`subtreeLeafWorkAt work depth`, as `SubtreeRoot.subtree_work` places them. `LeafSetup`
states the call memory `m'` as a loop invariant knows it: every byte the caller reads and
may not write is as at entry (`keep`: the earlier leaves and hash calls write only `out`,
`work`, the walk fields of `level`, the `sha` input bytes and the stack), the level a level
of its value (its walk fields moved by the earlier leaves), the index word, and, for a level
that is not packed, the leaf work's size field. `kept_agree` turns `keep` into the
agreement the leaf entry needs (`L0Agree` and the value's bytes), from the entry's apartness
conjuncts; the value and the descriptor apart from the `sha` ByteList (contract gap C) make
it hold after a hash call.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame

/-- A level whose first 64 bytes are kept and whose walk fields hold `w1`, `w2`. -/
theorem levelAt_walk {m' m'' : Memory} {lv w1 w2 : Nat} (h64 : SameBytes m' m'' lv 64)
    (h1 : HoldsU64 m'' (lv + 64) w1) (h2 : HoldsU64 m'' (lv + 72) w2) :
    levelAt m'' lv = { levelAt m' lv with walkI := w1, walkV := w2 } := by
  have h0 : u64At m'' lv = u64At m' lv := u64At_same (sb_sub h64 (Nat.le_refl lv) (by omega))
  unfold levelAt
  rw [h0, u64_in h64 8 (by omega), u64_in h64 16 (by omega), u64_in h64 24 (by omega), u64_in h64 32 (by omega),
    u64_in h64 40 (by omega), u64_in h64 48 (by omega), u64_in h64 56 (by omega), h1.2, h2.2]

theorem subtreeLeaves_lt {count lo depth k : Nat} (hk : k < subtreeLeaves count lo depth) : lo + k < count := by
  unfold subtreeLeaves at hk; split at hk <;> omega

end Ssz.Proofs.Reference.CallSite

namespace Ssz.Proofs.Reference.CallSite.SubtreeCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

abbrev SArgs := Ssz.Contract.SubtreeRoot.Args
local notation "SD" => Ssz.Contract.SubtreeRoot.D
local notation "SL" => Ssz.Contract.SubtreeRoot.L
local notation "slo" => Ssz.Contract.SubtreeRoot.lo
local notation "sdp" => Ssz.Contract.SubtreeRoot.depth

/-- The arguments of the leaf call, with the index word at `x`. -/
def leafArgs (m : Memory) (a : SArgs) (x : Nat) : Ssz.Contract.LevelLeaf.Args :=
  ⟨a.ctx, a.level, x, subtreeLeafWorkAt a.work (sdp m a), subtreeNodeAt a.work (sdp m a), a.desc, a.node, a.slot⟩

/-- Every byte the caller reads and may not write is as at entry. -/
def Kept (m m' : Memory) (a : SArgs) : Prop :=
  ∀ p, Ssz.Contract.SubtreeRoot.readable m a p → ¬Ssz.Contract.SubtreeRoot.writable m a p → m' p = m p

/-- `Kept` gives the shared reads (`L0Agree`) and the value's bytes. -/
theorem kept_agree {m m' : Memory} {a : SArgs} (he : Ssz.Contract.SubtreeRoot.entry m a) (hk : Kept m m' a) :
    L0Agree m m' a.ctx a.desc ∧ AgreeOn (slotSpan (SD m a) m a.node a.slot) m m' := by
  obtain ⟨hx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s16, s17, s18, v19, v20, v21, e1, _, e3, _, c1, c2, _⟩ := he
  exact ⟨l0agree_of_kept hx (fun p hp hw => hk p (Or.inl hp) hw) s17 s16 s18 e1 e3 c1,
    span_of_kept (fun p hp hw => hk p (Or.inr (Or.inr (Or.inr hp))) hw) v20 v19 v21 c2⟩

/-- The call memory of leaf `k`. -/
structure LeafSetup (m m' : Memory) (a : SArgs) (x k : Nat) : Prop where
  keep : Kept m m' a
  walk : WalkOf m (valueLevel (SD m a) m a.node a.slot) (levelAt m' a.level)
  x8 : x % 8 = 0
  xFits : Fits x 8
  xWork : Apart x 8 a.work (workSize m a.work)
  idx : HoldsU64 m' x (slo m a + k)
  hk : k < subtreeLeaves (SL m a).count (slo m a) (sdp m a)
  lwSize : (SL m a).mode ≠ modePacked →
    HoldsU64 m' (subtreeLeafWorkAt a.work (sdp m a)) (subtreeLeafWorkSize (workSize m a.work) a.work (sdp m a))

section
variable {m m' : Memory} {a : SArgs} {x k : Nat}

/-- The call of `ssz_level_leaf` at leaf `k`: (a) its entry at `m'`; (b) its result puts
leaf `lo + k` of the level at `m` into `h`, and keeps the level a level of its value;
(c) its readable bytes are the caller's and the index word, its writable bytes the caller's. -/
theorem levelLeaf_call (he : Ssz.Contract.SubtreeRoot.entry m a) (hs : LeafSetup m m' a x k) :
    Ssz.Contract.LevelLeaf.entry m' (leafArgs m a x) ∧
    (∀ st m'', Ssz.Contract.LevelLeaf.result m' (leafArgs m a x) st m'' →
      st = Status.OK ∧
      rootAt m'' (subtreeNodeAt a.work (sdp m a)) = leafRoot (SD m a) m (valueFuel (SD m a)) (SL m a) (slo m a + k) ∧
      (SameBytes m' m'' a.level 64 → WalkOf m (valueLevel (SD m a) m a.node a.slot) (levelAt m'' a.level)) ∧
      ((SL m a).mode ≠ modePacked → workSize m'' (subtreeLeafWorkAt a.work (sdp m a)) =
        workSize m' (subtreeLeafWorkAt a.work (sdp m a)))) ∧
    (∀ p, Ssz.Contract.LevelLeaf.readable m' (leafArgs m a x) p → Ssz.Contract.SubtreeRoot.readable m a p ∨ Within x 8 p) ∧
    (∀ p, Ssz.Contract.LevelLeaf.writable m' (leafArgs m a x) p → Ssz.Contract.SubtreeRoot.writable m a p) := by
  obtain ⟨hag, hspan⟩ := kept_agree he hs.keep
  obtain ⟨_, hwalk, hx8, hxF, hxW, hidx0, hkk, hlwS⟩ := hs
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := SubtreeContract.SubtreeRoot.subtree_work m a he
  obtain ⟨hx, hL, h1, h2, _, _, _, _, ⟨hw8, _, hwF⟩, _, h9, h10, _, _, _, h14, _, h16, h17, _, h19,
    e1, e2, e3, e4, c1, c2, hW⟩ := id he
  have hA : SlotAgree m m' a.desc a.node a.slot := ⟨hx.1, hL.1, hag.desc, hspan⟩
  obtain ⟨f1, f2, f3, f4⟩ := merkleExtra_agree hx hag (j := a.node) ⟨e1, e2, e3, e4⟩ (Nat.le_refl _)
  obtain ⟨g1, g2⟩ := shaApart_agree hx hag hA ⟨c1, c2⟩
  have hS := hA.same
  -- The level at the call and its facts.
  have hLm : LevelOf (descriptorAt m a.desc) m a.node a.slot (levelAt m' a.level) := ⟨hL.1, hwalk⟩
  have hsh1 := levelOf_shape hLm
  have hsh2 := levelOf_shape hL
  have hcount : (levelAt m' a.level).count = (SL m a).count := by rw [hsh1.2.1, hsh2.2.1]; rfl
  have hmode : (levelAt m' a.level).mode = (SL m a).mode := by rw [hsh1.1, hsh2.1]; rfl
  have hk' : slo m a + k < (levelAt m' a.level).count := by rw [hcount]; exact subtreeLeaves_lt hkk
  -- Names for the call's buffers.
  generalize hdp : sdp m a = dp at *
  generalize hsz : workSize m a.work = sz at *
  generalize hhN : subtreeNodeAt a.work dp = hN at *
  generalize hlw : subtreeLeafWorkAt a.work dp = lw at *
  generalize hlws : subtreeLeafWorkSize sz a.work dp = lws at *
  unfold subtreeOwnBytes at w1 w2
  have hWF : a.work + sz ≤ 2 ^ 64 := hwF
  have hidx : Ssz.Contract.LevelLeaf.idx m' (leafArgs m a x) = slo m a + k := by
    show u64At m' x = _; exact hidx0.2
  have hLL : Ssz.Contract.LevelLeaf.L m' (leafArgs m a x) = levelAt m' a.level := rfl
  have hDL : Ssz.Contract.LevelLeaf.D m' (leafArgs m a x) = descriptorAt m' a.desc := rfl
  have hlwA : (leafArgs m a x).work = lw := by rw [← hlw, ← hdp]; rfl
  have hoA : (leafArgs m a x).out = hN := by rw [← hhN, ← hdp]; rfl
  have hAS := apartFromShared_agree hx hag
  have hAV := hA.apart
  have hoW : a.work ≤ hN ∧ hN + 32 ≤ a.work + sz := by omega
  have hlW : a.work ≤ lw ∧ lw + lws ≤ a.work + sz := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have fc : (leafArgs m a x).ctx = a.ctx := rfl
    have fl : (leafArgs m a x).level = a.level := rfl
    have fi : (leafArgs m a x).index = x := rfl
    have fd : (leafArgs m a x).desc = a.desc := rfl
    have fn : (leafArgs m a x).node = a.node := rfl
    have fs : (leafArgs m a x).slot = a.slot := rfl
    unfold Ssz.Contract.LevelLeaf.entry
    rw [hidx, hLL, hDL, fc, fl, fi, fd, fn, fs, hlwA, hoA]
    refine ⟨context_agree hx hag, levelOf_frame hA hLm, h1, h2, hx8, hxF, hk', ?_, ?_, ?_, ?_, ?_,
      (hAS _ _).mpr h16, ?_, (hAV _ _).mpr h19, f1, f2, f3, f4, g1, g2, ?_⟩
    · rw [hmode]
      intro hm
      have hws : workSize m' lw = lws := (hlwS hm).2
      have hcw := ChildShape.child_work m a.desc a.node a.slot _ _ hx.1 hLm (by rw [hmode]; exact hm) hk'
      rw [hws]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · show lw % 8 = 0 ∧ max 8 (leafWorkNeed (descriptorAt m' a.desc) a.node) ≤ workSize m' lw ∧
          lw + workSize m' lw ≤ 2 ^ 64
        rw [hws, leafWorkNeed_same hS]
        refine ⟨by omega, ?_, by omega⟩
        have : 8 ≤ leafWorkNeed (descriptorAt m a.desc) a.node := by omega
        have w7' : leafWorkNeed (descriptorAt m a.desc) a.node ≤ lws := w7
        exact max_le (by omega) w7'
      · unfold Apart; omega
      · exact apart_mono hlW.1 hlW.2 h10
      · exact apart_comm (apart_mono (Nat.le_refl x) (Nat.le_refl _) (apart_mono2 (Nat.le_refl x) (Nat.le_refl _)
          hlW.1 hlW.2 hxW))
      · exact (hAS _ _).mpr (apartFromShared_mono hlW.1 hlW.2 h14)
      · exact (hAV _ _).mpr (apartFromValue_mono hlW.1 hlW.2 h17)
    · exact ⟨by omega, by unfold Fits; omega⟩
    · exact apart_mono hoW.1 hoW.2 h10
    · exact apart_comm (apart_mono2 (Nat.le_refl x) (Nat.le_refl _) hoW.1 hoW.2 hxW)
    · exact (hAS _ _).mpr (apartFromShared_mono hoW.1 hoW.2 h14)
    · exact (hAV _ _).mpr (apartFromValue_mono hoW.1 hoW.2 h17)
    · rw [hmode]
      intro hm
      have hws : workSize m' lw = lws := (hlwS hm).2
      rw [hws]
      omega
  · intro st m'' hr
    unfold Ssz.Contract.LevelLeaf.result at hr
    rw [hLL, hDL, hidx, hoA] at hr
    obtain ⟨r1, r2, r3, r4, r5⟩ := hr
    have hwalk' : WalkOf m (valueLevel (descriptorAt m a.desc) m a.node a.slot) (levelAt m' a.level) := hwalk
    have hL2 : WalkOf m (valueLevel (descriptorAt m a.desc) m a.node a.slot) (levelAt m a.level) := hL.2
    rw [valueFuel_same hS, leafRoot_frame hA hLm _ (Nat.le_of_succ_le (valueFuel_ge _)) _ hk',
      SubtreeContract.leafRoot_walkOf _ m _ _ _ _ _ hwalk',
      ← SubtreeContract.leafRoot_walkOf _ m _ _ _ _ _ hL2] at r2
    refine ⟨r1, r2, fun h64 => ?_, fun hm => ?_⟩
    swap
    · have r5' := r5 (by rw [hmode]; exact hm)
      rw [hlwA] at r5'; exact r5'
    apply walkOf_after hLm hk'
    rw [levelAt_walk h64 r3 r4]
    by_cases hp : (levelAt m' a.level).mode = modePacked
    · simp only [hp, if_true]
    · simp only [hp, if_false]
      rw [childLevel_frame hA hLm hp hk']
  · intro p hp
    rcases hp with hp | hp | hp | hp
    · left; left
      have hp' : sharedReads m' a.ctx a.desc p := hp
      rw [sharedReads_agree hx hag] at hp'; exact hp'
    · left; right; left; exact hp
    · right; exact hp
    · left; right; right; right
      have hN' : (leafArgs m a x).node = a.node := rfl
      have hS' : (leafArgs m a x).slot = a.slot := rfl
      rw [hDL, hN', hS', hA.slotSame.span] at hp; exact hp
  · intro p hp
    rcases hp with hp | ⟨_, hp⟩ | hp | hp
    · rw [hoA] at hp
      have h' := within_mono hoW.1 hoW.2 hp
      rw [← hsz] at h'
      exact Or.inr (Or.inl h')
    · rw [hlwA] at hp
      have hws : workSize m' lw = lws := (hlwS (by rw [← hmode]; assumption)).2
      rw [hws] at hp
      have h' := within_mono hlW.1 hlW.2 hp
      rw [← hsz] at h'
      exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl hp))
    · have hp' : shaInput m' a.ctx p := hp
      rw [shaInput_agree hag] at hp'; exact Or.inr (Or.inr (Or.inr hp'))

end

end Ssz.Proofs.Reference.CallSite.SubtreeCall
