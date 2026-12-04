import SszProofs.Reference.CallSiteBase
import SszProofs.Reference.FrameWalk
import SszProofs.Reference.HashTreeRootWalk
import SszProofs.Reference.ChildShape
import SszReference.Contract.ssz_build_proof

/-!
Call-site lemmas, part 5a: `ssz_build_proof` (asm/core/arm64/ssz.s), its setup, the level
state of a pass, and the call of `ssz_value_level`.

Both passes run the same calls (pass 0 makes no `ssz_subtree_root` call). Before each call
the function has written, in `scratch`, the `sha` ByteList and the `Ctx`, the levels and
works of the pass, in `branch` (pass 1) `offset`, `count` and nodes, and its stack. None
of these is a readable byte of the caller, so every call memory `m'` agrees with `m` on
`BuildProof.readable m a` (`Setup.agree`).

`LevelState m m' a lv w i s`: the level of the pass at `lv`, its work at `w = lv + 96`
(the first level at `scratch + 160`, then each child level at `work + 8`, its work at
`work + 104`), the work ending where `scratch` ends, the level a level of node `i` in slot
`s` of the caller's value, and the work holding what node `i` needs.
-/

set_option linter.constructorNameAsVariable false

namespace Ssz.Proofs.Reference.CallSite.BuildProofCall

open Crypto.Baseline Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite

abbrev BArgs := Ssz.Contract.BuildProof.Args

def ctxOf (a : BArgs) : Nat := a.scratch + scrCtx

/-- What every call memory `m'` of the function meets. -/
structure Setup (m m' : Memory) (a : BArgs) : Prop where
  agree : AgreeOn (Ssz.Contract.BuildProof.readable m a) m m'
  ctx : CtxFor m' (ctxOf a) a.type
  sha : ctxSha m' (ctxOf a) = a.scratch + scrSha
  zeroScratch : Apart (ctxZero m' (ctxOf a)) (65 * 32) a.scratch (scratchSize m a.scratch)
  zeroBranch : Apart (ctxZero m' (ctxOf a)) (65 * 32) a.branch (branchSize m a.branch)

/-- The level state of a pass at the call memory `m'`. -/
structure LevelState (m m' : Memory) (a : BArgs) (lv w i : Nat) (s : SlotRef) : Prop where
  lvLo : a.scratch + scrLevel ≤ lv
  wEq : w = lv + levelSize
  w8 : w % 8 = 0
  wEnd : w + workSize m' w = a.scratch + scratchSize m a.scratch
  need : workNeed (descriptorAt m a.type) i ≤ workSize m' w
  level : LevelOf (descriptorAt m a.type) m i s (levelAt m' lv)
  sub : ∀ p, slotSpan (descriptorAt m a.type) m i s p → valueBytes m a.type a.value p
  /-- The node has at most 12 levels (the root by `DescriptorValid`, each child fewer). -/
  lev : ((Builder.info (descriptorAt m a.type) (descriptorAt m a.type).fuel i).map (·.levels)).getD 0 ≤
    Builder.maxLevels

section
variable {m m' : Memory} {a : BArgs}

/-- The facts at `m` that the calls use. -/
structure Facts (m m' : Memory) (a : BArgs) : Prop where
  valid : DescriptorValid m a.type
  same : DescSame (descriptorAt m a.type) (descriptorAt m' a.type)
  descBytes : descriptorBytes m' a.type = descriptorBytes m a.type
  descAgree : AgreeOn (descriptorBytes m a.type) m m'
  valueAgree : AgreeOn (valueBytes m a.type a.value) m m'
  context : Context m' (ctxOf a) a.type

theorem facts (he : Ssz.Contract.BuildProof.entry m a) (hs : Setup m m' a) : Facts m m' a := by
  have hv := he.1.1
  have hda : AgreeOn (descriptorBytes m a.type) m m' := hs.agree.mono fun p hp => Or.inl hp
  exact ⟨hv, descSame_of_agree hv hda, descriptorBytes_frame hv hda, hda,
    hs.agree.mono fun p hp => Or.inr (Or.inl hp), ⟨descriptorValid_frame hv hda, hs.ctx⟩⟩

/-- The slot agreement of a slot inside the caller's value. -/
theorem slotAgree (he : Ssz.Contract.BuildProof.entry m a) (hs : Setup m m' a) {i : Nat} {s : SlotRef}
    (hv : SlotValid (descriptorAt m a.type) m i s)
    (hsub : ∀ p, slotSpan (descriptorAt m a.type) m i s p → valueBytes m a.type a.value p) :
    SlotAgree m m' a.type i s :=
  ⟨he.1.1, hv, (facts he hs).descAgree, (facts he hs).valueAgree.mono hsub⟩

/-- A byte range inside `scratch` at or after `scratch + 160` is apart from the shared reads
and from the value. -/
theorem scratch_apart (he : Ssz.Contract.BuildProof.entry m a) (hs : Setup m m' a) {i : Nat} {s : SlotRef}
    (hsub : ∀ p, slotSpan (descriptorAt m a.type) m i s p → valueBytes m a.type a.value p)
    (hsA : SlotAgree m m' a.type i s) (b n : Nat) (h1 : a.scratch + scrLevel ≤ b)
    (h2 : b + n ≤ a.scratch + scratchSize m a.scratch) :
    ApartFromShared m' (ctxOf a) a.type b n ∧ ApartFromValue (descriptorAt m' a.type) m' i s b n := by
  have F := facts he hs
  obtain ⟨_, _, _, _, _, _, hapS, _, _⟩ := he
  have hb : a.scratch ≤ b := by unfold scrLevel at h1; omega
  refine ⟨apartFromShared_mk ?_ ?_ ?_ ?_, ?_⟩
  · rw [F.same.size]; exact apart_mono hb h2 hapS.1
  · unfold ctxOf scrCtx Apart; unfold scrLevel at h1; omega
  · rw [hs.sha]; unfold scrSha Apart; unfold scrLevel at h1; omega
  · exact apart_mono hb h2 (apart_comm hs.zeroScratch)
  · unfold ApartFromValue
    rw [hsA.slotSame.span]
    intro p hp hw
    exact hapS.2 p (hsub p hp) (within_mono hb h2 hw)

/-- The scratch size once the size check passes. -/
theorem size_ge (he : Ssz.Contract.BuildProof.entry m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    a.scratch + 256 ≤ a.scratch + scratchSize m a.scratch ∧ a.scratch + scratchSize m a.scratch ≤ 2 ^ 64 ∧
      workNeed (descriptorAt m a.type) (descriptorAt m a.type).root ≤ scratchSize m a.scratch - 256 := by
  have h := HashTreeRootWalk.scratch_work m a.type a.scratch he.1.1 he.2.2.1.1 big
  have hf := he.2.2.1.2.2
  unfold scrWorkAt scrLevelAt scrWorkSize scrWork scrLevel at h
  unfold Fits at hf
  omega

/-- The shared reads at the call memory are the caller's readable or writable bytes, or the
zero roots. -/
theorem shared_in (he : Ssz.Contract.BuildProof.entry m a) (hs : Setup m m' a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) (p : Address)
    (hp : sharedReads m' (ctxOf a) a.type p) :
    Ssz.Contract.BuildProof.readable m a p ∨ Ssz.Contract.BuildProof.writable m a p ∨
      Within (ctxZero m' (ctxOf a)) (65 * 32) p := by
  have F := facts he hs
  have hz := size_ge he big
  rcases hp with hp | hp | hp | hp
  · left; left; rw [F.descBytes] at hp; exact hp
  · right; left; right
    unfold ctxOf scrCtx at hp
    exact within_mono (by omega) (by omega) hp
  · right; left; right
    rw [hs.sha] at hp
    unfold scrSha at hp
    exact within_mono (by omega) (by omega) hp
  · right; right; exact hp

end

end Ssz.Proofs.Reference.CallSite.BuildProofCall
