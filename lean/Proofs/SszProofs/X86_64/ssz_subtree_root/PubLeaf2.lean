import SszProofs.X86_64.ssz_subtree_root.PubLeaf

/-! One `ssz_level_leaf` call of the leaf loop in the two runs (`leaf_two`): the induction
hypothesis (`QP n`) at the call memory gives the same callee observations (`call_same`,
agreement `rdL_agree`); after the call the first 80 bytes of `level` are again equal in the two
runs: bytes 0..64 are not leaf-writable and keep their values, the walk fields 64..80 hold the
same reference words (`leaf_result_frameN`). `leafOk_of` is `MerkleRec.sub_case`'s callee part. -/
namespace Ssz.X86_64.MerkleRec
open X86 Ssz.X86_64 Machine Ssz.Contract Ssz.Contract.L0 Ssz.Layout Ssz.Reference
  Ssz.Proofs.Reference.CallSite.MeasureP Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds Ssz.Proofs.Reference.CallSite.SubtreeCall

/-- The leaf callee facts of `ssz_subtree_root` at measure `n` (as in `sub_case`). -/
theorem leafOk_of (J : ∀ n, Joint n) (n : Nat) (m : Bytes) (a : SubtreeRoot.Args) (ent : SubtreeRoot.entry m a)
    (hμ : measure4 (SubtreeRoot.D m a) a.node .subtree < n + 1) :
    ssz_subtree_root.LeafOk m a (bSub m a) (leafStepsP cst K (subLv m a)) bLeaf stLeaf ∧
    ∀ mc x k, LeafSetup m mc a x k →
      measure4 (LevelLeaf.D mc (leafArgs m a x)) (leafArgs m a x).node .leaf < n ∧
      bLeaf mc (leafArgs m a x) = tL (subLv m a) := by
  obtain ⟨hl1, _⟩ := sub_stackT ent
  have hl : 1 ≤ subLv m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  have key : ∀ mc x k, LeafSetup m mc a x k → LevelLeaf.entry mc (leafArgs m a x) ∧
      measure4 (LevelLeaf.D mc (leafArgs m a x)) (leafArgs m a x).node .leaf < n ∧
      leafLv mc (leafArgs m a x) = subLv m a := by
    intro mc x k hs
    obtain ⟨entL, _⟩ := levelLeaf_call ent hs
    have hag := (kept_agree ent hs.keep).1
    have hD := Ssz.Proofs.Reference.Frame.descSame_of_agree hv hag.desc
    have lvc : leafLv mc (leafArgs m a x) = subLv m a := levelsOf_same hD _
    have mu : measure4 (LevelLeaf.D mc (leafArgs m a x)) (leafArgs m a x).node .leaf < n := by
      have e1 := measure4_same hD a.node .leaf
      have : measure4 (descriptorAt m a.desc) a.node .subtree < n + 1 := hμ
      exact e1.trans_lt (Nat.lt_of_lt_of_le (measure4_sub_leaf _ _) (by omega))
    exact ⟨entL, mu, lvc⟩
  refine ⟨fun mc x k hs => ?_, fun mc x k hs => ?_⟩
  · obtain ⟨entL, mu, lvc⟩ := key mc x k hs
    have stk : bLeaf mc (leafArgs m a x) + 128 ≤ bSub m a := by
      show tL (leafLv mc (leafArgs m a x)) + 128 ≤ tS (subLv m a)
      rw [lvc]
      have := stackT_sub_leaf hl
      omega
    have stp : stLeaf mc (leafArgs m a x) ≤ leafStepsP cst K (subLv m a) := by
      show leafStepsP cst K (leafLv mc (leafArgs m a x)) ≤ _
      rw [lvc]
    exact ⟨(J n).1 mc _ entL mu, stk, stp⟩
  · obtain ⟨_, mu, lvc⟩ := key mc x k hs
    exact ⟨mu, by show tL (leafLv mc (leafArgs m a x)) = _; rw [lvc]⟩

/-- Equal 8-byte words have equal bytes. -/
theorem byte_of_u64eq {M M' : Bytes} {A : Nat} (h : u64At M A = u64At M' A) (i : Nat) (hi : i < 8) :
    M (addr (A + i)) = M' (addr (A + i)) := by
  have e1 := Ssz.Proofs.Reference.MerklePacked.readLE_byte M 8 A i hi
  have e2 := Ssz.Proofs.Reference.MerklePacked.readLE_byte M' 8 A i hi
  unfold u64At at h
  rw [h, e2] at e1
  exact BitVec.eq_of_toNat_eq e1.symm

end Ssz.X86_64.MerkleRec

namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

variable {a : Args}

namespace Setup
variable {e : Env} {m : Bytes} {N : Nat} (h : Setup e m a N)
include h

/-- The first 64 bytes of `level` are not leaf-writable (the `lvl64` block of `leaf_call`). -/
theorem level_not_leafW {mc : Bytes} {x k : Nat} (hs : LeafSetup m mc a x k) (i : Nat) (hi : i < 64) :
    ¬Ssz.Contract.LevelLeaf.writable mc (leafArgs m a x) (addr (a.level + i)) := by
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  have lf := h.levelFits
  have wl : Apart a.work (workSize m a.work) a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.1
  have lS : ApartFromShared m a.ctx a.desc a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sh : shaInput mc a.ctx = shaInput m a.ctx := shaInput_agree (kept_agree h.entry hs.keep).1
  have modeEq : (Ssz.Contract.LevelLeaf.L mc (leafArgs m a x)).mode = (L m a).mode := by
    have q1 := (Ssz.Proofs.Reference.SubtreeContract.walkOf_same m _ _ hs.walk).1
    have q2 := (Ssz.Proofs.Reference.SubtreeContract.walkOf_same m _ _ h.entry.2.1.2).1
    show (levelAt mc a.level).mode = _
    rw [q1, q2]
  obtain ⟨_, _, l3, _⟩ := lS
  unfold Apart levelSize at wl
  unfold Apart levelSize at l3
  intro w
  rcases w with w | ⟨hm', w⟩ | w | w
  · have w' : Within (hN m a) 32 (addr (a.level + i)) := w
    unfold Within at w'; rw [toNat_ofNat_lt (by omega)] at w'; omega
  · have w' : Within (lw m a) (workSize mc (lw m a)) (addr (a.level + i)) := w
    have ws' : workSize mc (lw m a) = lws m a := (hs.lwSize (by rw [← modeEq]; exact hm')).2
    rw [ws'] at w'
    unfold Within at w'; rw [toNat_ofNat_lt (by omega)] at w'; omega
  · have w' : walkBytes a.level (addr (a.level + i)) := w
    unfold walkBytes Within at w'; rw [toNat_ofNat_lt (by omega)] at w'; omega
  · have w' : shaInput mc a.ctx (addr (a.level + i)) := w
    rw [sh] at w'; unfold shaInput Within at w'; rw [toNat_ofNat_lt (by omega)] at w'; omega

end Setup

end Ssz.X86_64.ssz_subtree_root
