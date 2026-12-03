import SszProofs.X86_64.ssz_subtree_root.CallH3
import SszProofs.X86_64.ssz_level_leaf.Step

/-! The `call` of `ssz_level_leaf` at offset 0xf1 as a piece, from the callee's `EqualAt`
(contract `withBC`, bound `bL`) at every call memory `LeafSetup` allows
(`LeafOk`). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- What the joint induction gives for the `ssz_level_leaf` calls. -/
def LeafOk (m : Bytes) (a : Args) (N T : Nat) (bL sbL : Bytes → Ssz.Contract.LevelLeaf.Args → Nat) : Prop :=
  ∀ mc x k, LeafSetup m mc a x k →
    LocalCall.EqualAt (withBC Ssz.Contract.LevelLeaf.spec bL) .x86_64 sbL (Leaf.machineAt bL) mc (leafArgs m a x) ∧
    bL mc (leafArgs m a x) + 128 ≤ N ∧ sbL mc (leafArgs m a x) ≤ T

theorem calleeName_ll (link : Link) (valid : link.Valid) :
    calleeName link (link.base + BitVec.ofNat 64 level_leaf.offset) = "ssz_level_leaf" := by
  unfold calleeName
  have ne : link.base + BitVec.ofNat 64 level_leaf.offset ≠ link.sha := by
    intro c
    have t := valid.text
    have ap := valid.apart
    have := congrArg BitVec.toNat c
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 level_leaf.offset).toNat = 0x1570 from rfl] at this
    have ts : textSize = 0x2918 := rfl
    have is : Crypto.X86_64.image.size = 1200 := ssz_hash_pair.Witness.image_size
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [if_neg ne]
  have hf : (fun r : Routine => link.base + BitVec.ofNat 64 r.offset == link.base + BitVec.ofNat 64 level_leaf.offset) =
      (fun r : Routine => BitVec.ofNat 64 r.offset == BitVec.ofNat 64 level_leaf.offset) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => by have := congrArg (· - link.base) h; simpa using this, fun h => by rw [h]⟩
  rw [hf]
  decide +kernel

/-- The index word of the leaf call: frame slot 0x20. -/
abbrev xW (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 120 + 0x20

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- The work bytes below `h` (size word and frontier) are not written by a leaf call. -/
theorem slot_not_leafW {mc : Bytes} {x k : Nat} (hs : LeafSetup m mc a x k) (p : Val)
    (hp : a.work ≤ p.toNat ∧ p.toNat < hN m a) :
    ¬Ssz.Contract.LevelLeaf.writable mc (leafArgs m a x) p := by
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wl : Apart a.work (workSize m a.work) a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.1
  have wS : ApartFromShared m a.ctx a.desc a.work (workSize m a.work) := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, w3, _⟩ := wS
  unfold Apart levelSize at wl
  unfold Apart at w3
  have sh : shaInput mc a.ctx = shaInput m a.ctx := shaInput_agree (Ssz.Proofs.Reference.CallSite.SubtreeCall.kept_agree h.entry hs.keep).1
  intro w
  rcases w with w | ⟨_, w⟩ | w | w
  · have w' : Within (hN m a) 32 p := w
    unfold Within at w'; omega
  · have w' : Within (lw m a) (workSize mc (lw m a)) p := w
    unfold Within at w'; omega
  · have w' : walkBytes a.level p := w
    unfold walkBytes Within at w'; omega
  · have w' : shaInput mc a.ctx p := w
    rw [sh] at w'; unfold shaInput Within at w'; omega

end Setup

end Ssz.X86_64.ssz_subtree_root
