import SszProofs.X86_64.ssz_build_proof.MixBlocks

/-! The bytes a call of `ssz_subtree_root` or a node store may change besides `ScrMod`: the
branch node at `o` and the `sha` input bytes `[scratch + 32, scratch + 96)`. `Inv` and the
frame words hold across them (`inv_mix`, `sub_word`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

/-- `ScrMod`, the branch node at `o` and the `sha` input bytes. -/
def SubMod (e : Env) (m : Bytes) (a : Args) (o : Nat) (p : Val) : Prop :=
  ScrMod e m a p ∨ Within o 32 p ∨ Within (a.scratch + 32) 64 p

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The `sha` input bytes are writable, not readable, not `Ctx`, not stack. -/
theorem sha_data (hb : Big m a) (p : Val) (hp : Within (a.scratch + 32) 64 p) :
    writable m a p ∧ ¬readable m a p ∧ ¬CtxBytes a p ∧ ¬stack e p := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have cw' : Within a.scratch (scratchSize m a.scratch) p := by unfold Within at hp ⊢; omega
  have w : writable m a p := Or.inr cw'
  refine ⟨w, fun rd => ?_, fun cb => ?_, h.writable_not_stack w⟩
  · obtain ⟨_, _, _, ⟨_, b24, bF⟩, apBS, _, ⟨apD, apV⟩, _, apG, _⟩ := h.entry
    rcases rd with q | q | q | q | q
    · unfold Apart at apD; unfold descriptorBytes Within at q; unfold Within at cw'; omega
    · exact apV p q cw'
    · unfold Apart at apG; unfold Within at q cw'; omega
    · unfold Within at q hp; omega
    · unfold Apart at apBS; unfold Fits at bF; unfold Within at q cw'; omega
  · rcases cb with cb | cb <;> (unfold Within at cb hp; omega)

/-- A branch node `[o, o + 32)` after the header is writable, not readable, not `Ctx`, not stack. -/
theorem node_data (hb : Big m a) (o : Nat) (lo : a.branch + 24 ≤ o) (hi : o + 32 ≤ a.branch + branchSize m a.branch)
    (p : Val) (hp : Within o 32 p) : writable m a p ∧ ¬readable m a p ∧ ¬CtxBytes a p ∧ ¬stack e p :=
  h.branch_data hb p (by unfold Within at hp ⊢; omega)

/-- `Inv` holds at every memory that agrees off `ScrMod` and bytes like `sha_data`. -/
theorem inv_mix (hb : Big m a) {Y : Val → Prop}
    (hY : ∀ p, Y p → writable m a p ∧ ¬readable m a p ∧ ¬CtxBytes a p ∧ ¬stack e p)
    {M M' : Mem} (inv : Inv e m a M) (hs : SameOff (fun p => ScrMod e m a p ∨ Y p) M M') : Inv e m a M' := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have r := h.room
  obtain ⟨sv, sb, ss, sr⟩ := inv.slots
  have fw (k : Nat) (hk : k + 8 ≤ 200) :
      M'.readSize .q (SP e + BitVec.ofNat 64 k) = M.readSize .q (SP e + BitVec.ofNat 64 k) :=
    hs.word _ (fun j hj q => q.elim (h.scrMod_frame k j hk hj) (fun y => (hY _ y).2.2.2 (h.stk k j hk hj)))
  refine ⟨fun p ns nw => ?_, fun p lo hi => ?_, ⟨?_, ?_, ?_, ?_⟩,
    inv.ctx.transfer (by omega) (fun p cb => hs p (fun q => q.elim (h.scrMod_not_ctx hb p cb)
      (fun y => (hY p y).2.2.1 cb))),
    fun p hp => by
      rw [hs p (fun q => q.elim (h.scrMod_not_readable hb p hp) (fun y => (hY p y).2.1 hp))]; exact inv.rd p hp⟩
  · have : ¬ScrMod e m a p := by
      rintro (cw | ⟨st, _⟩)
      · exact nw (by right; show Within a.scratch (scratchSize m a.scratch) p; unfold Within at cw ⊢; omega)
      · exact ns st
    rw [hs p (fun q => q.elim this (fun y => nw (hY p y).1))]; exact inv.keep p ns nw
  · have st' := h.stack_frame p (by omega) hi
    have : ¬ScrMod e m a p := by
      have sp := h.sp_toNat
      rintro (cw | ⟨st, lt⟩)
      · have w : writable m a p := by
          right; show Within a.scratch (scratchSize m a.scratch) p
          unfold Within at cw ⊢; omega
        exact h.writable_not_stack w st'
      · rw [sp] at lt; omega
    rw [hs p (fun q => q.elim this (fun y => (hY p y).2.2.2 st'))]; exact inv.saved p lo hi
  · rw [show (0x60 : Val) = BitVec.ofNat 64 96 from rfl, fw 96 (by omega)]; exact sv
  · rw [show (0x68 : Val) = BitVec.ofNat 64 104 from rfl, fw 104 (by omega)]; exact sb
  · rw [show (0x70 : Val) = BitVec.ofNat 64 112 from rfl, fw 112 (by omega)]; exact ss
  · rw [show (0x78 : Val) = BitVec.ofNat 64 120 from rfl, fw 120 (by omega)]; exact sr

/-- The `SubMod` bytes are `ScrMod` or data bytes. -/
theorem subMod_data (hb : Big m a) (o : Nat) (lo : a.branch + 24 ≤ o)
    (hi : o + 32 ≤ a.branch + branchSize m a.branch) (p : Val) (hp : Within o 32 p ∨ Within (a.scratch + 32) 64 p) :
    writable m a p ∧ ¬readable m a p ∧ ¬CtxBytes a p ∧ ¬stack e p :=
  hp.elim (h.node_data hb o lo hi p) (h.sha_data hb p)

theorem inv_sub (hb : Big m a) (o : Nat) (lo : a.branch + 24 ≤ o) (hi : o + 32 ≤ a.branch + branchSize m a.branch)
    {M M' : Mem} (inv : Inv e m a M) (hs : SameOff (SubMod e m a o) M M') : Inv e m a M' :=
  h.inv_mix hb (Y := fun p => Within o 32 p ∨ Within (a.scratch + 32) 64 p) (h.subMod_data hb o lo hi) inv
    (fun p hp => hs p (fun q => hp (by
      rcases q with q | q | q
      · exact Or.inl q
      · exact Or.inr (Or.inl q)
      · exact Or.inr (Or.inr q))))

/-- A frame word is not in `SubMod`. -/
theorem sub_word (hb : Big m a) (o : Nat) (lo : a.branch + 24 ≤ o) (hi : o + 32 ≤ a.branch + branchSize m a.branch)
    {M M' : Mem} (hs : SameOff (SubMod e m a o) M M') (k : Nat) (hk : k + 8 ≤ 200) :
    M'.readSize .q (SP e + BitVec.ofNat 64 k) = M.readSize .q (SP e + BitVec.ofNat 64 k) :=
  hs.word _ (fun j hj q => by
    rcases q with q | q | q
    · exact h.scrMod_frame k j hk hj q
    · exact (h.node_data hb o lo hi _ q).2.2.2 (h.stk k j hk hj)
    · exact (h.sha_data hb _ q).2.2.2 (h.stk k j hk hj))

end Setup

end Ssz.X86_64.ssz_build_proof
