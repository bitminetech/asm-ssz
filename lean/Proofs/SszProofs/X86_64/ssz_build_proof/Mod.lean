import SszProofs.X86_64.ssz_build_proof.Slot

/-! The bytes the level loop and its calls may change (`ScrMod`): scratch from the `Level`
on (`scratch + 160`) and the stack below `SP`. A memory that agrees with an `Inv` memory
off `ScrMod` keeps `Inv` (`inv_frame`), the frame words, and the branch words. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

/-- Scratch from `scratch + 160` on, and the stack below `SP`. -/
def ScrMod (e : Env) (m : Bytes) (a : Args) (p : Val) : Prop :=
  Within (a.scratch + 160) (scratchSize m a.scratch - 160) p ∨ (stack e p ∧ p.toNat < (SP e).toNat)

/-- `M'` agrees with `M` off the bytes `X`. -/
def SameOff (X : Val → Prop) (M M' : Mem) : Prop := ∀ p, ¬X p → M'.read p = M.read p

theorem SameOff.word {X : Val → Prop} {M M' : Mem} (hs : SameOff X M M') (b : Val)
    (hb : ∀ j < 8, ¬X (b + BitVec.ofNat 64 j)) : M'.readSize .q b = M.readSize .q b :=
  load_congr _ _ _ (fun j hj => hs _ (hb j hj))

theorem SameOff.trans {X : Val → Prop} {M M' M'' : Mem} (h1 : SameOff X M M') (h2 : SameOff X M' M'') :
    SameOff X M M'' := fun p hp => (h2 p hp).trans (h1 p hp)

theorem SameOff.mono {X Y : Val → Prop} {M M' : Mem} (h : SameOff X M M') (hXY : ∀ p, X p → Y p) :
    SameOff Y M M' := fun p hp => h p (fun x => hp (hXY p x))

theorem SameOff.rfl' {X : Val → Prop} {M : Mem} : SameOff X M M := fun _ _ => rfl

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem scrMod_not_readable (hb : Big m a) (p : Val) (hp : readable m a p) : ¬ScrMod e m a p := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  intro hm
  rcases hm with cw | ⟨st, _⟩
  · have cw' : Within a.scratch (scratchSize m a.scratch) p := by unfold Within at cw ⊢; omega
    obtain ⟨_, _, _, ⟨_, b24, bF⟩, apBS, _, ⟨apD, apV⟩, _, apG, _⟩ := h.entry
    rcases hp with hp | hp | hp | hp | hp
    · unfold Apart at apD; unfold descriptorBytes Within at hp; unfold Within at cw'; omega
    · exact apV p hp cw'
    · unfold Apart at apG; unfold Within at hp cw'; omega
    · unfold Within at hp cw; omega
    · unfold Apart at apBS; unfold Fits at bF; unfold Within at hp cw'; omega
  · exact h.readable_not_stack hp st

theorem scrMod_not_ctx (hb : Big m a) (p : Val) (cb : CtxBytes a p) : ¬ScrMod e m a p := by
  intro hm
  rcases hm with cw | ⟨st, _⟩
  · rcases cb with cb | cb <;> (unfold Within at cb cw; omega)
  · exact h.writable_not_stack (h.ctx_writable hb p cb) st

/-- A frame byte at or above `SP` is not in `ScrMod`. -/
theorem scrMod_frame (k j : Nat) (hk : k + 8 ≤ 200) (hj : j < 8) :
    ¬ScrMod e m a (SP e + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
  have r := h.room
  have sp := h.sp_toNat
  have st := h.stk k j hk hj
  rw [h.sp_add k (by omega), nv_add, toNat_ofNat_lt (by omega)] at st ⊢
  intro hm
  rcases hm with cw | ⟨_, lt⟩
  · have w : writable m a (nv ((e.cpu.regs.get .rsp).toNat - 200 + k + j)) := by
      right; show Within a.scratch (scratchSize m a.scratch) _
      unfold Within at cw ⊢; omega
    exact h.writable_not_stack w st
  · rw [toNat_ofNat_lt (by omega)] at lt; omega

/-- A branch byte is not in `ScrMod`. -/
theorem scrMod_branch (x : Nat) (lo : a.branch ≤ x) (hi : x < a.branch + branchSize m a.branch) :
    ¬ScrMod e m a (nv x) := by
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, apBS, _⟩ := h.entry
  unfold Fits at bF
  have w : writable m a (nv x) := Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
  intro hm
  rcases hm with cw | ⟨st, _⟩
  · unfold Apart at apBS; unfold Within at cw; rw [toNat_ofNat_lt (by omega)] at cw; omega
  · exact h.writable_not_stack w st

theorem branch_same {M M' : Mem} (hs : SameOff (ScrMod e m a) M M') (x : Nat) (lo : a.branch ≤ x)
    (hi : x + 8 ≤ a.branch + branchSize m a.branch) : M'.readSize .q (nv x) = M.readSize .q (nv x) := by
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  exact hs.word _ (fun j hj => by rw [← BitVec.ofNat_add]; exact h.scrMod_branch _ (by omega) (by omega))

theorem frame_word {M M' : Mem} (hs : SameOff (ScrMod e m a) M M') (k : Nat) (hk : k + 8 ≤ 200) :
    M'.readSize .q (SP e + BitVec.ofNat 64 k) = M.readSize .q (SP e + BitVec.ofNat 64 k) :=
  hs.word _ (fun j hj => h.scrMod_frame k j hk hj)

/-- `Inv` holds at every memory that agrees off `ScrMod`. -/
theorem inv_frame (hb : Big m a) {M M' : Mem} (inv : Inv e m a M) (hs : SameOff (ScrMod e m a) M M') :
    Inv e m a M' := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have r := h.room
  obtain ⟨sv, sb, ss, sr⟩ := inv.slots
  refine ⟨fun p ns nw => ?_, fun p lo hi => ?_, ⟨?_, ?_, ?_, ?_⟩,
    inv.ctx.transfer (by omega) (fun p cb => hs p (h.scrMod_not_ctx hb p cb)),
    fun p hp => by rw [hs p (h.scrMod_not_readable hb p hp)]; exact inv.rd p hp⟩
  · have : ¬ScrMod e m a p := by
      rintro (cw | ⟨st, _⟩)
      · exact nw (by right; show Within a.scratch (scratchSize m a.scratch) p; unfold Within at cw ⊢; omega)
      · exact ns st
    rw [hs p this]; exact inv.keep p ns nw
  · have : ¬ScrMod e m a p := by
      have sp := h.sp_toNat
      rintro (cw | ⟨st, lt⟩)
      · have w : writable m a p := by
          right; show Within a.scratch (scratchSize m a.scratch) p
          unfold Within at cw ⊢; omega
        exact h.writable_not_stack w (h.stack_frame p (by omega) hi)
      · rw [sp] at lt; omega
    rw [hs p this]; exact inv.saved p lo hi
  · rw [show (0x60 : Val) = BitVec.ofNat 64 96 from rfl, h.frame_word hs 96 (by omega)]; exact sv
  · rw [show (0x68 : Val) = BitVec.ofNat 64 104 from rfl, h.frame_word hs 104 (by omega)]; exact sb
  · rw [show (0x70 : Val) = BitVec.ofNat 64 112 from rfl, h.frame_word hs 112 (by omega)]; exact ss
  · rw [show (0x78 : Val) = BitVec.ofNat 64 120 from rfl, h.frame_word hs 120 (by omega)]; exact sr

end Setup

end Ssz.X86_64.ssz_build_proof
