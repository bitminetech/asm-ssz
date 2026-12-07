import SszProofs.X86_64.ssz_decode_value.DecodePubHead
import SszProofs.Reference.CallSiteShared

/-! Measurement leaves the descriptor, relevant context words and payload unchanged across
all states that hold the cursor invariant. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite (afs_not notWithin_of_apart apart_comm within_mono)

/-- Public bytes shared by the decoder and each child. Child calls supply their own slot and
the current cursor. -/
def StableRead (m : Bytes) (a : Args) (p : Address) : Prop :=
  descriptorBytes m a.desc p ∨ Within a.ctx 32 p ∨ Within (pos m a) (endAddr m a - pos m a) p

theorem stable_read_same {m₁ m₂ : Bytes} {a : Args} (h : entry m₁ a) (A : InputsAgree m₁ m₂ a)
    (p : Address) : StableRead m₂ a p ↔ StableRead m₁ a p := by
  have d := descSame_of_agree h.1.1 A.descriptor
  have hd : descriptorBytes m₂ a.desc p ↔ descriptorBytes m₁ a.desc p := by
    change Within a.desc (descriptorAt m₂ a.desc).size p ↔ Within a.desc (descriptorAt m₁ a.desc).size p
    rw [d.size]
  unfold StableRead
  rw [hd, A.cursorPos, A.endAddr]

theorem stable_read_kept {e : Env} {m : Bytes} {a : Args} {u : Cpu} {st : DState}
    (h : Setup e m a) (w : writes m a = false) (c : CurAt e m a u st) (p : Address)
    (rd : StableRead m a p) : u.mem.read p = m p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, apartShared, _, apartPayload, _⟩ := h.entry
  have ka := afs_not apartShared
  apply c.keepM w p
  · apply h.readable_not_stack
    rcases rd with desc | ctx | enc
    · exact Or.inl (Or.inl desc)
    · exact Or.inl (Or.inr (Or.inl (within_mono (by omega) (by omega) ctx)))
    · exact Or.inr (Or.inr (Or.inr enc))
  · rcases rd with desc | ctx | enc
    · exact ka.1 p desc
    · exact ka.2.1 p (within_mono (by omega) (by omega) ctx)
    · rcases apartPayload with empty | sep
      · unfold Within at enc
        omega
      · exact notWithin_of_apart (apart_comm sep) enc

private theorem agree_of_sameBytes {m₁ m₂ : Bytes} {b n : Nat} (A : SameBytes m₁ m₂ b n)
    (p : Address) (hp : Within b n p) : m₂ p = m₁ p := by
  unfold Within at hp
  have atAddr : addr (b + (p.toNat - b)) = p := by
    rw [show b + (p.toNat - b) = p.toNat by omega]
    simp [addr]
  simpa only [atAddr] using A (p.toNat - b) (by omega)

theorem stable_read_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {st₁ st₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a)
    (w₁ : writes m₁ a = false) (w₂ : writes m₂ a = false)
    (c₁ : CurAt e₁ m₁ a u₁ st₁) (c₂ : CurAt e₂ m₂ a u₂ st₂)
    (A : InputsAgree m₁ m₂ a) (p : Address) (rd : StableRead m₁ a p) :
    u₁.mem.read p = u₂.mem.read p := by
  rw [stable_read_kept h₁ w₁ c₁ p rd,
    stable_read_kept h₂ w₂ c₂ p ((stable_read_same h₁.entry A p).mpr rd)]
  rcases rd with d | c | b
  · exact (A.descriptor p d).symm
  · exact (agree_of_sameBytes A.context p c).symm
  · exact (agree_of_sameBytes A.payload p b).symm

end Ssz.X86_64.ssz_decode_value.DecodePub
