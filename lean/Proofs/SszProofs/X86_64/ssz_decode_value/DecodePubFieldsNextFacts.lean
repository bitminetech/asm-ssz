import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsNextAdvance

/-! The input and output invariants of a paired NEXT_END scan. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

structure NextEndFacts (e : Env) (m : Bytes) (a : Args) (V : Nat → Val) (p : DState) : Prop where
  kind : (nd m a).kind = kindContainer
  pLocal : V 0x58 = nv p.pos
  endLocal : V 0x68 = nv (fa m a (nd m a).length)
  offsets : ∀ j (h : j < (fsl m a).length), fieldVariable (fsl m a)[j] = true →
    pos m a ≤ p.pos + (fsl m a)[j].sszOffset ∧ p.pos + (fsl m a)[j].sszOffset + 4 ≤ endAddr m a

structure NextEndResult (e : Env) (m : Bytes) (a : Args) (u v : Cpu) (V : Nat → Val)
    (p s : DState) (i N : Nat) : Prop where
  fs : FSt e m a v V s
  pc : v.rip = pcOf dv e.link (N + 46)
  out : NEOut m a p i v
  regs : ∀ g, g ≠ .r8 → g ≠ .r9 → v.regs.get g = u.regs.get g

def NextEndPair (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (u₁ u₂ : Cpu) (V₁ V₂ : Nat → Val)
    (p₁ p₂ s₁ s₂ : DState) (i N : Nat) : Prop :=
  ∃ n t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ n ∧ DPiece e₂ m₂ a u₂ v₂ t₂ n ∧
    NextEndResult e₁ m₁ a u₁ v₁ V₁ p₁ s₁ i N ∧ NextEndResult e₂ m₂ a u₂ v₂ V₂ p₂ s₂ i N ∧
    v₂.regs.get .r8 = v₁.regs.get .r8 ∧ v₂.regs.get .r9 = v₁.regs.get .r9 ∧
    SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd))

end Ssz.X86_64.ssz_decode_value.DecodePub
