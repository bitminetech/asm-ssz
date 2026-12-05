import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsHead

/-! A matching field-record address determines its index within the same descriptor. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

set_option maxHeartbeats 4000000 in
theorem same_field_address {m₁ m₂ : Bytes} {a : Args} (h₁ : entry m₁ a) (h₂ : entry m₂ a)
    (E : InputsAgree m₁ m₂ a) (k₁ : (nd m₁ a).kind = kindContainer) (k₂ : (nd m₂ a).kind = kindContainer)
    {j₁ j₂ : Nat} (b₁ : j₁ < (fsl m₁ a).length) (b₂ : j₂ < (fsl m₂ a).length)
    (same : nv (fa m₂ a j₂) = nv (fa m₁ a j₁)) : j₂ = j₁ := by
  have l₁ : j₁ < (nd m₁ a).length := (PF.fsl_len (m := m₁) (a := a)) ▸ b₁
  have l₂ : j₂ < (nd m₂ a).length := (PF.fsl_len (m := m₂) (a := a)) ▸ b₂
  have fit₁ : fa m₁ a j₁ < 2 ^ 64 := by
    have boundary := PF.fa_lt_end h₁ k₁ l₁
    have limit := (PF.fend h₁ k₁).1
    omega
  have fit₂ : fa m₂ a j₂ < 2 ^ 64 := by
    have boundary := PF.fa_lt_end h₂ k₂ l₂
    have limit := (PF.fend h₂ k₂).1
    omega
  have eq := (nv_eq_lit fit₂ fit₁).mp same
  have address : fa m₁ a j₂ = fa m₁ a j₁ := (E.fieldAddr h₁ j₂).symm.trans eq
  rw [PF.fa_eq h₁ j₂, PF.fa_eq h₁ j₁] at address
  omega

end Ssz.X86_64.ssz_decode_value.DecodePub
