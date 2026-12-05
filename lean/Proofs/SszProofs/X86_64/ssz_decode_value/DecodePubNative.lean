import SszProofs.X86_64.ssz_decode_value.DecodePubWriteClose

/-! The bounded paired traces imply the decoder's registered ABI trace statement. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.DeSer (DecodeMeasureTrace bmachine decodePublicBytes)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem public_readable {m : Bytes} {a : Args} {p : Address} (h : decodePublicBytes m a p) : readable m a p := by
  rcases h with desc | ctx | slot | pos | ⟨_, next⟩ | enc
  · exact Or.inl (Or.inl desc)
  · exact Or.inl (Or.inr (Or.inl ⟨ctx.1, by have := ctx.2; omega⟩))
  · exact Or.inr (Or.inl slot)
  · exact Or.inr (Or.inr (Or.inl ⟨pos.1, by have := pos.2; omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by have := next.1; omega, by have := next.2; omega⟩))
  · exact Or.inr (Or.inr (Or.inr enc))

private theorem ordinary_measure {e : Env} {m : Bytes} {a : Args} (h : machine.admissible e m a) :
    bmachine.admissible e m a :=
  ⟨h.1, h.2.trans (Ssz.Proofs.Reference.CallSite.DecodeBounds.dv_stack_spec .x86_64 m a)⟩

private theorem ordinary_writer {e : Env} {m : Bytes} {a : Args} (he : entry m a) (h : machine.admissible e m a) :
    machineW.admissible e m a := by
  refine ⟨admissible_sub ?_ (writableW_sub storesIn he) h.1, (ordinary_measure h).2⟩
  intro p hp
  rcases hp with read | ⟨write, region⟩
  · exact Or.inl read
  · exact Or.inr ((writable_iff m a p).mpr (Or.inr ⟨write, region⟩))

theorem public_trace_of_modes (measure : DecodeMeasureTrace) (writer : ∀ m a, WriteTraceAt m a) :
    spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ adm₁ adm₂ same agreed ex₁ ex₂
  have E := SameEnv.of_public same
  have agree : ∀ p, decodePublicBytes m₁ a p → m₁ p = m₂ p := fun p hp => agreed p (public_readable hp) id
  have A := inputs_agree he₁ agree
  have H₁ := ordinary_writer he₁ adm₁
  have H₂ := ordinary_writer he₂ adm₂
  have setup : Setup e₁ m₁ a := ⟨he₁, H₁.1, H₁.2⟩
  rcases setup.write_cases with rd | wr
  · exact measure e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ (ordinary_measure adm₁) (ordinary_measure adm₂)
      rd (A.write.trans rd) E agree ex₁ ex₂
  · exact writer m₁ a e₁ e₂ m₂ f₁ f₂ r₁ r₂ he₁ he₂ H₁ H₂
      ((writes_iff _ _).mpr wr) ((writes_iff _ _).mpr (A.write.trans wr)) E agree ex₁ ex₂

end Ssz.X86_64.ssz_decode_value.DecodePub
