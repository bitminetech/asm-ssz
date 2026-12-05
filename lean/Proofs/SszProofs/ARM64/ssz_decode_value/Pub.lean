import SszProofs.ARM64.ssz_decode_value.PubAPro
import SszProofs.ARM64.ssz_decode_value.PubAP
import SszProofs.ARM64.ssz_decode_value.PubGBB
import SszProofs.ARM64.ssz_decode_value.PubGCe
import SszProofs.ARM64.ssz_decode_value.PubGD4
import SszProofs.ARM64.ssz_decode_value.PubGEPath
import SszProofs.ARM64.ssz_decode_value.PubGFPath

namespace Ssz.ARM64.ssz_decode_value

open Ssz.Contract.DecodeValue Pub

private theorem tailErrA : TailErrA := by
  intro e₁ e₂ m₁ m₂ a pr u₁ evs₁ u₂ evs₂ c d₁ d₂
  exact tail_err_n e₁ e₂ m₁ m₂ a pr u₁ evs₁ u₂ evs₂ c
    ⟨d₁.seg, d₁.ctx, d₁.pc, d₁.good, d₁.walk, d₁.code, d₁.cur, d₁.saved⟩
    ⟨d₂.seg, d₂.ctx, d₂.pc, d₂.good, d₂.walk, d₂.code, d₂.cur, d₂.saved⟩

private theorem tracePaths : PathsP :=
  ⟨pathProP, pathAP RefAgreeP_proved tailErrA, pathBP, pathCP, pathDP, pathEP, PF.pathFP, pathGP RefAgreeP_proved⟩

/-- The exact ARM64 decoder events agree on the narrow footprint. -/
theorem publicTraceNarrow : DecPubN := decPubN_of_paths tracePaths

/-- The ARM64 decoder has the contract's public trace. -/
theorem publicTrace : spec.PublicTrace machine := publicTrace_of_paths tracePaths

end Ssz.ARM64.ssz_decode_value
