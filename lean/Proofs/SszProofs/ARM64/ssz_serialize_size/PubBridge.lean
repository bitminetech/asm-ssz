import SszProofs.ARM64.ssz_serialize_size.PubMain
import SszProofs.ARM64.ssz_encode_value.PubNarrowDef

/-!
`EncPubRdN`: the statement that `public_trace_of_enc` takes from `ssz_encode_value`, with the
agreement on `ssz_encode_value.RdN` (the descriptor, `Ctx` bytes 0 to 23, slot bytes 0 to 23,
`cursor.out` and the value's span): two entries with the same placement and stack pointer,
admissible for the contract, whose memories agree on `RdN`, have walks with EQUAL events.
`RdN` lies inside `EncRdN`, so `EncPubRdN` gives `EncPubN` (`encPubN_of`).
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract Ssz.Contract.SerializeSize

/-- The callee's public trace with equal events, at `RdN`. -/
def EncPubRdN : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : EncodeValue.Args) (f₁ f₂ : State) (evs₁ evs₂ : List Event),
    EncodeValue.entry m₁ a → EncodeValue.entry m₂ a →
    ssz_encode_value.machine.admissible e₁ m₁ a → ssz_encode_value.machine.admissible e₂ m₂ a →
    e₁.base = e₂.base → e₁.sha = e₂.sha → e₁.state.sp = e₂.state.sp →
    (∀ p, ssz_encode_value.RdN m₁ a p → m₁ p = m₂ p) →
    DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁ → DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂ → evs₁ = evs₂

theorem rdN_sub {m : Bytes} {a : EncodeValue.Args} {p : Address} (h : ssz_encode_value.RdN m a p) :
    EncRdN m a p := by
  unfold ssz_encode_value.RdN at h
  unfold EncRdN
  rcases h with (h | h) | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by unfold Ssz.Layout.Within at h ⊢; omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

theorem encPubN_of (h : EncPubRdN) : EncPubN :=
  fun e₁ e₂ m₁ m₂ a f₁ f₂ evs₁ evs₂ n₁ n₂ a₁ a₂ hb hs hsp ag w₁ w₂ =>
    h e₁ e₂ m₁ m₂ a f₁ f₂ evs₁ evs₂ n₁ n₂ a₁ a₂ hb hs hsp (fun p hp => ag p (rdN_sub hp)) w₁ w₂

/-- `ssz_serialize_size`'s public trace from `ssz_encode_value`'s at `RdN`. -/
theorem public_trace_of_rdN (hEnc : EncEqual) (hPub : EncPubRdN) : spec.PublicTrace machine :=
  public_trace_of_enc hEnc (encPubN_of hPub)

end Ssz.ARM64.ssz_serialize_size
