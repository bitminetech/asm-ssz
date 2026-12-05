import SszProofs.ARM64.ssz_deserialize_size.PubLocal
import SszProofs.ARM64.ssz_deserialize_size.Final
import SszProofs.Reference.FrameCodecWalk

/-! Public-data agreement for the final status branch of ARM64 `ssz_deserialize_size`. -/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64.Contract Ssz.Reference Ssz.Contract.DeserializeSize Ssz.Layout Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {m₁ m₂ : Bytes} {a : Args}

/-- The final status check takes the same branch for equal public input bytes. -/
theorem finalStatus_same {e₁ e₂ : Env} {t₁ t₂ : State}
    (h : entry m₁ a) (agree : AgreeOn (readable m₁ a) m₁ m₂)
    (out₁ : At89C e₁ m₁ a t₁) (out₂ : At89C e₂ m₂ a t₂) :
    decide (t₁.readReg64 (.gpr 0#5) = 0#64) = decide (t₂.readReg64 (.gpr 0#5) = 0#64) := by
  obtain ⟨_, _, hoffset, hcount⟩ := publicWords_same h agree
  have hd : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := agree.mono (fun _ hp => Or.inl hp)
  have hstart : startN m₂ a = startN m₁ a := congrArg (a.serialized + ·) hoffset
  have hfit : Fits (startN m₁ a) (byteListCount m₁ a.serialized) := by
    have := (bl_facts h).2
    unfold Fits startN
    omega
  have hb : SameBytes m₁ m₂ (startN m₁ a) (byteListCount m₁ a.serialized) :=
    sameBytes_of_agree (agree.mono (fun _ hp => Or.inr (Or.inr (Or.inl hp)))) hfit
  obtain ⟨errors, success⟩ := deTopWalk_frame (v := 0) h.1 hd hfit hb
  have v₁ := out₁.verdict
  have v₂ := out₂.verdict
  rw [hstart, hcount] at v₂
  cases run : deTopWalk (DD m₁ a) m₁ 0 (startN m₁ a) (byteListCount m₁ a.serialized) with
  | error c =>
    rw [run] at v₁
    rw [(errors c).mpr run] at v₂
    rw [decide_eq_false v₁.2, decide_eq_false v₂.2]
  | ok result =>
    obtain ⟨st, size⟩ := result
    obtain ⟨_, run₂⟩ := success st size run
    rw [run] at v₁
    rw [run₂] at v₂
    rw [decide_eq_true v₁.1, decide_eq_true v₂.1]

/-- A common final decision and public frame data determine the complete suffix. -/
theorem finishTrace_same {e₁ e₂ : Env} {t₁ t₂ : State}
    (h : entry m₁ a) (agree : AgreeOn (readable m₁ a) m₁ m₂)
    (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (out₁ : At89C e₁ m₁ a t₁) (out₂ : At89C e₂ m₂ a t₂) :
    finishTrace e₁.base e₁.state (decide (t₁.readReg64 (.gpr 0#5) = 0#64)) =
      finishTrace e₂.base e₂.state (decide (t₂.readReg64 (.gpr 0#5) = 0#64)) := by
  have hs : S0 e₁.state = S0 e₂.state :=
    (S0_eq e₁.state).trans ((congrArg (· - BitVec.ofNat 64 160) pub.2.2.2.2.1).trans (S0_eq e₂.state).symm)
  have hz : rZ e₁.state = rZ e₂.state := (reg3 A₁).trans (reg3 A₂).symm
  simp only [finishTrace, finalStatus_same h agree out₁ out₂, pub.1, hs, hz]

end Ssz.ARM64.ssz_deserialize_size
