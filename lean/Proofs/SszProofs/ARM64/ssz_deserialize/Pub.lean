import SszProofs.ARM64.ssz_deserialize.PubMeasure
import SszProofs.ARM64.ssz_decode_value.Pub
import SszProofs.ARM64.ssz_decode_value.Equal
import SszProofs.ARM64.ssz_decode_value.IntFacts

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.MerkleRec Ssz.ARM64.Bridge
open Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem topMeasureReference_same (he : entry m₁ a) (agree : AgreeOn (readable m₁ a) m₁ m₂) :
    (∀ code, deTopWalk (DD m₂ a) m₂ 0 (startN m₂ a) (byteListCount m₂ a.serialized) = .error code ↔
      deTopWalk (DD m₁ a) m₁ 0 (startN m₁ a) (byteListCount m₁ a.serialized) = .error code) ∧
    (∀ st size, deTopWalk (DD m₁ a) m₁ 0 (startN m₁ a) (byteListCount m₁ a.serialized) = .ok (st, size) →
      ∃ st', deTopWalk (DD m₂ a) m₂ 0 (startN m₂ a) (byteListCount m₂ a.serialized) = .ok (st', size)) := by
  obtain ⟨_, _, off, count⟩ := publicWords_same he agree
  have start : startN m₂ a = startN m₁ a := congrArg (a.serialized + ·) off
  have lim := (bl_facts he).2
  have fit : Fits (startN m₁ a) (byteListCount m₁ a.serialized) := by
    unfold Fits startN
    omega
  have hd := agree.mono (T := descriptorBytes m₁ a.type) (fun _ hp => Or.inl hp)
  have enc := sameBytes_of_agree
    (agree.mono (T := Ssz.Layout.Within (startN m₁ a) (byteListCount m₁ a.serialized))
      (fun _ hp => Or.inr (Or.inr (Or.inl hp)))) fit
  rw [start, count]
  exact deTopWalk_frame he.1 hd fit enc

/-- A decode refusal jumps directly from the measurement status guard to the common LEAVE. -/
theorem measureErrorTrace_same (he : entry m₁ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (pub : SamePublic e₁ e₂) (agree : AgreeOn (readable m₁ a) m₁ m₂)
    {t₁ t₂ : State} (g₁ : At89C e₁ m₁ a t₁) (g₂ : At89C e₂ m₂ a t₂) {code : Nat}
    (bad : deTopWalk (DD m₁ a) m₁ 0 (startN m₁ a) (byteListCount m₁ a.serialized) = .error code) :
    ∃ f₁ f₂ L, Walk e₁.base e₁.sha (ret e₁) t₁ f₁ L ∧ Walk e₂.base e₂.sha (ret e₂) t₂ f₂ L := by
  have h₁ := g₁.verdict
  have h₂ := g₂.verdict
  rw [bad] at h₁
  rw [((topMeasureReference_same he agree).1 code).mpr bad] at h₂
  have ok₁ : LeaveOk e₁.state (Wall e₁ m₁ a) :=
    leave_ok A₁ (Wc := writable m₁ a) (B := 4384) (fun p hw hs => notStack A₁ (Or.inr hw) hs)
  have ok₂ : LeaveOk e₂.state (Wall e₂ m₂ a) :=
    leave_ok A₂ (Wc := writable m₂ a) (B := 4384) (fun p hw hs => notStack A₂ (Or.inr hw) hs)
  obtain ⟨f₁, w₁, _⟩ := tail_err g₁.ctx g₁.pc ok₁ h₁.2
  obtain ⟨f₂, w₂, _⟩ := tail_err g₂.ctx g₂.pc ok₂ h₂.2
  have stackEq : S0 e₁.state = S0 e₂.state := by rw [S0_eq, S0_eq, pub.2.2.2.2.1]
  have events : pev e₁.base 9304 (S0 e₁.state) :: leaveTrace e₁.base 9616 (S0 e₁.state) 160 =
      pev e₂.base 9304 (S0 e₂.state) :: leaveTrace e₂.base 9616 (S0 e₂.state) 160 := by
    rw [pub.1, stackEq]
  exact ⟨f₁, f₂, _, w₁, events.symm ▸ w₂⟩

end

/-- On accepted measurements, match the exact capacity and write-pass events. -/
def AcceptedTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args), entry m₁ a → entry m₂ a → Adm e₁ m₁ a → Adm e₂ m₂ a →
    SamePublic e₁ e₂ → AgreeOn (readable m₁ a) m₁ m₂ →
    (¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch) →
    (¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) →
    ∀ {t₁ t₂ : State} {st₁ st₂ : DState} {size : Nat},
      At89C e₁ m₁ a t₁ → At89C e₂ m₂ a t₂ →
      deTopWalk (DD m₁ a) m₁ 0 (startN m₁ a) (byteListCount m₁ a.serialized) = .ok (st₁, size) →
      deTopWalk (DD m₂ a) m₂ 0 (startN m₂ a) (byteListCount m₂ a.serialized) = .ok (st₂, size) →
      ∃ f₁ f₂ L, Walk e₁.base e₁.sha (ret e₁) t₁ f₁ L ∧ Walk e₂.base e₂.sha (ret e₂) t₂ f₂ L

private theorem runs_same (accept : AcceptedTrace) {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    {f₁ f₂ : State} {L₁ L₂ : List Event} (h₁ : entry m₁ a) (h₂ : entry m₂ a)
    (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (agree : AgreeOn (readable m₁ a) m₁ m₂)
    (w₁ : DWalk e₁.base e₁.sha 0 e₁.state f₁ L₁) (w₂ : DWalk e₂.base e₂.sha 0 e₂.state f₂ L₂) :
    L₁ = L₂ := by
  by_cases small : scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch
  · exact smallRuns_same h₁ h₂ A₁ A₂ pub agree small w₁ w₂
  obtain ⟨root, scratch, _, _⟩ := publicWords_same h₁ agree
  have large₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch := by rw [root, scratch]; exact small
  obtain ⟨u₁, prefix₁, _, _, c₁, setup₁⟩ := upto_setB_trace (ret := ret e₁) h₁ A₁ small
  obtain ⟨u₂, prefix₂, _, _, c₂, setup₂⟩ := upto_setB_trace (ret := ret e₂) h₂ A₂ large₂
  obtain ⟨t₁, t₂, events₁, events₂, middle₁, middle₂, eq, at₁, at₂⟩ :=
    measuredPaths_same ssz_decode_value.equalB ssz_decode_value.errNZ ssz_decode_value.publicTraceNarrow
      h₁ h₂ A₁ A₂ pub agree small large₂ c₁ c₂ setup₁ setup₂
  have suffix : ∃ f₁ f₂ L, Walk e₁.base e₁.sha (ret e₁) t₁ f₁ L ∧ Walk e₂.base e₂.sha (ret e₂) t₂ f₂ L := by
    cases h : deTopWalk (DD m₁ a) m₁ 0 (startN m₁ a) (byteListCount m₁ a.serialized) with
    | error code => exact measureErrorTrace_same h₁ A₁ A₂ pub agree at₁ at₂ h
    | ok result =>
      obtain ⟨st, size⟩ := result
      obtain ⟨st', h'⟩ := (topMeasureReference_same h₁ agree).2 st size h
      exact accept e₁ e₂ m₁ m₂ a h₁ h₂ A₁ A₂ pub agree small large₂ at₁ at₂ h h'
  obtain ⟨_, _, _, tail₁, tail₂⟩ := suffix
  rw [(w₁.unique (prefix₁.walk (middle₁.walk tail₁)).1).2,
    (w₂.unique (prefix₂.walk (middle₂.walk tail₂)).1).2, setupTrace_same h₁ h₂ A₁ A₂ pub agree, eq]

/-- Compose the public-trace statement from equality of the successful-measurement continuations. -/
theorem publicTrace_of_accepted (accept : AcceptedTrace) : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ h₁ h₂ A₁ A₂ pub agree x₁ x₂
  obtain ⟨L₁, w₁, rfl⟩ := x₁
  obtain ⟨L₂, w₂, rfl⟩ := x₂
  have same := runs_same accept h₁ h₂ A₁ A₂ pub (fun p hp => (agree p hp (fun h => h)).symm) w₁ w₂
  exact project_same pub (SameEv.of_eq same)

end Ssz.ARM64.ssz_deserialize
