import SszProofs.ARM64.ssz_decode_value.Pub
import SszProofs.ARM64.ssz_deserialize_size.Closing
import SszProofs.ARM64.ssz_deserialize_size.PubEvents
import SszProofs.ARM64.ssz_deserialize_size.PubFinish
import SszProofs.ARM64.ssz_deserialize_size.PubMemory
import SszProofs.ARM64.ssz_deserialize_size.PubRef
import SszProofs.ARM64.ssz_deserialize_size.Paths6

/-! ARM64 `ssz_deserialize_size` public trace, composed with the narrow decoder trace. -/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.MerkleRec
open Ssz.Contract.DeserializeSize Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 3500000

private def measureAfter (err : List Event) (ok : DState → List Event) : Except Nat DState → List Event
  | .error _ => err
  | .ok s => ok s

private theorem afterEvents_same {r₁ r₂ : Except Nat DState} {err₁ err₂ : List Event}
    {ok₁ ok₂ : DState → List Event} (same : SameRun r₁ r₂) (errors : err₁ = err₂)
    (success : ∀ s t : DState, s.pos = t.pos → ok₁ s = ok₂ t) :
    measureAfter err₁ ok₁ r₁ = measureAfter err₂ ok₂ r₂ := by
  cases r₁ with
  | error code =>
    rw [(same.1 code).mpr rfl]
    exact errors
  | ok state =>
    obtain ⟨next, hn, hp, _⟩ := same.2 state rfl
    rw [hn]
    exact success state next hp.symm

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

private theorem start_equal (h : entry m₁ a) (agree : AgreeOn (readable m₁ a) m₁ m₂) :
    startN m₂ a = startN m₁ a :=
  congrArg (a.serialized + ·) (publicWords_same h agree).2.2.1

private theorem frameSP_equal (pub : SamePublic e₁ e₂) : S0 e₁.state = S0 e₂.state :=
  (S0_eq e₁.state).trans ((congrArg (· - BitVec.ofNat 64 160) pub.2.2.2.2.1).trans (S0_eq e₂.state).symm)

private theorem fixMeasureEvents_same {u₁ u₂ t₁ t₂ f₁ f₂ : State} {L₁ L₂ : List Event}
    (trace : DecPubN) (h₁ : entry m₁ a) (h₂ : entry m₂ a)
    (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (agree : AgreeOn (readable m₁ a) m₁ m₂) (big : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (fixed : (rootNode m₁ a.type).sszSize ≠ 0)
    (at₁ : AtCall e₁.base e₁.state u₁ t₁ 8776 (memP e₁.base e₁.state))
    (at₂ : AtCall e₂.base e₂.state u₂ t₂ 8776 (memP e₂.base e₂.state))
    (call₁ : DOut e₁ m₁ a t₁ f₁ 8776 (mkEvent e₁.sha (.bl 0xfffffffffffff6e8#64) t₁) L₁)
    (call₂ : DOut e₂ m₂ a t₂ f₂ 8776 (mkEvent e₂.sha (.bl 0xfffffffffffff6e8#64) t₂) L₂) :
    fixMeasureEvents e₁ m₁ a t₁ L₁ = fixMeasureEvents e₂ m₂ a t₂ L₂ := by
  obtain ⟨root, _, _, count⟩ := publicWords_same h₁ agree
  obtain ⟨_, pre, _, suffix, _, plain⟩ := topEvents_same h₁ h₂ A₁ A₂ pub agree
  have start := start_equal h₁ agree
  have hd : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := agree.mono (fun _ hp => Or.inl hp)
  have narrow := measureCallBytes_same h₁ h₂ A₁ A₂ pub agree big true ⟨fun _ => fixed, fun _ => rfl⟩
  have calls : L₁ = L₂ := by
    refine callEvents_same trace pub (at₁.sp.trans ((frameSP_equal pub).trans at₂.sp.symm))
      (callArgs_same h₁ pub hd) ?_ call₁ call₂
    intro p hp
    rw [at₁.mem] at hp
    rw [at₁.mem, at₂.mem]
    exact narrow p hp
  have bl := topCallEvent_same A₂ pub at₁ at₂ (off := 0xfffffffffffff6e8#64) (by decide)
  have outcome := measureWalk_same h₁ agree ⟨0, 0, formPlace⟩ (0 + (rootNode m₁ a.type).memSize)
    (Or.inl rfl) (fun _ h => (fixed h).elim)
  have same : SameRun
      (WF m₁ a ⟨0, 0, formPlace⟩ ⟨startN m₁ a, 0 + (rootNode m₁ a.type).memSize, []⟩)
      (WF m₂ a ⟨0, 0, formPlace⟩ ⟨startN m₂ a, 0 + (rootNode m₂ a.type).memSize, []⟩) := by
    rw [root]
    exact outcome
  have post := afterEvents_same same (congrArg (fun ev => [ev]) (plain 8780))
    (ok₁ := fun state => fixAfterEvents e₁.base e₁.state
      (decide (state.pos = startN m₁ a + byteListCount m₁ a.serialized)))
    (ok₂ := fun state => fixAfterEvents e₂.base e₂.state
      (decide (state.pos = startN m₂ a + byteListCount m₂ a.serialized)))
    (by intro s t hp; rw [hp, start, count]; exact suffix _)
  unfold fixMeasureEvents
  rw [pre, bl, calls]
  exact congrArg (fun after => fixGoEvents e₂.base e₂.state ++
    ((mkEvent e₂.sha (.bl 0xfffffffffffff6e8#64) t₂ :: L₂) ++ after)) post

private theorem varMeasureEvents_same {u₁ u₂ t₁ t₂ f₁ f₂ : State} {L₁ L₂ : List Event}
    (trace : DecPubN) (h₁ : entry m₁ a) (h₂ : entry m₂ a)
    (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (agree : AgreeOn (readable m₁ a) m₁ m₂) (big : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (var : (rootNode m₁ a.type).sszSize = 0)
    (at₁ : AtCall e₁.base e₁.state u₁ t₁ 8816 (memV e₁.base e₁.state))
    (at₂ : AtCall e₂.base e₂.state u₂ t₂ 8816 (memV e₂.base e₂.state))
    (call₁ : DOut e₁ m₁ a t₁ f₁ 8816 (mkEvent e₁.sha (.bl 0xfffffffffffff6c0#64) t₁) L₁)
    (call₂ : DOut e₂ m₂ a t₂ f₂ 8816 (mkEvent e₂.sha (.bl 0xfffffffffffff6c0#64) t₂) L₂) :
    varMeasureEvents e₁ m₁ a t₁ L₁ = varMeasureEvents e₂ m₂ a t₂ L₂ := by
  obtain ⟨_, _, _, count⟩ := publicWords_same h₁ agree
  obtain ⟨_, _, pre, _, suffix, plain⟩ := topEvents_same h₁ h₂ A₁ A₂ pub agree
  have start := start_equal h₁ agree
  have hd : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := agree.mono (fun _ hp => Or.inl hp)
  have narrow := measureCallBytes_same h₁ h₂ A₁ A₂ pub agree big false
    ⟨fun h => Bool.noConfusion h, fun h => (h var).elim⟩
  have calls : L₁ = L₂ := by
    refine callEvents_same trace pub (at₁.sp.trans ((frameSP_equal pub).trans at₂.sp.symm))
      (callArgs_same h₁ pub hd) ?_ call₁ call₂
    intro p hp
    rw [at₁.mem] at hp
    rw [at₁.mem, at₂.mem]
    exact narrow p hp
  have bl := topCallEvent_same A₂ pub at₁ at₂ (off := 0xfffffffffffff6c0#64) (by decide)
  have same := measureWalk_same h₁ agree ⟨0, 0, formTop⟩ 0
    (Or.inr ⟨var, Or.inr rfl⟩) (fun h => ((by decide : formTop ≠ formPlace) h).elim)
  have post := afterEvents_same same (congrArg (fun ev => [ev]) (plain 8820))
    (ok₁ := fun state => varAfterEvents e₁.base e₁.state
      (decide (state.pos = startN m₁ a + byteListCount m₁ a.serialized)))
    (ok₂ := fun state => varAfterEvents e₂.base e₂.state
      (decide (state.pos = startN m₂ a + byteListCount m₂ a.serialized)))
    (by intro s t hp; rw [hp, start, count]; exact suffix _)
  unfold varMeasureEvents
  rw [pre, bl, calls]
  exact congrArg (fun after => varGoEvents e₂.base e₂.state ++
    ((mkEvent e₂.sha (.bl 0xfffffffffffff6c0#64) t₂ :: L₂) ++ after)) post

private theorem runs_same {f₁ f₂ : State} {L₁ L₂ : List Event}
    (hD : DecodeEq) (hE : DecErrNZ) (trace : DecPubN)
    (h₁ : entry m₁ a) (h₂ : entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (pub : SamePublic e₁ e₂) (agree : AgreeOn (readable m₁ a) m₁ m₂)
    (w₁ : DWalk e₁.base e₁.sha 0 e₁.state f₁ L₁) (w₂ : DWalk e₂.base e₂.sha 0 e₂.state f₂ L₂) :
    L₁ = L₂ := by
  by_cases small : scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch
  · exact smallRuns_same h₁ h₂ A₁ A₂ pub agree small w₁ w₂
  obtain ⟨root, scratch, _, count⟩ := publicWords_same h₁ agree
  have large₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch := by
    rw [root, scratch]
    exact small
  obtain ⟨u₁, prefix₁, _, _, ctx₁, setup₁⟩ := upto_setB_trace (ret := ret e₁) h₁ A₁ small
  obtain ⟨u₂, prefix₂, _, _, ctx₂, setup₂⟩ := upto_setB_trace (ret := ret e₂) h₂ A₂ large₂
  have pre := setupTrace_same h₁ h₂ A₁ A₂ pub agree
  have conclude {t₁ t₂ : State} {body₁ body₂ : List Event}
      (seg₁ : Seg e₁.base e₁.sha (ret e₁) u₁ t₁ body₁)
      (seg₂ : Seg e₂.base e₂.sha (ret e₂) u₂ t₂ body₂)
      (mid : body₁ = body₂) (out₁ : At89C e₁ m₁ a t₁) (out₂ : At89C e₂ m₂ a t₂) : L₁ = L₂ := by
    obtain ⟨g₁, tail₁⟩ := finish_trace h₁ A₁ small out₁
    obtain ⟨g₂, tail₂⟩ := finish_trace h₂ A₂ large₂ out₂
    have endEq := finishTrace_same h₁ agree A₁ A₂ pub out₁ out₂
    rw [(w₁.unique (prefix₁.walk (seg₁.walk tail₁.walk)).1).2,
      (w₂.unique (prefix₂.walk (seg₂.walk tail₂.walk)).1).2, pre, mid, endEq]
  by_cases var : (rootNode m₁ a.type).sszSize = 0
  · have var₂ : (rootNode m₂ a.type).sszSize = 0 := by rw [root]; exact var
    obtain ⟨t₁, Lb₁, s₁, _, _, out₁, callState₁, _, _, at₁, call₁, tr₁⟩ :=
      at89_var_trace hD hE h₁ A₁ small var ctx₁ setup₁
    obtain ⟨t₂, Lb₂, s₂, _, _, out₂, callState₂, _, _, at₂, call₂, tr₂⟩ :=
      at89_var_trace hD hE h₂ A₂ large₂ var₂ ctx₂ setup₂
    exact conclude s₁ s₂ (tr₁.trans ((varMeasureEvents_same trace h₁ h₂ A₁ A₂ pub agree small var at₁ at₂ call₁ call₂).trans tr₂.symm))
      out₁ out₂
  have fixed₂ : (rootNode m₂ a.type).sszSize ≠ 0 := by rw [root]; exact var
  by_cases reject : (rootNode m₁ a.type).kind ≠ kindContainer ∧ (rootNode m₁ a.type).kind ≠ kindVector ∧
      byteListCount m₁ a.serialized ≠ (rootNode m₁ a.type).sszSize
  · have reject₂ : (rootNode m₂ a.type).kind ≠ kindContainer ∧ (rootNode m₂ a.type).kind ≠ kindVector ∧
        byteListCount m₂ a.serialized ≠ (rootNode m₂ a.type).sszSize := by rw [root, count]; exact reject
    obtain ⟨t₁, s₁, _, _, out₁⟩ := at89_refuse_trace h₁ A₁ small var reject ctx₁ setup₁
    obtain ⟨t₂, s₂, _, _, out₂⟩ := at89_refuse_trace h₂ A₂ large₂ fixed₂ reject₂ ctx₂ setup₂
    exact conclude s₁ s₂ (topEvents_same h₁ h₂ A₁ A₂ pub agree).1 out₁ out₂
  · have accept₂ : ¬((rootNode m₂ a.type).kind ≠ kindContainer ∧ (rootNode m₂ a.type).kind ≠ kindVector ∧
        byteListCount m₂ a.serialized ≠ (rootNode m₂ a.type).sszSize) := by rw [root, count]; exact reject
    obtain ⟨t₁, Lb₁, s₁, _, _, out₁, callState₁, _, _, at₁, call₁, tr₁⟩ :=
      at89_fix_trace hD hE h₁ A₁ small var reject ctx₁ setup₁
    obtain ⟨t₂, Lb₂, s₂, _, _, out₂, callState₂, _, _, at₂, call₂, tr₂⟩ :=
      at89_fix_trace hD hE h₂ A₂ large₂ fixed₂ accept₂ ctx₂ setup₂
    exact conclude s₁ s₂ (tr₁.trans ((fixMeasureEvents_same trace h₁ h₂ A₁ A₂ pub agree small var at₁ at₂ call₁ call₂).trans tr₂.symm))
      out₁ out₂

/-- `ssz_deserialize_size` has a public trace when the bounded decoder has the narrow public trace. -/
private theorem publicTrace_with (hD : DecodeEq) (hE : DecErrNZ) (trace : DecPubN) :
    spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ h₁ h₂ A₁ A₂ pub agree x₁ x₂
  obtain ⟨L₁, w₁, rfl⟩ := x₁
  obtain ⟨L₂, w₂, rfl⟩ := x₂
  have same := runs_same hD hE trace h₁ h₂ A₁ A₂ pub (fun p hp => (agree p hp (fun h => h)).symm) w₁ w₂
  exact project_same pub (SameEv.of_eq same)

end
/-- The caller's public trace follows from the bounded decoder's narrow public trace. -/
theorem publicTrace_of (trace : DecPubN) : spec.PublicTrace machine :=
  publicTrace_with Ssz.ARM64.ssz_decode_value.equalB Ssz.ARM64.ssz_decode_value.errNZ trace

/-- The ARM64 deserialize-size call has the contract's public trace. -/
theorem publicTrace : spec.PublicTrace machine :=
  publicTrace_of ssz_decode_value.publicTraceNarrow

end Ssz.ARM64.ssz_deserialize_size
