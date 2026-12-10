import SszProofs.ARM64.ssz_deserialize.Pub
import SszProofs.ARM64.ssz_deserialize.PubWriteZero
import SszProofs.ARM64.ssz_deserialize.PubWriteMemory
import SszProofs.ARM64.ssz_deserialize.PubWriteRun

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.DecodeTop (topRoom)

set_option maxRecDepth 100000
set_option maxHeartbeats 7000000
set_option linter.constructorNameAsVariable false

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : State} {size : Nat}

private theorem gateEvents_same (h : entry m₁ a) (pub : SamePublic e₁ e₂)
    (w : WritePublic e₁ e₂ m₁ m₂ a) (agree : AgreeOn (readable m₁ a) m₁ m₂) :
    gateEvents e₁.base (S0 e₁.state) (nodeA e₁.state) (rZ e₁.state)
        (rootNode m₁ a.type).sszSize (u64At m₁ a.value) size =
      gateEvents e₂.base (S0 e₂.state) (nodeA e₂.state) (rZ e₂.state)
        (rootNode m₂ a.type).sszSize (u64At m₂ a.value) size := by
  rw [pub.1, w.sp, w.node, w.output, ← w.root]
  by_cases var : (rootNode m₁ a.type).sszSize = 0
  · rw [publicValue_same h var agree]
  · simp only [gateEvents, if_neg var]

private theorem decoderEvents_of_agree
    {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a₁ a₂ : Ssz.Contract.DecodeValue.Args}
    {f₁ f₂ : State} {L₁ L₂ : List Event} (args : a₁ = a₂)
    (ent₁ : Ssz.Contract.DecodeValue.entry m₁ a₁) (ent₂ : Ssz.Contract.DecodeValue.entry m₂ a₂)
    (adm₁ : ssz_decode_value.bmachine.admissible e₁ m₁ a₁)
    (adm₂ : ssz_decode_value.bmachine.admissible e₂ m₂ a₂)
    (base : e₁.base = e₂.base) (sha : e₁.sha = e₂.sha) (sp : e₁.state.sp = e₂.state.sp)
    (agree : ∀ p, DecRdN m₁ a₁ p → m₁ p = m₂ p)
    (w₁ : DWalk e₁.base e₁.sha 0 e₁.state f₁ L₁) (w₂ : DWalk e₂.base e₂.sha 0 e₂.state f₂ L₂) :
    L₁ = L₂ := by
  subst a₂
  exact ssz_decode_value.publicTraceNarrow e₁ e₂ m₁ m₂ a₁ f₁ f₂ L₁ L₂ ent₁ ent₂ adm₁ adm₂ base sha sp agree w₁ w₂

private theorem writeCalleeEvents_same (h₁ : entry m₁ a) (h₂ : entry m₂ a)
    (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (agree : AgreeOn (readable m₁ a) m₁ m₂)
    (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch)
    (g₁ : At89C e₁ m₁ a u₁) (g₂ : At89C e₂ m₂ a u₂)
    {t₁ t₂ s₁ s₂ f₁ f₂ final₁ final₂ : State} {L₁ L₂ : List Event}
    (run₁ : AcceptedWriteRun e₁ m₁ a size u₁ t₁ s₁ f₁ final₁ L₁)
    (run₂ : AcceptedWriteRun e₂ m₂ a size u₂ t₂ s₂ f₂ final₂ L₂) :
    L₁ = L₂ := by
  have w := writePublic_of h₁ h₂ A₁ A₂ pub agree
  have args := writeArgs_same w h₁ h₂ A₁ A₂ size pub
  have sp : s₁.sp = s₂.sp := run₁.sp.trans (w.sp.trans run₂.sp.symm)
  have inputs : ∀ p, DecRdN (fun q => s₁.mem.read8 q) (dArgsFor m₁ a e₁.state (topRoom (DD m₁ a) size)) p →
      s₁.mem.read8 p = s₂.mem.read8 p := by
    intro p hp
    rw [run₁.mem] at hp
    rw [run₁.mem, run₂.mem]
    exact writeCallBytes_same h₁ h₂ A₁ A₂ pub agree w big₁ big₂ g₁ g₂ run₁.zero run₂.zero run₁.written run₁.extent run₂.extent p hp
  exact decoderEvents_of_agree args run₁.entryC run₂.entryC run₁.admC run₂.admC pub.1 pub.2.1
    (by rw [callee_sp, callee_sp]; exact sp) inputs run₁.callee run₂.callee

private theorem writeTrace_same (h₁ : entry m₁ a) (h₂ : entry m₂ a)
    (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (agree : AgreeOn (readable m₁ a) m₁ m₂)
    (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch)
    (g₁ : At89C e₁ m₁ a u₁) (g₂ : At89C e₂ m₂ a u₂)
    {t₁ t₂ s₁ s₂ f₁ f₂ final₁ final₂ : State} {L₁ L₂ : List Event}
    (run₁ : AcceptedWriteRun e₁ m₁ a size u₁ t₁ s₁ f₁ final₁ L₁)
    (run₂ : AcceptedWriteRun e₂ m₂ a size u₂ t₂ s₂ f₂ final₂ L₂) :
    writeTrace e₁ m₁ a size s₁ L₁ = writeTrace e₂ m₂ a size s₂ L₂ := by
  have w := writePublic_of h₁ h₂ A₁ A₂ pub agree
  have eqZero := gateEvents_same (size := size) h₁ pub w agree
  have clearEq : clearEvents e₁.base (S0 e₁.state) (zeroFrom m₁ a) a.value size =
      clearEvents e₂.base (S0 e₂.state) (zeroFrom m₂ a) a.value size := by rw [pub.1, w.sp, zeroFrom, zeroFrom, w.root]
  have eqPrep : writePrepEvents e₁.base e₁.state (rootNode m₁ a.type).sszSize =
      writePrepEvents e₂.base e₂.state (rootNode m₂ a.type).sszSize := by rw [writePrepEvents, writePrepEvents,
    pub.1, w.sp, w.context, w.serialized, w.node, w.kind, w.root]
  have bl : writeBL m₁ a = writeBL m₂ a := by unfold writeBL; rw [w.root]
  have pc : s₁.pc = s₂.pc := by rw [run₁.pc, run₂.pc, pub.1, writeCallPC, writeCallPC, w.root]
  have sp : s₁.sp = s₂.sp := run₁.sp.trans (w.sp.trans run₂.sp.symm)
  have target : BitVec.ofNat 64 (writeCallPC m₂ a) + writeBL m₂ a = BitVec.ofNat 64 6448 := by
    unfold writeCallPC writeBL
    split <;> decide
  have localCall : s₂.pc + writeBL m₂ a ≠ e₂.sha := by
    rw [run₂.pc, BitVec.add_assoc, target]
    exact local_ne_sha (by decide) A₂.placed
  have eqBL : mkEvent e₁.sha (.bl (writeBL m₁ a)) s₁ = mkEvent e₂.sha (.bl (writeBL m₂ a)) s₂ := by
    simp only [mkEvent, lowOf, accessesOf, targetOf, pub.2.1, pc, bl, sp, if_neg localCall]
  have eqDec := writeCalleeEvents_same h₁ h₂ A₁ A₂ pub agree big₁ big₂ g₁ g₂ run₁ run₂
  have eqTail : writeReturnEvents e₁.base (S0 e₁.state) (cA e₁.state) (nodeA e₁.state) (kindW e₁.state)
      (rootNode m₁ a.type).sszSize = writeReturnEvents e₂.base (S0 e₂.state) (cA e₂.state) (nodeA e₂.state)
        (kindW e₂.state) (rootNode m₂ a.type).sszSize := by rw [pub.1, w.sp, w.context, w.node, w.kind, w.root]
  have leaveEq : leaveTrace e₁.base 9616 (S0 e₁.state) 160 = leaveTrace e₂.base 9616 (S0 e₂.state) 160 := by
    rw [pub.1, w.sp]
  unfold writeTrace writeZeroEvents writeEndEvents
  exact congrArg₂ List.append (congrArg₂ List.append eqZero clearEq)
    (congrArg₂ List.append eqPrep (congrArg₂ List.append (congrArg₂ List.cons eqBL eqDec)
      (congrArg₂ List.append eqTail leaveEq)))

private theorem acceptedWrite_same (h₁ : entry m₁ a) (h₂ : entry m₂ a)
    (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (agree : AgreeOn (readable m₁ a) m₁ m₂)
    (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch)
    (g₁ : At89C e₁ m₁ a u₁) (g₂ : At89C e₂ m₂ a u₂)
    {st₁ st₂ : DState}
    (measure₁ : deTopWalk (DD m₁ a) m₁ 0 (startN m₁ a) (byteListCount m₁ a.serialized) = .ok (st₁, size))
    (measure₂ : deTopWalk (DD m₂ a) m₂ 0 (startN m₂ a) (byteListCount m₂ a.serialized) = .ok (st₂, size))
    (fits₁ : ¬((rootNode m₁ a.type).sszSize = 0 ∧ u64At m₁ a.value < size))
    (fits₂ : ¬((rootNode m₂ a.type).sszSize = 0 ∧ u64At m₂ a.value < size)) :
    ∃ f₁ f₂ L, Walk e₁.base e₁.sha (ret e₁) u₁ f₁ L ∧ Walk e₂.base e₂.sha (ret e₂) u₂ f₂ L := by
  obtain ⟨t₁, s₁, f₁, final₁, L₁, run₁⟩ := acceptedWriteRun ssz_decode_value.equalB h₁ A₁ big₁ g₁ measure₁ fits₁
  obtain ⟨t₂, s₂, f₂, final₂, L₂, run₂⟩ := acceptedWriteRun ssz_decode_value.equalB h₂ A₂ big₂ g₂ measure₂ fits₂
  have eq := writeTrace_same h₁ h₂ A₁ A₂ pub agree big₁ big₂ g₁ g₂ run₁ run₂
  exact ⟨final₁, final₂, _, run₁.walk, eq.symm ▸ run₂.walk⟩

end

private theorem acceptedTrace : AcceptedTrace := by
  intro e₁ e₂ m₁ m₂ a h₁ h₂ A₁ A₂ pub agree big₁ big₂ u₁ u₂ st₁ st₂ size g₁ g₂ measure₁ measure₂
  have w := writePublic_of h₁ h₂ A₁ A₂ pub agree
  have same : ((rootNode m₁ a.type).sszSize = 0 ∧ u64At m₁ a.value < size) ↔
      ((rootNode m₂ a.type).sszSize = 0 ∧ u64At m₂ a.value < size) := by
    rw [← w.root]
    constructor
    · intro h
      exact ⟨h.1, by rw [publicValue_same h₁ h.1 agree]; exact h.2⟩
    · intro h
      exact ⟨h.1, by rw [← publicValue_same h₁ h.1 agree]; exact h.2⟩
  by_cases small : (rootNode m₁ a.type).sszSize = 0 ∧ u64At m₁ a.value < size
  · have small₂ := same.mp small
    have gate₁ := measured_gate_trace h₁ A₁ g₁ measure₁
    have gate₂ := measured_gate_trace h₂ A₂ g₂ measure₂
    rw [if_pos small] at gate₁
    rw [if_pos small₂] at gate₂
    obtain ⟨r₁, p₁, cr₁, at₁⟩ := gate₁
    obtain ⟨r₂, p₂, cr₂, at₂⟩ := gate₂
    have lo₁ : LeaveOk e₁.state (Wall e₁ m₁ a) :=
      leave_ok A₁ (Wc := writable m₁ a) (B := 4384) (fun p hw hs => notStack A₁ (Or.inr hw) hs)
    have lo₂ : LeaveOk e₂.state (Wall e₂ m₂ a) :=
      leave_ok A₂ (Wc := writable m₂ a) (B := 4384) (fun p hw hs => notStack A₂ (Or.inr hw) hs)
    obtain ⟨f₁, tail₁, _⟩ := tail_small cr₁ at₁.next lo₁
    obtain ⟨f₂, tail₂, _⟩ := tail_small cr₂ at₂.next lo₂
    have eq := gateEvents_same (size := size) h₁ pub w agree
    have tailEq : pev e₁.base 9612 (S0 e₁.state) :: leaveTrace e₁.base 9616 (S0 e₁.state) 160 =
        pev e₂.base 9612 (S0 e₂.state) :: leaveTrace e₂.base 9616 (S0 e₂.state) 160 := by rw [pub.1, w.sp]
    refine ⟨f₁, f₂, _, p₁.1.walk tail₁, ?_⟩
    rw [eq, tailEq]
    exact p₂.1.walk tail₂
  · exact acceptedWrite_same h₁ h₂ A₁ A₂ pub agree big₁ big₂ g₁ g₂ measure₁ measure₂ small
      (fun h => small (same.mpr h))

/-- Exact public trace equality for the ARM64 two-pass deserializer. -/
theorem publicTrace : spec.PublicTrace machine := publicTrace_of_accepted acceptedTrace

end Ssz.ARM64.ssz_deserialize
