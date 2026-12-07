import SszProofs.ARM64.ssz_deserialize.WriteTop
import SszProofs.ARM64.ssz_deserialize.WriteFinish
import SszProofs.Reference.CallSiteDecodeTop2

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract
open Ssz.Contract Ssz.Contract.Deserialize Ssz.Contract.L0 Ssz.Contract.L2 Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.CallSite.DecodeTop Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : Args} {u t : State} {size : Nat}

/-- The assigned output span is disjoint from the decoder's input and private regions. -/
theorem write_disjoint (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (g : At89C e m a u) (z : Zeroed e m a u t size) (written : writtenExtent m a = size)
    (extent : size ≤ valueExtent m a) :
    ∀ p : Address, a.value ≤ p.toNat → p.toNat < a.value + size →
      ¬Ssz.Layout.Within (curN e.state) 16 p ∧ ¬Ssz.Layout.Within (slotN e.state) 32 p ∧
      ¬Ssz.Layout.Within (startN m a) (byteListCount m a.serialized) p ∧
      ¬sharedReads (writeBytes e m a t) (a.scratch + 96) a.type p := by
  have facts := he
  obtain ⟨_, b, _, _, _, _, valScratch, valDesc, valEnc, _, _, _, _⟩ := facts
  have boundEnc := b.2.2.2.1
  have ctx := write_ctx he A big g z written extent
  have desc := descSame_of_agree he.1 (write_inputs he A big g z extent (writeRoot m a)).1
  have need := big_size he big
  have sl := slotN_eq A
  have sp := room A
  have tb : textBytes = 10480 := rfl
  intro p low high
  have wr : writable m a p := Or.inl (by unfold Ssz.Layout.Within; rw [written]; exact ⟨low, high⟩)
  have noStack := notStack A (Or.inr wr)
  unfold Ssz.Layout.Apart Ssz.Contract.Deserialize.D at valDesc
  unfold Ssz.Layout.Apart at valEnc valScratch
  refine ⟨fun hc => noStack (cur_stack A hc), ?_, ?_, ?_⟩
  · intro h
    apply noStack
    unfold Ssz.Layout.Within at h
    rw [stack_iff A]
    omega
  · unfold Ssz.Layout.Within startN
    omega
  · intro h
    rcases h with d | h | s | z
    · change Ssz.Layout.Within a.type (descriptorAt (writeBytes e m a t) a.type).size p at d
      rw [desc.size] at d
      unfold Ssz.Layout.Within at d
      omega
    · unfold Ssz.Layout.Within at h
      omega
    · rw [ctx.2.2.2.1] at s
      unfold Ssz.Layout.Within at s
      omega
    · rw [ctx.2.2.2.2] at z
      apply A.dataApart p wr
      left
      unfold Ssz.Layout.Within at z ⊢
      rw [tb]
      omega

abbrev writeCallPC (m : Bytes) (a : Args) : Nat :=
  if (rootNode m a.type).sszSize = 0 then 8304 else 8264

abbrev writeBL (m : Bytes) (a : Args) : BitVec 64 :=
  if (rootNode m a.type).sszSize = 0 then 0xfffffffffffff3e0#64 else 0xfffffffffffff408#64

/-- Exact events before the second decoder call, in either slot mode. -/
def writePrepEvents (base : BitVec 64) (state : State) (sszSize : Nat) : List Event :=
  writeHeadEvents base (S0 state) (cA state) (rB state) (nodeA state) ++
  dispatchEvents base (S0 state) sszSize (kindW state) ++
  if sszSize = 0 then writeVariableEvents base (S0 state) else writeFixedEvents base (S0 state) (nodeA state)

/-- The successful preparation reaches a writing BL with its exact call memory. -/
theorem goto_write (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) (z : Zeroed e m a u t size)
    {st : DState} (h : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st, size)) :
    ∃ w f L, Seg e.base e.sha (ret e) t f L ∧
      L = writePrepEvents e.base e.state (rootNode m a.type).sszSize ∧ L.length ≤ 29 ∧ GoodH e m a L ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) f ∧
      AtCall e.base e.state w f (writeCallPC m a) (writeCallMem e.state t.mem (writeRoot m a)) ∧
      f.readReg64 (.gpr 25#5) = rZ e.state ∧ f.readReg64 (.gpr 24#5) = kindW e.state ∧
      f.readReg64 (.gpr 19#5) = cA e.state ∧ f.readReg64 (.gpr 20#5) = nodeA e.state := by
  obtain ⟨hstate, hp, ch, hw⟩ := write_head_trace he A big c z
  obtain ⟨dstate, dp, cd, dpc, dm, dk⟩ := write_dispatch_trace he A ch hw h
  by_cases variableRoot : (rootNode m a.type).sszSize = 0
  · rw [if_pos variableRoot] at dpc
    obtain ⟨w, f, cp, cf, ac, x25⟩ := write_variable_slot_trace A cd hw dpc dm dk
    obtain ⟨sg, len, good⟩ := good_of_pcTrace ((hp.trans dp).trans cp)
    refine ⟨w, f, _, sg, ?_, by omega, good, cf, by simpa [writeCallPC, writeRoot, variableRoot, writeCallMem] using ac, x25⟩
    simp only [writePrepEvents, variableRoot, if_pos, List.append_assoc]
  · rw [if_neg variableRoot] at dpc
    obtain ⟨w, f, cp, cf, ac, x25⟩ := write_fixed_slot_trace he A cd hw dpc dm dk
    obtain ⟨sg, len, good⟩ := good_of_pcTrace ((hp.trans dp).trans cp)
    refine ⟨w, f, _, sg, ?_, by omega, good, cf, by simpa [writeCallPC, writeRoot, variableRoot, writeCallMem] using ac, x25⟩
    simp only [writePrepEvents, if_neg variableRoot, List.append_assoc]

/-- The bounded decoder runs at the write site and returns the reference verdict. -/
theorem run_write_call_trace (hD : DecodeEq) (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (g : At89C e m a u) (z : Zeroed e m a u t size)
    (ct : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t)
    {stMeasure stWrite : DState}
    (hMeasure : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (stMeasure, size))
    (hWrite : deTopWalk (DD m a) m a.value (startN m a) (byteListCount m a.serialized) = .ok (stWrite, size))
    (written : writtenExtent m a = size) (extent : size ≤ valueExtent m a) :
    let room := topRoom (DD m a) size
    ∃ callState f Lpre Lcall w,
      Seg e.base e.sha (ret e) t callState Lpre ∧
      Lpre = writePrepEvents e.base e.state (rootNode m a.type).sszSize ∧ Lpre.length ≤ 29 ∧ GoodH e m a Lpre ∧
      AtCall e.base e.state w callState (writeCallPC m a) (writeCallMem e.state t.mem (writeRoot m a)) ∧
      (callState.readReg64 (.gpr 25#5) = rZ e.state ∧ callState.readReg64 (.gpr 24#5) = kindW e.state ∧
        callState.readReg64 (.gpr 19#5) = cA e.state ∧ callState.readReg64 (.gpr 20#5) = nodeA e.state) ∧
      DecodeValue.entry (fun p => callState.mem.read8 p) (dArgsFor m a e.state room) ∧
      (∀ p, DecodeValue.writable (fun q => callState.mem.read8 q) (dArgsFor m a e.state room) p →
        Ssz.Layout.Within (curN e.state) 16 p ∨ Ssz.Layout.Within a.value size p) ∧
      Ssz.ARM64.ssz_decode_value.bmachine.admissible
        (calleeEnv e.base e.sha (.bl (writeBL m a)) callState
          (Ssz.ARM64.ssz_decode_value.levelStack (fun p => callState.mem.read8 p) (dArgsFor m a e.state room)))
        (fun p => callState.mem.read8 p) (dArgsFor m a e.state room) ∧
      Seg e.base e.sha (ret e) callState f (mkEvent e.sha (.bl (writeBL m a)) callState :: Lcall) ∧
      DOutFor e m a room callState f (writeCallPC m a) (mkEvent e.sha (.bl (writeBL m a)) callState) Lcall ∧
      DWalk e.base e.sha 0
        (calleeEnv e.base e.sha (.bl (writeBL m a)) callState
          (Ssz.ARM64.ssz_decode_value.levelStack (fun p => callState.mem.read8 p) (dArgsFor m a e.state room))).state f Lcall := by
  dsimp only
  obtain ⟨w, s, L, walk, exactEvents, len, good, cs, ac, x25⟩ := goto_write he A big ct z hMeasure
  have ts := write_top_setup he A big g z written extent
  have ctx := write_ctx he A big g z written extent
  have bound := he.2.2.2.2.2.1
  obtain ⟨entC, _, rd, wr⟩ := top_write ts ctx.2.1 stWrite size hWrite (by omega) he.2.2.2.1
    (write_disjoint he A big g z written extent)
  have rd' : ∀ p, DecodeValue.writable (writeBytes e m a t) (dArgsFor m a e.state (topRoom (DD m a) size)) p →
      Ssz.Layout.Within (curN e.state) 16 p ∨ writable m a p := by
    intro p hp
    exact (wr p hp).imp id (fun hw => Or.inl (by rwa [written]))
  have ha := (descSame_of_agree he.1 (write_inputs he A big g z extent (writeRoot m a)).1).size
  have plain : QPlain (writeCallPC m a) := by
    unfold writeCallPC
    split <;> decide
  have instruction : instrAt (writeCallPC m a) = some (.bl (writeBL m a)) := by
    unfold writeCallPC writeBL
    split
    · exact i8304
    · exact i8264
  have target : BitVec.ofNat 64 (writeCallPC m a) + writeBL m a = BitVec.ofNat 64 5200 := by
    unfold writeCallPC writeBL
    split <;> decide
  have hm : (fun p => s.mem.read8 p) = writeBytes e m a t := by funext p; rw [ac.mem]
  obtain ⟨f, evs, seg, out, calleeWalk⟩ := call_d_for hD he A big cs ac plain instruction target
    (by rw [hm]; exact entC) (by rw [hm]; exact rd) (by rw [hm]; exact rd')
    (by rw [hm]; exact ctx.2.2.2.1) (by rw [hm]; exact ctx.2.2.2.2) (by rw [hm]; exact ha)
    (by rw [hm]; exact bc_top ts entC)
  have adm := call_adm_for (decoderRoom := topRoom (DD m a) size) he A big cs ac target
    (by rw [hm]; exact rd) (by rw [hm]; exact rd')
    (by rw [hm]; exact ctx.2.2.2.1) (by rw [hm]; exact ctx.2.2.2.2) (by rw [hm]; exact ha)
    (by rw [hm]; exact bc_top ts entC)
  exact ⟨s, f, L, evs, w, walk, exactEvents, len, good, ac, x25, by rw [hm]; exact entC,
    by rw [hm]; exact wr, adm, seg, out, calleeWalk⟩

/-- The bounded decoder runs at the write site and returns the reference verdict. -/
theorem run_write_call (hD : DecodeEq) (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (g : At89C e m a u) (z : Zeroed e m a u t size)
    (ct : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t)
    {stMeasure stWrite : DState}
    (hMeasure : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (stMeasure, size))
    (hWrite : deTopWalk (DD m a) m a.value (startN m a) (byteListCount m a.serialized) = .ok (stWrite, size))
    (written : writtenExtent m a = size) (extent : size ≤ valueExtent m a) :
    let room := topRoom (DD m a) size
    ∃ callState f Lpre Lcall w,
      Seg e.base e.sha (ret e) t callState Lpre ∧ Lpre.length ≤ 29 ∧ GoodH e m a Lpre ∧
      AtCall e.base e.state w callState (writeCallPC m a) (writeCallMem e.state t.mem (writeRoot m a)) ∧
      (callState.readReg64 (.gpr 25#5) = rZ e.state ∧ callState.readReg64 (.gpr 24#5) = kindW e.state ∧
        callState.readReg64 (.gpr 19#5) = cA e.state ∧ callState.readReg64 (.gpr 20#5) = nodeA e.state) ∧
      DecodeValue.entry (fun p => callState.mem.read8 p) (dArgsFor m a e.state room) ∧
      (∀ p, DecodeValue.writable (fun q => callState.mem.read8 q) (dArgsFor m a e.state room) p →
        Ssz.Layout.Within (curN e.state) 16 p ∨ Ssz.Layout.Within a.value size p) ∧
      Ssz.ARM64.ssz_decode_value.bmachine.admissible
        (calleeEnv e.base e.sha (.bl (writeBL m a)) callState
          (Ssz.ARM64.ssz_decode_value.levelStack (fun p => callState.mem.read8 p) (dArgsFor m a e.state room)))
        (fun p => callState.mem.read8 p) (dArgsFor m a e.state room) ∧
      Seg e.base e.sha (ret e) callState f (mkEvent e.sha (.bl (writeBL m a)) callState :: Lcall) ∧
      DOutFor e m a room callState f (writeCallPC m a) (mkEvent e.sha (.bl (writeBL m a)) callState) Lcall ∧
      DWalk e.base e.sha 0
        (calleeEnv e.base e.sha (.bl (writeBL m a)) callState
          (Ssz.ARM64.ssz_decode_value.levelStack (fun p => callState.mem.read8 p) (dArgsFor m a e.state room))).state f Lcall := by
  dsimp only
  obtain ⟨s, f, Lpre, Lcall, w, walk, _, len, good, ac, regs, centry, cw, cadm, step, out, callee⟩ :=
    run_write_call_trace hD he A big g z ct hMeasure hWrite written extent
  exact ⟨s, f, Lpre, Lcall, w, walk, len, good, ac, regs, centry, cw, cadm, step, out, callee⟩

end
end Ssz.ARM64.ssz_deserialize
