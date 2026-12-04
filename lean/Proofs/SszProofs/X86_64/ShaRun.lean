import SszProofs.X86_64.Exec
import Proofs.X86_64.NativeSafety
import Proofs.X86_64.TraceLength

/-! One call of `crypto_sha256` inside a run of the linked machine: the asm-crypto
serial contract, its exact data accesses (`callEvents`), its stack depth, and its
shape for `closes` (no `call`, one `ret` at the end). -/
namespace Ssz.X86_64.Machine

open X86 Ssz.X86_64 Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)

theorem accessOf_of_some {i : Instr} {s : Cpu} {a : List DataAccess} (h : dataAccesses i s = some a) :
    accessOf i s = a := by
  unfold accessOf; rw [h]

/-- The observed accesses of an asm-crypto execution are the projected accesses. -/
theorem observed_accessList {base : Val} {s out : Cpu} {events : List Crypto.X86_64.Event}
    (run : ObservedExecution base s events out) :
    accessList (observe s (events.map fun e => e.2.1)) = events.flatMap fun e => e.2.2 := by
  induction run with
  | nil => rfl
  | @cons s next out i accesses tail fetched executed observed rest ih =>
    have eq : X86.step i s = next := by
      cases stopped : s.stopped with
      | true => simp [stepLoaded, stopped, guard] at executed
      | false => simpa [stepLoaded, stopped, guard, fetched] using executed
    simp only [List.map_cons, observe, eq]
    simp only [accessList, List.flatMap_cons] at ih ⊢
    rw [ih, accessOf_of_some observed]

theorem observe_rsp : ∀ (instrs : List Instr) (s : Cpu),
    (observe s instrs).map (fun x => x.1.regs.get .rsp) = stackTrace instrs s
  | [], _ => rfl
  | i :: rest, s => by
    change s.regs.get .rsp :: (observe (X86.step i s) rest).map (fun x => x.1.regs.get .rsp) =
      s.regs.get .rsp :: stackTrace rest (X86.step i s)
    rw [observe_rsp rest]

theorem observe_instr : ∀ (instrs : List Instr) (s : Cpu), (observe s instrs).map Prod.snd = instrs
  | [], _ => rfl
  | i :: rest, s => by simp [observe, observe_instr rest]

theorem calls_none (link : Link) (obs : List (Cpu × Instr)) (h : ∀ x ∈ obs, isCall x.2 = false) :
    calls link obs = [] := by
  simp only [calls, List.filterMap_eq_nil_iff]
  intro x hx
  have := h x hx
  unfold callName
  unfold isCall at this
  split <;> simp_all

theorem scalar_not_call {i : Instr} (h : ScalarLeaf i) : isCall i = false := by
  obtain ⟨form, eq⟩ := h
  unfold isCall
  rw [eq]
  cases form <;> rfl

/-- One SHA-256 call from a `CallerEntry` at `link.sha`, as a part of a linked run. -/
structure ShaPart (link : Link) (c out : Cpu) (message : Crypto.Reference.ByteList)
    (trace : List (Val × Instr)) : Prop where
  run : Ssz.X86_64.Run link c trace out
  result : CallResult c out message
  count : trace.length = callSteps message.bytes.size
  closes : ∀ d rest, Machine.closes (d + 1) (trace ++ rest) = Machine.closes d rest
  accesses : accessList (observe c (trace.map Prod.snd)) = (callEvents link.sha c message).flatMap fun e => e.2.2
  depth : ∀ x ∈ observe c (trace.map Prod.snd), ∃ used ≤ 504, x.1.regs.get .rsp = c.regs.get .rsp - BitVec.ofNat 64 used
  noCalls : calls link (observe c (trace.map Prod.snd)) = []

theorem sha_part {link : Link} (valid : link.Valid) {c : Cpu} {message : Crypto.Reference.ByteList} {extent : Nat}
    (entry : CallerEntry link.sha c message extent) : ∃ out trace, ShaPart link c out message trace := by
  obtain ⟨out, trace, _, sc⟩ := sha256_serial_contract entry
  obtain ⟨out', -, -, observed⟩ := sha256_observed link.sha c message extent entry
  obtain ⟨events, obsRun, proj, -⟩ := sc.executed.observe
  have len := callEvents_length link.sha c message
  have otherLen := (congrArg List.length proj).trans sc.count
  simp only [List.length_map] at otherLen
  obtain ⟨rfl, rfl⟩ := observed.unique obsRun (len.trans otherLen.symm)
  have instrs : (trace.map Prod.snd) = (callEvents link.sha c message).map (fun e => e.2.1) := by
    rw [← proj, List.map_map]; rfl
  refine ⟨_, trace, ⟨lift_sha valid sc.executed, sc.toCallResult, sc.count, ?_, ?_, ?_, ?_⟩⟩
  · intro d rest
    apply closes_callee d trace rest
    · intro h; subst h; have := sc.count; simp only [List.length_nil, callSteps] at this; omega
    · intro e he; exact scalar_not_call (sc.scalar e he)
    · exact sc.beforeReturn
    · exact sc.last
  · rw [instrs]; exact observed_accessList observed
  · intro x hx
    have hrsp : x.1.regs.get .rsp ∈ stackTrace (trace.map Prod.snd) c := by
      rw [← observe_rsp]; exact List.mem_map_of_mem hx
    exact sc.stackBound _ hrsp
  · apply calls_none
    intro x hx
    have : x.2 ∈ trace.map Prod.snd := by
      rw [← observe_instr (trace.map Prod.snd) c]; exact List.mem_map_of_mem hx
    obtain ⟨e, he, h⟩ := List.mem_map.mp this
    rw [← h]
    exact scalar_not_call (sc.scalar e he)

end Ssz.X86_64.Machine
