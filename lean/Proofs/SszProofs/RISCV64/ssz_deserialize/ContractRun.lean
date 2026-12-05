import SszProofs.RISCV64.ssz_deserialize.Measure
import SszProofs.RISCV64.ssz_deserialize.WriteReference

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.Contract.L2 (scratchNeed)
open Ssz.RISCV64 (runCall)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.SailRun (Placed)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A finished native run supplies the complete deserializer result and frame. -/
def ContractRun (base : Addr) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∃ out trace, runCall base e.cpu 0 trace.length = some (out, trace) ∧
    (∀ x ∈ Machine.accesses trace, Q e m a x) ∧ trace.length ≤ stepBound m a ∧
    (∀ c ∈ Machine.calls base trace, c = "ssz_decode_value") ∧ Ends e out ∧
    result m a (out.reg 10).toNat (fun p => out.mem.read8 p) ∧
    ∀ p, ¬writable m a p → ¬Machine.stack bound e p → out.mem.read8 p = m p

theorem knownRun_contract {base : Addr} {e : Env} {m : Bytes} {a : Args} {L c : Nat} {sz : Option Nat}
    (h : RunOut base e m a L c sz) (hlen : L ≤ stepBound m a)
    (hres : ∀ after, result m a c after) : ContractRun base e m a := by
  obtain ⟨out, trace, run, acc, n, calls, ret, status, _, keep⟩ := h
  have r := hres (fun p => out.mem.read8 p)
  rw [← status] at r
  exact ⟨out, trace, run, acc, n.trans hlen, calls, ret, r, keep⟩

theorem run_of_small {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    (g : Good base e m a P) (small : P.scr < P.nScr) : ContractRun base e m a := by
  have hsmall := smallOut g small
  apply knownRun_contract hsmall (by unfold stepBound; omega)
  intro after
  unfold result
  have hs : scratchSize m a.scratch < scratchNeed m a.type := by
    rw [Ssz.Proofs.Reference.DecodeWalk.scratchNeed_eq m a.type g.ent.1.2.2.2.2.2.2.2.1,
      nrS g, scrSz g]
    exact small
  rw [ite_eq_left hs]
  rfl

theorem run_of_measureError {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {c : Nat}
    (g : Good base e m a P) (room : P.nScr ≤ P.scr)
    (measureError : measureWalk m a = .error c)
    (run : RunOut base e m a (120 + ssz_decode_value.stepsFor 22) c none) : ContractRun base e m a := by
  apply knownRun_contract run (by unfold stepBound; omega)
  intro after
  unfold result
  have hs : ¬scratchSize m a.scratch < scratchNeed m a.type := by
    rw [Ssz.Proofs.Reference.DecodeWalk.scratchNeed_eq m a.type g.ent.1.2.2.2.2.2.2.2.1]
    exact scrOk g room
  have ht := Ssz.Proofs.Reference.DecodeStores.topComposes m a.type 0 (startOf m a) (countOf m a)
    g.ent.1 (encodingFits g.ent)
  rw [ite_eq_right hs]
  have hr : reference m a = .error c := by
    unfold reference
    exact (ht.1 c).mpr measureError
  rw [hr]

theorem guarantees_of_contractRun {base : Addr} {e : Env} {m : Bytes} {a : Args}
    (hb : e.base = base) (adm : machine.admissible e m a) (h : ContractRun base e m a) :
    (∃ f run, machine.exec e f run) ∧
    ∀ f run, machine.exec e f run → spec.Guarantees .riscv64 stepBound (machine.stack e) m a run ∧
      machine.returned e f := by
  subst base
  obtain ⟨out, trace, run, acc, n, calls, ret, result, keep⟩ := h
  constructor
  · obtain ⟨f, ex, _⟩ := MachineL.exec_of_runCall adm run
    exact ⟨f, _, ex⟩
  · intro f witness he
    obtain ⟨final, eq⟩ := Machine.exec_unique he run
    subst witness
    refine ⟨⟨result, Footprint.writes_of acc, Footprint.reads_of acc, keep, ?_, ?_, ?_, n⟩, ?_⟩
    · intro _ _ h
      exact False.elim h
    · intro c hc
      show c ∈ ["ssz_decode_value"]
      exact List.mem_singleton.mpr (calls c hc)
    · exact Machine.stackUse_le _ _ _
    · show f.cpu.pc = _ ∧ _
      rw [final]
      exact ⟨ret.pc, ret.sp, ret.saved⟩

end Ssz.RISCV64.ssz_deserialize
