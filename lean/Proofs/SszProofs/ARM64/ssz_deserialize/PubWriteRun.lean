import SszProofs.ARM64.ssz_deserialize.PubWriteZero
import SszProofs.ARM64.ssz_deserialize.PubWritePost

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.CallSite.DecodeTop (topRoom)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

def writeZeroEvents (e : Env) (m : Bytes) (a : Args) (size : Nat) : List Event :=
  gateEvents e.base (S0 e.state) (nodeA e.state) (rZ e.state) (rootNode m a.type).sszSize (u64At m a.value) size ++
  clearEvents e.base (S0 e.state) (zeroFrom m a) a.value size

def writeEndEvents (e : Env) (m : Bytes) (a : Args) : List Event :=
  writeReturnEvents e.base (S0 e.state) (cA e.state) (nodeA e.state) (kindW e.state) (rootNode m a.type).sszSize ++
  leaveTrace e.base 8368 (S0 e.state) 160

def writeTrace (e : Env) (m : Bytes) (a : Args) (size : Nat) (s : State) (L : List Event) : List Event :=
  writeZeroEvents e m a size ++ (writePrepEvents e.base e.state (rootNode m a.type).sszSize ++
    ((mkEvent e.sha (.bl (writeBL m a)) s :: L) ++ writeEndEvents e m a))

structure AcceptedWriteRun (e : Env) (m : Bytes) (a : Args) (size : Nat)
    (u t s f final : State) (L : List Event) : Prop where
  zero : Zeroed e m a u t size
  written : writtenExtent m a = size
  extent : size ≤ valueExtent m a
  pc : s.pc = e.base + BitVec.ofNat 64 (writeCallPC m a)
  sp : s.sp = S0 e.state
  mem : s.mem = writeCallMem e.state t.mem (writeRoot m a)
  entryC : Ssz.Contract.DecodeValue.entry (fun p => s.mem.read8 p) (dArgsFor m a e.state (topRoom (DD m a) size))
  admC : ssz_decode_value.bmachine.admissible
    (calleeEnv e.base e.sha (.bl (writeBL m a)) s
      (ssz_decode_value.levelStack (fun p => s.mem.read8 p) (dArgsFor m a e.state (topRoom (DD m a) size))))
    (fun p => s.mem.read8 p) (dArgsFor m a e.state (topRoom (DD m a) size))
  callee : DWalk e.base e.sha 0
    (calleeEnv e.base e.sha (.bl (writeBL m a)) s
      (ssz_decode_value.levelStack (fun p => s.mem.read8 p) (dArgsFor m a e.state (topRoom (DD m a) size)))).state f L
  walk : Walk e.base e.sha (ret e) u final (writeTrace e m a size s L)

theorem acceptedWriteRun {e : Env} {m : Bytes} {a : Args} {u : State} {size : Nat} {st : DState}
    (dec : DecodeEq) (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (g : At89C e m a u)
    (measure : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st, size))
    (fits : ¬((rootNode m a.type).sszSize = 0 ∧ u64At m a.value < size)) :
    ∃ t s f final L, AcceptedWriteRun e m a size u t s f final L := by
  obtain ⟨_, stWrite, _, write⟩ := measureToWrite he measure
  obtain ⟨written, extent⟩ := measuredSize_fits he measure (fun var => Nat.le_of_not_gt (fun h => fits ⟨var, h⟩))
  obtain ⟨t, zero, ct, z⟩ := zero_after_measure_trace he A g measure fits
  obtain ⟨s, f, P, L, pre, setup, prepEq, _, _, ac, regs, ent, wr, adm, call, out, w⟩ :=
    run_write_call_trace dec he A big g z ct measure write written extent
  obtain ⟨final, tail⟩ := writePost he A big g z written extent write ac regs wr out
  refine ⟨t, s, f, final, L, z, written, extent, ac.pc, ac.sp, ac.mem, ent, adm, w, ?_⟩
  unfold writeTrace
  rw [← prepEq]
  exact zero.walk (setup.walk (call.walk tail))

end Ssz.ARM64.ssz_deserialize
