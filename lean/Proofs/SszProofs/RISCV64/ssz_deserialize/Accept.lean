import SszProofs.RISCV64.ssz_deserialize.WriteEnd
import SszProofs.RISCV64.ssz_deserialize.WriteResult
import SszProofs.RISCV64.ssz_deserialize.CapacityRun

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.ssz_encode_value.E (St)
open Ssz.RISCV64.ssz_child_level (toNat_of)
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup)
open Ssz.Proofs.Reference.Frame (sameBytes_of_agree u64At_same)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {size J : Nat}
variable {xn : List (Addr × Addr)} {measure : CPU} {tr : List Event} {ec : Env}
variable (g : Good base e m a P) (C : CallFacts e m a P)
variable (hx : XN P xn) (O : Out base e m a P xn J measure tr ec)
include g C hx O

theorem capacityBefore {init : Memory} (hp : P.nScr ≤ P.scr) (h0 : P.nSsz = 0)
    (hz : ZeroPrefix measure.mem (zeroStart a P) (a.value + size) init)
    (hsize : writtenExtent m a = size) (hfit : a.value + size < 2 ^ 64) (h8 : 8 ≤ size) :
    u64At (writeMemory init (writeStores a P)) a.value = u64At m a.value := by
  have old := (outCapacity g hp h0 hx O).2.2.1
  rw [show (0x0 : Addr) = 0#64 from rfl, BitVec.add_zero] at old
  have oldU := ContractBridge.u64At_read64 (fun p => measure.mem.read8 p) measure.mem (fun _ => rfl) a.value
  rw [old, toNat_of (ssz_child_level.u64_lt m a.value)] at oldU
  rw [← oldU]
  apply u64At_same (sameBytes_of_agree _ (by omega))
  intro p h
  have hV : Within a.value (writtenExtent m a) p := by
    rw [hsize]
    exact within_sub (by omega) (by omega) h
  have hW : WriteLocal e m a (writeStores a P) := by
    unfold writeStores
    rw [ite_eq_left h0]
    exact varWritesLocal g C
  have hn : ¬(zeroStart a P ≤ p.toNat ∧ p.toNat < a.value + size) := by
    unfold zeroStart
    rw [ite_eq_left h0]
    unfold Within at h
    omega
  show (Ssz.RISCV64.Mem.writes init (writeStores a P)).read8 p = measure.mem.read8 p
  rw [writeLocal_value g hW init hV, hz p, ite_eq_right hn]

theorem runAccepted {s : CPU} {A : List Access} {n : Nat} {calls : List String}
    (hp : P.nScr ≤ P.scr)
    (pre : Seg base e.cpu.mem e.cpu 0 s 0 A n calls) (hPre : n ≤ 110 + ssz_decode_value.stepsFor 22)
    (qa : ∀ x ∈ A, Q e m a x) (qcs : ∀ c ∈ calls, c = "ssz_decode_value")
    (state : St base measure.mem 0x1ba2 (valueView (keepRegs e) a P size) (GateMem measure.mem) s)
    {oldNext : Nat} (old : TopSetup m (mcOf base e a P xn) a.type (a.scratch + 96) (slN P) (slN P + 32)
      (startOf m a) (countOf m a) 0 oldNext)
    {st : DState} (hmeas : measureWalk m a = .ok (st, size))
    (room : (root m a).sszSize = 0 → size ≤ u64At m a.value)
    (hGo : P.nSsz ≠ 0 → FixGo P)
    (gate : ∃ B k, k ≤ 8 ∧ (∀ x ∈ B, Q e m a x) ∧
      Ssz.RISCV64.ssz_encode_value.E.Run base measure.mem 0x1ba2 (valueView (keepRegs e) a P size) (GateMem measure.mem)
        0x1bbe (zeroView (valueView (keepRegs e) a P size) (zeroStart a P) (a.value + size)) (GateMem measure.mem) B k []) :
    ContractRun base e m a := by
  obtain ⟨u, B, k, hk, qb, clear, zu⟩ := clearFromGate g O state hmeas room gate
  have hSize := (measuredSize_fits g.ent hmeas room).1
  have hBound := (measuredIsWritable g hmeas room).2
  have hfixed : P.nSsz ≠ 0 → size = P.nMem := by
    intro h
    have h' : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by rwa [nrZ g]
    rw [← nrM g]
    exact Ssz.Proofs.Reference.DecodeEntry2.top_size_fixed m a.type _ _ _ h' st size hmeas
  obtain ⟨_, st', _, htop⟩ := measureToWrite g.ent hmeas
  obtain ⟨out, W, q, cs, nq, qw, qW, write, Owrite, top, entry, mode, pos, next⟩ :=
    writePass g C hx O zu rfl old hSize hBound hGo hfixed htop
  obtain ⟨t, R, j, hj, tail, QR, ends, status, tm⟩ :=
    writeEnd g C Owrite top hSize htop pos next
  have written : result m a 0 (fun p => out.mem.read8 p) := by
    apply writeResult g hp top hBound room hmeas htop entry mode Owrite.result
    · intro k hk hK
      have kb : k < 2 ^ 64 := by omega
      have hw : WriteLocal e m a (writeStores a P) := by
        unfold writeStores
        split
        · exact varWritesLocal g C
        · exact fixedWritesLocal g C
      show (⟨(Ssz.RISCV64.Mem.writes u.mem (writeStores a P)).read8 (addr k)⟩ : UInt8) = 0
      rw [writeLocal_zero g hw zu.mem hSize (by unfold addr; rwa [toNat_of kb])
        (by unfold addr; rwa [toNat_of kb])]
      rfl
    · intro h0
      have hvar : P.nSsz = 0 := by rw [rootRec g.ent, nrZ g] at h0; exact h0
      exact capacityBefore g C hx O hp hvar zu.mem hSize hBound (measuredSize_min g hvar hmeas)
  have full := (pre.trans clear).trans write
  obtain ⟨trace, hrun, acc, hlen, hc⟩ := full.done tail
  refine ⟨t, trace, by rw [hlen]; exact hrun, ?_, ?_, ?_, ends, ?_, ?_⟩
  · intro x h
    rw [show Machine.accesses trace = List.flatMap Prod.fst trace from rfl, acc] at h
    simp only [List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact qa x h
    · exact qb x h
    · exact qw x h
    · exact QR x h
  · have hE : size ≤ valueExtent m a := (measuredSize_fits g.ent hmeas room).2
    unfold stepBound
    rw [hlen]
    omega
  · intro c h
    simp only [hc, List.append_nil, List.mem_append] at h
    exact h.elim (qcs c) (qW c)
  · rw [status, tm]
    exact written
  · intro p hp hs
    rw [tm]
    exact Owrite.keep p hp hs

end

end Ssz.RISCV64.ssz_deserialize
