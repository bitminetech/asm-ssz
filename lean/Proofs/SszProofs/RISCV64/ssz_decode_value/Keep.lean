import SszProofs.RISCV64.ssz_decode_value.PubA5
import SszProofs.Reference.DecodePadding

namespace Ssz.RISCV64.ssz_decode_value

open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.Proofs.Reference.DecodePadding (resultKeep keep_of_walk)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem resultKeep_of_exec {B : Nat} {e : Env} {m : Bytes} {a : Args}
    (he : entry m a) (hB : frameBytes * rank m a ≤ B) (hbound : B ≤ bound)
    (adm : AdmB B e m a) {f : Machine.Final} {run : Ssz.Contract.Run}
    (ex : (machineB B).exec e f run) :
    resultKeep m a (f.cpu.reg 10).toNat (fun p => f.cpu.mem.read8 p) := by
  obtain ⟨hfun, hk⟩ := decAllExact B m a he hB hbound
  obtain ⟨fuel, trace, hrun, hsail, hagree, _⟩ := ex
  have ex' : (machineB B).exec e f (Machine.project B e f.cpu trace) :=
    ⟨fuel, trace, hrun, hsail, hagree, rfl⟩
  have G := ((hfun e adm).2 f _ ex').1
  refine ⟨G.result, ?_⟩
  intro r hr hw
  obtain ⟨st, hst, _, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_reference m a he r hr
  apply keep_of_walk m a he hw r hr st hst
  intro p hV hlast
  apply hk e adm f _ ex' hw st hst p
  · intro hs
    exact (adm.stackApart p hs).2.2 (Or.inr ⟨hw, hV⟩)
  · have hwr := Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry m a he
    exact ((writeRegion_iff m a).mp hwr hw).2.1 p hV |>.1
  · exact hlast

end Ssz.RISCV64.ssz_decode_value
