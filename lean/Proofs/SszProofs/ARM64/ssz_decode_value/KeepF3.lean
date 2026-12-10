import SszProofs.ARM64.ssz_decode_value.PathF3
import SszProofs.ARM64.ssz_decode_value.KeepFDefs

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall)
open Ssz.Proofs.Reference.CallSite.DecodeChild (childFuel)
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem exit41_keeping (he : entry m a) (A : Adm e m a) (j44 : J44K stB e m a) {v : Nat} {stf st : DState} {u : State}
    {evs : List Event} (core : Core e m a u evs) (hl : evs.length ≤ 128 + (nd m a).length * (Cb m a + 64))
    (pc : u.pc = e.base + BitVec.ofNat 64 7316) (p : PS e m a v stf (nd m a).length st u) (before : KeepsUnstored m a u st) : DoneKeeping e m a stB := by
  obtain ⟨u1, s1, c1, r1⟩ := ld_loc A core.ctx pc (by decide) i7316 rfl (by decide) (k := 184) (by omega)
  obtain ⟨u2, s2, c2, f2⟩ := step_cmp (ret := ret e) c1 r1.pc (by decide) i7320
  obtain ⟨u3, s3, c3, j3⟩ := step_bcond_taken (ret := ret e) (d := 7456) c2 f2.pc (by decide) i7324 (by decide)
    (by rw [f2.pstate, cs_iffF, r1.val, r1.other _ (by decide), p.x28, p.l184]; simp)
  have k3 : ∀ j, j ≠ 10#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [j3.regs, f2.regs, r1.other _ hj]
  have m3 : u3.mem = u.mem := by rw [j3.mem, f2.mem, r1.mem]
  have core3 := core.ext (s1.trans (s2.trans s3)) c3
    ((good_loc A (c := 184) (by omega) 7316 false).append ((good_pev1 A 7320).append (good_pev1 A 7324)))
    (keep_regs k3) (fun q _ => by rw [m3])
  exact j44 u3 _ v stf st core3 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    j3.pc (PSx.keep he A p (fun j hj => k3 j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun q _ => by rw [m3])
      (fun q _ => by rw [m3])) (before.mem_eq m3)

end
end Ssz.ARM64.ssz_decode_value
