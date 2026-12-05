import SszProofs.RISCV64.ssz_deserialize_size.VarCall

/-! `ssz_deserialize_size` on RISC-V: the general contract machine (`MachineL`) and `equal`. The
callee's statement at its bound (`decAll`) is derived from the decode path groups. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000

/-- The instruction bound: 120 instructions of its own and the callee's bound for 22 frames. -/
def stepBound (m : Bytes) (a : Args) : Nat := 120 + ssz_decode_value.stepsFor 22

/-- The RISC-V contract machine of `ssz_deserialize_size`: the general machine (`MachineL`). -/
def machine : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_deserialize_size args bound readable writable

theorem good_of {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    Good e.base e m a (pubOf e m a) := ⟨rfl, ent, adm, rfl⟩

/-- Every case of the run: a finished run whose status and size store are the reference's. -/
theorem outcome {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    ∃ c sz, RunOut e.base e m a (120 + ssz_decode_value.stepsFor 22) c sz ∧ Agrees m a c sz := by
  have g := good_of ent adm
  by_cases hp : (pubOf e m a).nScr ≤ (pubOf e m a).scr
  · by_cases h0 : (pubOf e m a).nSsz = 0
    · exact varCall g hp h0
    · by_cases hg : FixGo (pubOf e m a)
      · exact fixCall g hp h0 hg
      · exact ⟨_, _, (refOut g hp h0 hg).mono (by omega), agrees_ref g hp h0 hg⟩
  · exact ⟨_, _, (smallOut g (by omega)).mono (by omega), agrees_small g (by omega)⟩

/-- Section 8, all groups: from every admissible entry that meets the contract's entry
conditions, the modeled call terminates, and every run returns `BUFFER_TOO_SMALL` when the
scratch is too small, else the reference's status with `size` holding the size of the value;
it writes only `size` and the scratch, reads only readable or writable bytes, changes nothing
else outside its stack region, calls only `ssz_decode_value`, stays in 4384 stack bytes and
`stepBound` instructions, and returns under the LP64D ABI. -/
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  have adm' : Adm e m a := adm
  obtain ⟨c, sz, ⟨t, evs, hrun, hq, hlen, hcalls, E, hc, hsz, hun⟩, agr⟩ := outcome ent adm'
  refine ⟨?_, ?_⟩
  · obtain ⟨fn, ex, -⟩ := MachineL.exec_of_runCall adm' hrun
    exact ⟨fn, _, ex⟩
  · intro fn r ex
    obtain ⟨hf, hr⟩ := Machine.exec_unique ex hrun
    subst hr
    have fp : ∀ x ∈ Machine.accesses evs, Footprint.Ok bound e (readable m a) (writable m a) x := hq
    refine ⟨⟨?_, Footprint.writes_of fp, Footprint.reads_of fp, hun, fun _ p hp => hp.elim, ?_,
      Machine.stackUse_le _ _ _, ?_⟩, ?_⟩
    · show spec.result m a (t.reg 10).toNat (fun p => t.mem.read8 p)
      rw [res_iff ent]
      unfold Agrees at agr
      rcases hd : dsw m a with c' | n
      · rw [hd] at agr
        rw [hc]; exact agr.1
      · rw [hd] at agr
        exact ⟨by rw [hc]; exact agr.1, hsz n agr.2⟩
    · intro k hk
      have := hcalls k hk
      subst this; exact List.mem_singleton.mpr rfl
    · show evs.length ≤ 120 + ssz_decode_value.stepsFor 22
      exact hlen
    · show fn.cpu.pc = _ ∧ _
      rw [hf]
      exact ⟨E.pc, E.sp, E.saved⟩

end Ssz.RISCV64.ssz_deserialize_size
