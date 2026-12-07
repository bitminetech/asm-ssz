import SszProofs.RISCV64.ssz_serialize_size.Ok
import SszProofs.Reference.EncodeComposes

/-! `ssz_serialize_size` on RISC-V: the general contract machine (`MachineL`) and `equal`
from the callee's statement `EncEq` (`equal_of`). -/

namespace Ssz.RISCV64.ssz_serialize_size

open Crypto.RISCV64
open Ssz.Contract.SerializeSize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)

local notation "ofN" => BitVec.ofNat 64

/-- The instruction bound: 84 instructions of its own and the callee's bound. -/
def stepBound (m : Bytes) (a : Args) : Nat := 84 + ssz_encode_value.stepsFor (lenTop m a) (lvTop m a)

/-- The RISC-V contract machine of `ssz_serialize_size`: the general machine (`MachineL`). -/
def machine : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_serialize_size args bound readable writable

theorem good_of {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    Good e.base e m a (pubOf e m a) := ⟨rfl, ent, adm, rfl⟩

/-- The scratch check of the code is the contract's. -/
theorem need_eq {m : Bytes} {a : Args} (ent : entry m a) : scratchNeed m a.type = nScr m a := by
  have hr := ent.1.1.2.2.2.2.2.2.2.1
  unfold scratchNeed rootNode; simp only [Descriptor.node?, if_pos hr, Option.getD_some]; rfl

/-- Section 8, all groups, from the callee's statement: from every admissible entry that
meets the contract's entry conditions, the modeled call terminates, and every run returns
`BUFFER_TOO_SMALL` when the scratch is too small, else `SSZ_OK` with `size` holding 24 plus
the encoding length; writes only `size` and the scratch, reads only readable or writable
bytes, changes nothing else outside its stack region, calls only `ssz_encode_value`, stays
in 1872 stack bytes and `stepBound` instructions, and returns under the LP64D ABI. -/
theorem equal_of (hEq : EncEq) : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  have adm' : Adm e m a := adm
  have g := good_of ent adm'
  have V := pubv g
  by_cases hp : (pubOf e m a).nScr ≤ (pubOf e m a).scr
  · have W := wordFacts g hp
    obtain ⟨bytes, ok, CF⟩ := callee g W hp
    have hr := ent.1.1.2.2.2.2.2.2.2.1
    have hbig : ¬scratchSize m a.scratch < (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch := by
      have := need_eq ent
      rw [Ssz.Proofs.Reference.EncodeWalk.scratchNeed_eq m a.type hr] at this
      rw [this]; unfold scratchSize
      have h1 := V.2.2.2.2.1; have h2 := V.2.2.2.2.2.1
      unfold scr at h1; omega
    have hlenT : lenTop m a = bytes.size := by unfold lenTop; rw [CF.walkB]
    cases ok with
    | true =>
      obtain ⟨t, evs, hrun, hq, hlen, hcalls, E, t10, hsz, hun⟩ := runOk hEq g hp CF rfl
      refine ⟨?_, ?_⟩
      · obtain ⟨fn, ex, -⟩ := MachineL.exec_of_runCall adm' hrun
        exact ⟨fn, _, ex⟩
      · intro fn r ex
        obtain ⟨hf, hr'⟩ := Machine.exec_unique ex hrun
        subst hr'
        have fp : ∀ x ∈ Machine.accesses evs, Footprint.Ok bound e (readable m a) (writable m a) x := hq
        have st0 : (t.reg 10).toNat = 0 := by rw [t10]; rfl
        refine ⟨⟨?_, Footprint.writes_of fp, Footprint.reads_of fp, hun, fun _ p hp => hp.elim, ?_,
          Machine.stackUse_le _ _ _, ?_⟩, ?_⟩
        · show spec.result m a (t.reg 10).toNat (fun p => t.mem.read8 p)
          rw [Ssz.Proofs.Reference.EncodeComposes.serializeSize_iff_walk m a ent, st0]
          unfold Ssz.Reference.serializeSizeWalk
          rw [if_neg hbig, CF.walk]
          exact ⟨rfl, by rw [Nat.add_comm]; exact hsz⟩
        · intro c hc
          have := hcalls c hc
          subst this; exact List.mem_singleton.mpr rfl
        · show evs.length ≤ 84 + ssz_encode_value.stepsFor (lenTop m a) (lvTop m a)
          rw [hlenT]; exact hlen
        · show fn.cpu.pc = _ ∧ _
          rw [hf]
          exact ⟨E.pc, E.sp, E.saved⟩
    | false =>
      obtain ⟨t, evs, hrun, hq, hlen, hcalls, E, t10, hun⟩ := runRefuse hEq g hp CF rfl
      refine ⟨?_, ?_⟩
      · obtain ⟨fn, ex, -⟩ := MachineL.exec_of_runCall adm' hrun
        exact ⟨fn, _, ex⟩
      · intro fn r ex
        obtain ⟨hf, hr'⟩ := Machine.exec_unique ex hrun
        subst hr'
        have fp : ∀ x ∈ Machine.accesses evs, Footprint.Ok bound e (readable m a) (writable m a) x := hq
        refine ⟨⟨?_, Footprint.writes_of fp, Footprint.reads_of fp, hun, fun _ p hp => hp.elim, ?_,
          Machine.stackUse_le _ _ _, ?_⟩, ?_⟩
        · show spec.result m a (t.reg 10).toNat (fun p => t.mem.read8 p)
          rw [Ssz.Proofs.Reference.EncodeComposes.serializeSize_iff_walk m a ent]
          unfold Ssz.Reference.serializeSizeWalk
          rw [if_neg hbig, CF.walk]
          exact t10
        · intro c hc
          have := hcalls c hc
          subst this; exact List.mem_singleton.mpr rfl
        · show evs.length ≤ 84 + ssz_encode_value.stepsFor (lenTop m a) (lvTop m a)
          rw [hlenT]; exact hlen
        · show fn.cpu.pc = _ ∧ _
          rw [hf]
          exact ⟨E.pc, E.sp, E.saved⟩
  · obtain ⟨t, evs, hrun, hq, hlen, hcalls, E, t10, tm⟩ := runSmall g (by omega)
    refine ⟨?_, ?_⟩
    · obtain ⟨fn, ex, -⟩ := MachineL.exec_of_runCall adm' hrun
      exact ⟨fn, _, ex⟩
    · intro fn r ex
      obtain ⟨hf, hr⟩ := Machine.exec_unique ex hrun
      subst hr
      have fp : ∀ x ∈ Machine.accesses evs, Footprint.Ok bound e (readable m a) (writable m a) x := hq
      have F := facts ent adm'
      refine ⟨⟨?_, Footprint.writes_of fp, Footprint.reads_of fp, ?_, fun _ p hp => hp.elim, ?_,
        Machine.stackUse_le _ _ _, ?_⟩, ?_⟩
      · show spec.result m a (t.reg 10).toNat (fun p => t.mem.read8 p)
        show result m a _ _
        unfold result
        rw [if_pos (by
          rw [need_eq ent]; unfold scratchSize
          have h1 := V.2.2.2.2.1; have h2 := V.2.2.2.2.2.1
          unfold scr at h1; omega), t10]
        rfl
      · intro p _ hs
        have hs' : ¬Machine.stack bound e p := hs
        show t.mem.read8 p = m p
        rw [tm, Ssz.RISCV64.FrameMacros.enter_read8 _ _ (by have := F.sp; unfold bound at this; omega) p ?_,
          adm'.memory]
        intro h; apply hs'
        unfold Ssz.RISCV64.FrameMacros.InTop at h; unfold Machine.stack bound; omega
      · intro c hc
        have hc' : c ∈ Machine.calls e.base evs := hc
        rw [g.base, hcalls] at hc'; simp at hc'
      · show evs.length ≤ 84 + _; omega
      · show fn.cpu.pc = _ ∧ _
        rw [hf]
        exact ⟨E.pc, E.sp, E.saved⟩

end Ssz.RISCV64.ssz_serialize_size
