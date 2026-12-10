import SszProofs.RISCV64.ssz_serialize.Whole
import SszProofs.Reference.EncodeComposes

/-! `ssz_serialize` on RISC-V: the general contract machine (`MachineL`) and `equal` from
the callee's statement `ssz_encode_value.EncAll` (`equal_of`). -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (Event runCall)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The instruction bound: 101 instructions of its own and the callee's bound twice. -/
def stepBound (m : Bytes) (a : Args) : Nat := 101 + 2 * ssz_encode_value.stepsFor (lenTop m a) (lvTop m a)

/-- The RISC-V contract machine of `ssz_serialize`: the general machine (`MachineL`). -/
def machine : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_serialize args bound readable writable

theorem good_of {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    Good e.base e m a (pubOf e m a) := ⟨rfl, ent, adm, rfl⟩

/-- The scratch check of the code is the contract's. -/
theorem need_eq {m : Bytes} {a : Args} (ent : entry m a) : scratchNeed m a.type = nScr m a := by
  have hr := ent.1.1.2.2.2.2.2.2.2.1
  unfold scratchNeed rootNode; simp only [Descriptor.node?, if_pos hr, Option.getD_some]; rfl

/-- The uniform data of the code before the first call. -/
theorem okData (base : Addr) (a : Args) (P : Pub) (hp : P.nScr ≤ P.scr) :
    ∃ A1 n1, n1 ≤ 64 ∧ ∀ e m, Good base e m a P →
      RQ base e m a 0x1440 [] (view0 a e.cpu) 0x14e2 (WL base e a P) (viewJ a P) A1 n1 := by
  obtain ⟨A1, n1, hn, H⟩ := okRun base a P hp
  exact ⟨A1, n1, hn, fun e m g => H e m g⟩

/-- The uniform data of the block between the calls, `serialized` large enough. -/
theorem midOkData (base : Addr) (a : Args) (P : Pub) (len osz : Nat) (hl : len ≤ 2 ^ 56) (ho : osz < 2 ^ 64)
    (hs : len + 24 ≤ osz) :
    ∃ AM nM, nM ≤ 15 ∧ ∀ e m c0, Good base e m a P → P.nScr ≤ P.scr → MidPre e m a P len osz c0 →
      RQ2 base e m a c0 0x14e8 [] (viewM a P) 0x1514 (W2 a P len) (viewJ2 a P len) AM nM :=
  (midHead base a P len osz hl).trans (midOk base a P len osz hl ho hs)

/-- The uniform data of the block between the calls, `serialized` too small. -/
theorem midSmallData (base : Addr) (a : Args) (P : Pub) (len osz : Nat) (hl : len ≤ 2 ^ 56) (ho : osz < 2 ^ 64)
    (hs : osz < len + 24) :
    ∃ AM nM, nM ≤ 4 ∧ ∀ e m c0, Good base e m a P → P.nScr ≤ P.scr → MidPre e m a P len osz c0 →
      RQ2 base e m a c0 0x14e8 [] (viewM a P) 0x151c [] (viewB a P len osz) AM nM :=
  (midHead base a P len osz hl).trans (midSmall base a P len osz hl ho hs)



theorem lenTop_eq {m : Bytes} {a : Args} {P : Pub} {mc : Bytes} {bytes : ByteArray} {ok : Bool}
    (CF : CalleeFacts m a P mc bytes ok) : lenTop m a = bytes.size := by
  unfold lenTop; rw [CF.walkB]

/-- The scratch check of the reference walk. -/
theorem walk_need {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (hs : (pubOf e m a).nScr ≤ (pubOf e m a).scr) :
    ¬scratchSize m a.scratch < (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch := by
  have hr := ent.1.1.2.2.2.2.2.2.2.1
  have := need_eq ent
  rw [Ssz.Proofs.Reference.EncodeWalk.scratchNeed_eq m a.type hr] at this
  rw [this]; unfold scratchSize
  exact Nat.not_lt.mpr hs

/-- Section 8, all groups, from the callee's statement: from every admissible entry that
meets the contract's entry conditions, the modeled call terminates, and every run returns
`BUFFER_TOO_SMALL` when the scratch is too small or `serialized` cannot hold 24 plus the
encoding, else `SSZ_OK` with `serialized` holding its size, offset 24, the length and the
encoding; writes only `serialized` and the scratch, reads only readable or writable bytes,
changes nothing else outside its stack region, calls only `ssz_encode_value`, stays in
1872 stack bytes and `stepBound` instructions, and returns under the LP64D ABI. -/
theorem equal_of (hEq : EncEq) : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  have adm' : Adm e m a := adm
  have g := good_of ent adm'
  have V := pubv g
  by_cases hp : (pubOf e m a).nScr ≤ (pubOf e m a).scr
  · have W := wordFacts g hp
    obtain ⟨A1, n1, hn1, H1⟩ := okData e.base a _ hp
    obtain ⟨bytes, ok, CF⟩ := callee g W hp
    have hosz : outSize m a < 2 ^ 64 := u64_lt _ _
    cases ok with
    | false =>
      obtain ⟨e1, c0, t, tr, dT, hq, l1, cs1, -, -, -, -, E, t10, hun⟩ := toRefuse hEq H1 g hp CF rfl
      obtain ⟨evs, hrun0, hacc, hlenE, hcalls⟩ := dT
      have hrun : runCall e.base e.cpu 0 evs.length = some (t, evs) := by rw [hlenE]; exact hrun0
      refine ⟨?_, ?_⟩
      · obtain ⟨fn, ex, -⟩ := MachineL.exec_of_runCall adm' hrun
        exact ⟨fn, _, ex⟩
      · intro fn r ex
        obtain ⟨hf, hr⟩ := Machine.exec_unique ex hrun
        subst hr
        have fp : ∀ x ∈ Machine.accesses evs, Footprint.Ok bound e (readable m a) (writable m a) x := by
          rw [show Machine.accesses evs = List.flatMap (fun x => x.1) evs from rfl, hacc]; exact hq
        refine ⟨⟨?_, Footprint.writes_of fp, Footprint.reads_of fp, hun, fun _ p hp => hp.elim, ?_,
          Machine.stackUse_le _ _ _, ?_⟩, ?_⟩
        · show spec.result m a (t.reg 10).toNat (fun p => t.mem.read8 p)
          rw [Ssz.Proofs.Reference.EncodeComposes.serialize_iff_walk m a ent]
          unfold Ssz.Reference.serializeWalk
          rw [if_neg (walk_need ent hp)]
          rw [CF.walk]
          exact t10
        · intro c hc
          have hc' : c ∈ Machine.calls e.base evs := hc
          rw [g.base, hcalls] at hc'
          simp only [List.nil_append, List.append_nil, List.mem_cons] at hc'
          rcases hc' with hc' | hc'
          · rw [hc']; exact List.mem_singleton.mpr rfl
          · have := cs1 c hc'
            subst this; exact List.mem_singleton.mpr rfl
        · show evs.length ≤ 101 + 2 * ssz_encode_value.stepsFor (lenTop m a) (lvTop m a)
          rw [lenTop_eq CF]
          have : evs.length ≤ 100 + ssz_encode_value.stepsFor bytes.size (lvTop m a) := by
            rw [hlenE]; omega
          omega
        · show fn.cpu.pc = _ ∧ _
          rw [hf]
          exact ⟨E.pc, E.sp, E.saved⟩
    | true =>
      by_cases fits : 24 + bytes.size ≤ outSize m a
      · obtain ⟨AM, nM, hnM, HM⟩ := midOkData e.base a _ bytes.size (outSize m a) CF.lt hosz (by omega)
        obtain ⟨t, evs, -, -, -, -, -, -, -, hrun, -, -, -, -, -, -, -, -, -, -, -, -, -, hq, hlen, hcalls, E, t10, hsz,
          h8, h16, hby, hun⟩ := runOkOk hEq hn1 H1 hnM HM g hp CF rfl rfl rfl fits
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
            rw [Ssz.Proofs.Reference.EncodeComposes.serialize_iff_walk m a ent]
            unfold Ssz.Reference.serializeWalk
            rw [if_neg (walk_need ent hp)]
            rw [CF.walk, Ssz.Proofs.Reference.EncodeComposes.verdict_true]
            dsimp only
            rw [if_neg (by omega), t10]
            exact ⟨rfl, hsz, h8, h16, hby⟩
          · intro c hc
            have := hcalls c hc
            subst this; exact List.mem_singleton.mpr rfl
          · show evs.length ≤ 101 + 2 * ssz_encode_value.stepsFor (lenTop m a) (lvTop m a)
            rw [lenTop_eq CF]; omega
          · show fn.cpu.pc = _ ∧ _
            rw [hf]
            exact ⟨E.pc, E.sp, E.saved⟩
      · obtain ⟨AM, nM, hnM, HM⟩ := midSmallData e.base a _ bytes.size (outSize m a) CF.lt hosz (by omega)
        obtain ⟨t, evs, -, -, -, -, hrun, -, -, -, -, -, -, -, hq, hlen, hcalls, E, t10, hun⟩ :=
          runOkSmall hEq hn1 H1 hnM HM g hp CF rfl rfl rfl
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
            rw [Ssz.Proofs.Reference.EncodeComposes.serialize_iff_walk m a ent]
            unfold Ssz.Reference.serializeWalk
            rw [if_neg (walk_need ent hp)]
            rw [CF.walk, Ssz.Proofs.Reference.EncodeComposes.verdict_true]
            dsimp only
            rw [if_pos (by omega), t10]
            rfl
          · intro c hc
            have := hcalls c hc
            subst this; exact List.mem_singleton.mpr rfl
          · show evs.length ≤ 101 + 2 * ssz_encode_value.stepsFor (lenTop m a) (lvTop m a)
            rw [lenTop_eq CF]; omega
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
      · show evs.length ≤ 101 + _; omega
      · show fn.cpu.pc = _ ∧ _
        rw [hf]
        exact ⟨E.pc, E.sp, E.saved⟩

end Ssz.RISCV64.ssz_serialize
