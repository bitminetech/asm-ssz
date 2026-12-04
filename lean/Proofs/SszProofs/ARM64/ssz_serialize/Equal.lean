import SszProofs.ARM64.ssz_serialize.Ok

/-!
`ssz_serialize` on ARM64 against its contract `Ssz.Contract.Serialize.spec` under the shared
machine at text offset 1184 (`machine`).

The step bound: 78 own instructions (ENTER, the head, the scratch check, SETUP_CTX, the slot,
the cursor, the arguments, both BLs, the size check, the header stores, LEAVE and RET) and
twice the bound of `ssz_encode_value`, 128 × (2 × 12 × L + 1) for an encoding of L bytes
(`encSteps`). The descriptor end of the contract entry gives `type + fieldsOffset < 2^64`,
which SETUP_CTX needs for `ctx.fields`.
-/

namespace Ssz.ARM64.ssz_serialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.Serialize Ssz.Layout Ssz.Contract.L2
open Ssz.ARM64.ssz_serialize_size hiding argList machine stepBound equal equal_at run_all ok_path sIn sAdm size_fit

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The ARM64 instruction bound. -/
def stepBound (m : Bytes) (a : Args) : Nat := 78 + 2 * encSteps (encLen m a.type a.value)

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The whole run from the entry to the RET. -/
theorem run_all (he : entry m a) (A : SAdm e m a) :
    ∃ fn Lst, Fin e (readable m a) (writable m a) m (stepBound m a) e.state fn Lst ∧
      result m a (fn.readReg64 (x 0)).toNat (fun p => fn.mem.read8 p) := by
  have L := sIn he
  obtain ⟨u, sgH, c0, ho⟩ := head_all (Or.inr rfl) L A (ret := ret e)
  have G0 := (good_enter A).append (good_head L A)
  have l0 : (enterTrace e.base 1184 e.state.sp 144 ++ headTr 1184 e.base e.state).length = 18 := by
    simp only [List.length_append, List.length_cons, List.length_nil, enterTrace, headTr]
  by_cases sm : scratchSize m a.scratch < (rootNode m a.type).scratch
  · obtain ⟨fn, Lst, F, x0⟩ := small_path (Or.inr rfl) L A sm c0 ho
    refine ⟨fn, _, ⟨sgH.walk F.walk, G0.append F.good, ?_, F.back, F.kept⟩, ?_⟩
    · have := F.len
      rw [List.length_append, l0]; unfold stepBound; omega
    · rw [x0]; unfold result; rw [if_pos (by unfold scratchNeed; exact sm)]; rfl
  · obtain ⟨fn, Lst, F, res⟩ := ok_path he A sm c0 ho
    refine ⟨fn, _, ⟨sgH.walk F.walk, G0.append F.good, ?_, F.back, F.kept⟩, res⟩
    have := F.len
    rw [List.length_append, l0]; unfold stepBound; omega

/-- `Spec.Equal` at one admissible entry. -/
theorem equal_at (he : spec.entry m a) (adm : machine.admissible e m a) :
    EqualAt spec stepBound machine e m a := by
  obtain ⟨fn, Lst, R, res⟩ := run_all he (sAdm adm)
  refine ⟨⟨fn, _, Lst, R.walk.1, rfl⟩, ?_⟩
  rintro f' run ⟨evs', walk', hrun⟩
  obtain ⟨h1, h2⟩ := walk'.unique R.walk.1
  subst h1 h2 hrun
  refine ⟨?_, R.back⟩
  exact
    { result := by rw [project_status, project_after]; exact res
      writes := fun p hp => by rw [project_writes] at hp; exact R.good.wr p hp
      reads := fun p hp => by rw [project_reads] at hp; exact R.good.rd p hp
      unchanged := fun p hw hs => by rw [project_after]; exact R.kept p hw hs
      rollback := fun _ p hp => hp.elim
      calls := fun c hc => by rw [project_calls] at hc; exact R.good.cl c hc
      stack := by rw [project_stack]; exact stackUse_le R.good.st
      steps := by rw [project_steps]; exact R.len }

end

/-- **`ssz_serialize` meets its contract on ARM64** on the shared machine at text offset
1184. -/
theorem equal : spec.Equal .arm64 stepBound machine :=
  fun _ _ _ he adm => equal_at he adm

end Ssz.ARM64.ssz_serialize
