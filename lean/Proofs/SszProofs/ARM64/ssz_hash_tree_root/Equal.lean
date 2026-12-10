import SszProofs.ARM64.ssz_hash_tree_root.Paths
import SszProofs.Reference.DescriptorEnd

/-!
`ssz_hash_tree_root` on ARM64 against its contract `Ssz.Contract.HashTreeRoot.spec`
under `machineA`: the shared ARM64 machine at text offset 2256 whose admissible entries
also load the text at a multiple of 8 (`.p2align 3` before the zero hash table, which
SETUP_CTX passes as `ctx.zero`).

The step bound is 160 own instructions (with `ssz_value_level`, at most 60) and the
bound `rootSteps` of `ssz_level_root` at the nesting of the root type. The descriptor
end of the contract entry gives `type + fieldsOffset < 2^64`
(`DescriptorEnd.HashTreeRoot.fields_nowrap`), which SETUP_CTX needs for `ctx.fields`.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The ARM64 instruction bound: 160 instructions of its own and of `ssz_value_level`,
and the bound of `ssz_level_root` at the nesting of the root type. -/
def stepBound (m : Bytes) (a : Args) : Nat := 160 + Ssz.Proofs.Reference.CallSite.ProgressiveBounds.rootStepsP cst K (lvTop m a)

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The whole run from the entry to the RET. -/
theorem run_all (tight : RootTight) (he : entry m a) (A : Adm e m a) (b8 : e.base.toNat % 8 = 0)
    (hfo : a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64) :
    ∃ fn L, Rest e m a (stepBound m a) e.state fn L := by
  obtain ⟨u, sgH, c0, ho⟩ := head_all (ret := ret e) he A
  have G0 := (good_enter A).append (good_head he A)
  have l0 : (enterTrace e.base 2256 e.state.sp 128 ++ headTr e.base e.state).length = 18 := by
    simp only [List.length_append, List.length_cons, List.length_nil, enterTrace, headTr]
  by_cases sm : scratchSize m a.scratch < (rootNode m a.type).scratch
  · obtain ⟨fn, L, R⟩ := small_path he A sm c0 ho
    refine ⟨fn, _, ⟨sgH.walk R.walk, G0.append R.good, ?_, R.back, R.res, R.kept⟩⟩
    have := R.len
    rw [List.length_append, l0]; unfold stepBound; omega
  · obtain ⟨fn, L, R⟩ := ok_path tight he A b8 hfo sm c0 ho
    refine ⟨fn, _, ⟨sgH.walk R.walk, G0.append R.good, ?_, R.back, R.res, R.kept⟩⟩
    have := R.len
    rw [List.length_append, l0]; unfold stepBound; omega

/-- `Spec.Equal` at one admissible entry. -/
theorem equal_at (tight : RootTight) (he : spec.entry m a) (adm : machineA.admissible e m a) :
    EqualAt spec stepBound machineA e m a := by
  obtain ⟨A, b8⟩ := adm_of adm
  obtain ⟨fn, L, R⟩ := run_all tight he A b8 (Ssz.Proofs.Reference.DescriptorEnd.HashTreeRoot.fields_nowrap he)
  refine ⟨⟨fn, _, L, R.walk.1, rfl⟩, ?_⟩
  rintro f' run ⟨evs', walk', hrun⟩
  obtain ⟨h1, h2⟩ := walk'.unique R.walk.1
  subst h1 h2 hrun
  refine ⟨?_, R.back⟩
  exact
    { result := by erw [project_status, project_after]; exact R.res
      writes := fun p hp => by erw [project_writes] at hp; exact R.good.wr p hp
      reads := fun p hp => by erw [project_reads] at hp; exact R.good.rd p hp
      unchanged := fun p hw hs => by erw [project_after]; exact R.kept p hw hs
      rollback := fun _ p hp => hp.elim
      calls := fun c hc => by erw [project_calls] at hc; exact R.good.cl c hc
      stack := by erw [project_stack]; exact stackUse_le R.good.st
      steps := by erw [project_steps]; exact R.len }

end

/-- **`ssz_hash_tree_root` meets its contract on ARM64** on `machineA`, the shared
machine with an 8 byte aligned load address. -/
theorem equal_of (tight : RootTight) : spec.Equal .arm64 stepBound machineA :=
  fun _ _ _ he adm => equal_at tight he adm

end Ssz.ARM64.ssz_hash_tree_root
