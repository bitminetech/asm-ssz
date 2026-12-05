import SszProofs.ARM64.ssz_deserialize_size.Paths6

/-!
`ssz_deserialize_size` on ARM64 against its contract `Ssz.Contract.DeserializeSize.spec`
under the shared machine at text offset 7248 (`machine`).

The proof takes `ssz_decode_value`'s `Equal` under the stack grant by frames (`bspec`, the
bounded form) as a hypothesis, `DecodeEq`, and the fact that a refusal code of the decode
walk is not 0, `DecErrNZ` (the reference request `ssz_decode_value.ErrNZ`):
`equal_of`; `equal` is its application to the callee's theorems once they exist.

The step bound: 200 own instructions (ENTER, the head, the scratch check, SETUP_CTX, the
slot and cursor setup, the BL, the status check, the size store, LEAVE, RET) and the bound
of the callee at a top call (22 frames at most, `2 ^ (72 * 23)`).
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.DeserializeSize Ssz.Layout Ssz.Contract.L2 Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The ARM64 instruction bound. -/
def stepBound (_m : Bytes) (_a : Args) : Nat := 200 + 2 ^ (72 * 23)

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The whole run from the entry to the RET. -/
theorem run_all (hD : DecodeEq) (hE : DecErrNZ) (he : entry m a) (A : Adm e m a) :
    ∃ fn L, Rest e m a (stepBound m a) e.state fn L := by
  by_cases sm : scratchSize m a.scratch < (rootNode m a.type).scratch
  · obtain ⟨u, sgH, c0, ho⟩ := head_all (ret := ret e) he A
    have G0 := (good_enter A).append (good_head he A)
    obtain ⟨fn, L, R⟩ := small_path he A sm c0 ho
    refine ⟨fn, _, ⟨sgH.walk R.walk, G0.append R.good, ?_, R.back, R.res, R.kept⟩⟩
    have := R.len
    simp only [List.length_append, List.length_cons, List.length_nil, enterTrace, headTr]
    unfold stepBound
    have : 0 < 2 ^ (72 * 23) := Nat.two_pow_pos _
    omega
  · obtain ⟨u, L1, sg1, l1, g1, cu, hb⟩ := upto_setB (ret := ret e) he A sm
    have key : ∃ t L2, Seg e.base e.sha (ret e) u t L2 ∧ L2.length ≤ 40 + 2 ^ (72 * 23) ∧ GoodH e m a L2 ∧
        At89C e m a t := by
      by_cases vr : (rootNode m a.type).sszSize = 0
      · exact at89_var hD hE he A sm vr cu hb
      · by_cases k : (rootNode m a.type).kind ≠ kindContainer ∧ (rootNode m a.type).kind ≠ kindVector ∧
          byteListCount m a.serialized ≠ (rootNode m a.type).sszSize
        · obtain ⟨t, L2, s2, l2, g2, h⟩ := at89_refuse he A sm vr k cu hb
          have : 0 < 2 ^ (72 * 23) := Nat.two_pow_pos _
          exact ⟨t, L2, s2, by omega, g2, h⟩
        · exact at89_fix hD hE he A sm vr k cu hb
    obtain ⟨t, L2, s2, l2, g2, h⟩ := key
    obtain ⟨fn, L3, R⟩ := finish he A sm h
    refine ⟨fn, _, ⟨sg1.walk (s2.walk R.walk), g1.append (g2.append R.good), ?_, R.back, R.res, R.kept⟩⟩
    have := R.len
    simp only [List.length_append]
    unfold stepBound
    omega

/-- `Spec.Equal` at one admissible entry. -/
theorem equal_at (hD : DecodeEq) (hE : DecErrNZ) (he : spec.entry m a) (adm : machine.admissible e m a) :
    EqualAt spec stepBound machine e m a := by
  obtain ⟨fn, L, R⟩ := run_all hD hE he adm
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

/-- **`ssz_deserialize_size` meets its contract on ARM64** on the shared machine at text
offset 7248, given that `ssz_decode_value` meets its contract under the stack grant by
frames (`DecodeEq`) and that a refusal code of its walk is not 0 (`DecErrNZ`). -/
theorem equal_of (hD : DecodeEq) (hE : DecErrNZ) : spec.Equal .arm64 stepBound machine :=
  fun _ _ _ he adm => equal_at hD hE he adm

end Ssz.ARM64.ssz_deserialize_size
