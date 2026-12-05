import SszProofs.ARM64.ssz_deserialize.Paths6
import SszProofs.ARM64.ssz_deserialize.WriteZero

/-! Compose the full ARM64 deserialize run from its measured and writing tails. -/

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.Deserialize Ssz.Layout Ssz.Contract.L2 Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The ARM64 instruction bound. -/
def stepBound (_m : Bytes) (_a : Args) : Nat := 300 + 2 ^ 64 + 2 * 2 ^ (72 * 23)

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The successful measurement, capacity check, zero fill, and second decoder call. -/
def WriteTail : Prop :=
  ∀ (e : Env) (m : Bytes) (a : Args), entry m a → Adm e m a →
    (¬scratchSize m a.scratch < (rootNode m a.type).scratch) →
    ∀ (t : State) (st : DState) (size : Nat), At89C e m a t →
      deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st, size) →
      (¬((rootNode m a.type).sszSize = 0 ∧ u64At m a.value < size)) →
      ∃ fn L, Rest e m a (2 ^ 64 + 2 ^ (72 * 23) + 100) t fn L

private theorem finish_of_write (write : WriteTail) (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {t : State}
    (atMeasure : At89C e m a t) :
    ∃ fn L, Rest e m a (2 ^ 64 + 2 ^ (72 * 23) + 100) t fn L := by
  cases hw : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) with
  | error code =>
    have outcome := atMeasure.verdict
    rw [hw] at outcome
    obtain ⟨f, L, out⟩ := finish_err he A big atMeasure outcome.2
    exact ⟨f, L, ⟨out.walk, out.good, by have := out.len; omega, out.back, out.res, out.kept⟩⟩
  | ok r =>
    obtain ⟨st, size⟩ := r
    by_cases small : (rootNode m a.type).sszSize = 0 ∧ u64At m a.value < size
    · obtain ⟨f, L, out⟩ := finish_room he A big atMeasure hw small.1 small.2
      exact ⟨f, L, ⟨out.walk, out.good, by have := out.len; omega, out.back, out.res, out.kept⟩⟩
    · exact write e m a he A big t st size atMeasure hw small

/-- The whole run from the entry to the RET. -/
theorem run_all (hD : DecodeEq) (hE : DecErrNZ) (write : WriteTail) (he : entry m a) (A : Adm e m a) :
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
    obtain ⟨fn, L3, R⟩ := finish_of_write write he A sm h
    refine ⟨fn, _, ⟨sg1.walk (s2.walk R.walk), g1.append (g2.append R.good), ?_, R.back, R.res, R.kept⟩⟩
    have := R.len
    simp only [List.length_append]
    unfold stepBound
    omega

/-- `Spec.Equal` at one admissible entry. -/
theorem equal_at_write (hD : DecodeEq) (hE : DecErrNZ) (write : WriteTail) (he : spec.entry m a) (adm : machine.admissible e m a) :
    EqualAt spec stepBound machine e m a := by
  obtain ⟨fn, L, R⟩ := run_all hD hE write he adm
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

/-- Compose the exact equality statement from the decoder and the successful write tail. -/
theorem equal_of_write (hD : DecodeEq) (hE : DecErrNZ) (write : WriteTail) :
    spec.Equal .arm64 stepBound machine :=
  fun _ _ _ he adm => equal_at_write hD hE write he adm

end Ssz.ARM64.ssz_deserialize
