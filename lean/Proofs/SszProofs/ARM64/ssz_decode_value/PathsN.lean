import SszProofs.ARM64.ssz_decode_value.Paths

/-!
`Paths` with the event bounds of labels 30 and 31 made consistent (the change request of
group D), and the bounded contract `bspec` from the path groups.

- The chain of events: the prologue reaches 6524 with at most 16 events (`J5276`); the
  dispatch reaches label 30 (6820) after at most 9 more (6524 to 6564, or 6524 to 6556);
  label 30 adds 2 (6820, 6824) before label 31 (6904); label 31 adds 4 (6904, 6908, 7040,
  7044) before label 50 (7764). `Paths` gives labels 30, 31 and 50 the same bound 64, so
  neither `PathD` (64 + 2 > 64 at label 31) nor `PathB` (64 + 4 > 64 at label 50) can hold
  as stated.
- `J30N`: label 30 with at most 32 events (the same statement as `J30n` of PathD3.lean).
  `J31N`: label 31 with at most 48 events. Labels 20, 40, 50 and 288 keep their bounds.
- `PathAN` (the dispatch to `J30N`), `PathBN` (to `J31N`), `PathDN` (`J31N` to `J30N`);
  `PathsN` is `Paths` with these three.
- `body_of_pathsN`, `equal_of_pathsN`: as in Paths.lean.
- `equalB_of_body`, `equalB_of_paths`, `equalB_of_pathsN`: the contract with the stack
  grant by frames (`bspec`, `bmachine` of Bound.lean), the form a caller that has less
  stack than the contract's constant grant uses (`ssz_deserialize`).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)

section
variable (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args)

/-- 6820 (label 30), a part, with at most 32 events. -/
def J30N : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 32 → u.pc = e.base + BitVec.ofNat 64 6820 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    PartRegs m a u r b → CurAt m a u stp → Done e m a stB

/-- 6904 (label 31), a part that is not a container, with at most 48 events. -/
def J31N : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 48 → u.pc = e.base + BitVec.ofNat 64 6904 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    (nd m a).kind ≠ Ssz.Layout.kindContainer →
    PartRegs m a u r b → CurAt m a u stp → Done e m a stB

end

/-- (a) The dispatch at 6524 and the fixed size leaf, label 30 with `J30N`. -/
def PathAN (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a →
    J20 stB e m a → J30N stB e m a → J40 stB e m a → J288 stB e m a → J5276 stB e m a

/-- (b) ByteList and BitList, label 31 with `J31N`. -/
def PathBN (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a → J50 stB e m a → J288 stB e m a → J31N stB e m a

/-- (d) The container part with its self call, labels 30 and 31 with `J30N` and `J31N`. -/
def PathDN (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → J31N stB e m a → J288 stB e m a →
    J30N stB e m a

/-- All path groups, with the bounds of labels 30 and 31 changed. -/
structure PathsN (stB : Bytes → Args → Nat) : Prop where
  pro : PathPro stB
  a : PathAN stB
  b : PathBN stB
  c : PathC stB
  d : PathDN stB
  e : PathE stB
  f : PathF stB
  g : PathG stB

theorem body_of_pathsN {stB : Bytes → Args → Nat} (P : PathsN stB) : Body stB := by
  intro e m a he adm ih
  have j288 := P.g e m a he adm
  have j50 := P.e e m a he adm ih j288
  have j31 := P.b e m a he adm j50 j288
  have j30 := P.d e m a he adm ih j31 j288
  have j20 := P.c e m a he adm ih j288
  have j40 := P.f e m a he adm ih j288
  exact P.pro e m a he adm (P.a e m a he adm j20 j30 j40 j288)

/-- The contract's `Equal` on ARM64 with the instruction bound `stB`, from `PathsN`. -/
theorem equal_of_pathsN {stB : Bytes → Args → Nat} (P : PathsN stB) : spec.Equal .arm64 stB machine :=
  equal_of_body stB (body_of_pathsN P)

/-- The bounded contract (`bspec`: stack grant `levelStack m a = rank m a × 192`, callee
`ssz_decode_value`) from the body: the strong induction on `rank` of Bound.lean's
`equal_of_step`, without the lift to the constant grant. -/
theorem equalB_of_body (stB : Bytes → Args → Nat) (hb : Body stB) : bspec.Equal .arm64 stB bmachine :=
  equal_of_induction (spec := bspec) (stepBound := stB) (M := bmachine) rank (step_of_body stB hb)

theorem equalB_of_paths {stB : Bytes → Args → Nat} (P : Paths stB) : bspec.Equal .arm64 stB bmachine :=
  equalB_of_body stB (body_of_paths P)

theorem equalB_of_pathsN {stB : Bytes → Args → Nat} (P : PathsN stB) : bspec.Equal .arm64 stB bmachine :=
  equalB_of_body stB (body_of_pathsN P)

end Ssz.ARM64.ssz_decode_value
