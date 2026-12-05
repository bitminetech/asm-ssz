import SszProofs.RISCV64.ssz_deserialize_size.OutRead
import SszProofs.RISCV64.ssz_deserialize_size.Res

/-! The reference side: what the run's status and size store must be, `Agrees`, for the runs. -/

set_option maxHeartbeats 2000000

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env)

/-- The status and the size store of a run are those of the reference walk. -/
def Agrees (m : Bytes) (a : Args) (c : Nat) (sz : Option Nat) : Prop :=
  match dsw m a with
  | .ok n => c = Status.OK ∧ sz = some n
  | .error c' => c = c' ∧ sz = none

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
include g

theorem nrS : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch = P.nScr :=
  (show _ = nScr m a from rfl).trans (pubv g).2.2.2.2.2.1

theorem nrZ : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = P.nSsz :=
  (show _ = nSsz m a from rfl).trans (pubv g).2.2.2.2.2.2

theorem nrK : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind = P.nKind :=
  (show _ = nKind m a from rfl).trans (pubv2 g).1

theorem nrM : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize = P.nMem :=
  (show _ = nMem m a from rfl).trans (pubv2 g).2.1

theorem scrSz : scratchSize m a.scratch = P.scr := (show _ = scr m a from rfl).trans (pubv g).2.2.2.2.1

theorem cntE : countOf m a = P.bCnt := (show _ = bCnt m a from rfl).trans (pubv2 g).2.2.2

theorem agrees_small (hp : P.scr < P.nScr) : Agrees m a 1 none := by
  have : dsw m a = .error Status.BUFFER_TOO_SMALL := dsw_small (by rw [nrS g, scrSz g]; exact hp)
  unfold Agrees; rw [this]; exact ⟨rfl, rfl⟩

theorem agrees_ref (hp : P.nScr ≤ P.scr) (h0 : P.nSsz ≠ 0) (hg : ¬FixGo P) : Agrees m a (refCode P) none := by
  have hs : ¬scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch := by
    rw [nrS g, scrSz g]; omega
  unfold FixGo at hg
  push_neg at hg
  obtain ⟨h9, h7, hc⟩ := hg
  have := dsw_ref hs (by rw [nrZ g]; exact h0)
    ⟨by rw [nrK g]; exact h9, by rw [nrK g]; exact h7, by rw [nrZ g, cntE g]; exact hc⟩
  unfold Agrees refCode; rw [this, nrK g]
  by_cases h3 : P.nKind = 3
  · simp [h3, kindByteVector, Status.COUNT]
  · simp [h3, kindByteVector, Status.TRUNCATED]

theorem fixGo_iff : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindContainer ∧
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindVector ∧
      countOf m a ≠ (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize → ¬FixGo P := by
  rintro ⟨h1, h2, h3⟩ (h | h | h)
  · exact h1 (by rw [nrK g]; exact h)
  · exact h2 (by rw [nrK g]; exact h)
  · exact h3 (by rw [nrZ g, cntE g]; exact h)

theorem fixGo_neg (hg : FixGo P) : ¬((nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindContainer ∧
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindVector ∧
      countOf m a ≠ (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize) := by
  rintro ⟨h1, h2, h3⟩
  rcases hg with h | h | h
  · exact h1 (by rw [nrK g]; exact h)
  · exact h2 (by rw [nrK g]; exact h)
  · exact h3 (by rw [nrZ g, cntE g]; exact h)

theorem scrOk (hp : P.nScr ≤ P.scr) :
    ¬scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch := by
  rw [nrS g, scrSz g]; omega

theorem dsw_fixErr (hp : P.nScr ≤ P.scr) (h0 : P.nSsz ≠ 0) (hg : FixGo P) {c : Nat} (hW : fixWalk m a = .error c) :
    dsw m a = .error c :=
  dsw_fix_err (scrOk g hp) (by rw [nrZ g]; exact h0) (fixGo_neg g hg) hW

theorem dsw_fixOk (hp : P.nScr ≤ P.scr) (h0 : P.nSsz ≠ 0) (hg : FixGo P) {st : DState} (hW : fixWalk m a = .ok st) :
    dsw m a = if st.pos ≠ startOf m a + countOf m a then .error Status.TRAILING_BYTES else .ok P.nMem := by
  rw [dsw_fix_ok (scrOk g hp) (by rw [nrZ g]; exact h0) (fixGo_neg g hg) hW, nrM g]

theorem dsw_varErr (hp : P.nScr ≤ P.scr) (h0 : P.nSsz = 0) {c : Nat} (hW : varWalk m a = .error c) :
    dsw m a = .error c :=
  dsw_var_err (scrOk g hp) (by rw [nrZ g]; exact h0) hW

theorem dsw_varOk (hp : P.nScr ≤ P.scr) (h0 : P.nSsz = 0) {st : DState} (hW : varWalk m a = .ok st) :
    dsw m a = if P.nKind = kindByteList ∨ P.nKind = kindBitList then .ok (st.next - 0)
      else if st.pos ≠ startOf m a + countOf m a then .error Status.TRAILING_BYTES else .ok (st.next - 0) := by
  rw [dsw_var_ok (scrOk g hp) (by rw [nrZ g]; exact h0) hW, nrK g]

end

end Ssz.RISCV64.ssz_deserialize_size
