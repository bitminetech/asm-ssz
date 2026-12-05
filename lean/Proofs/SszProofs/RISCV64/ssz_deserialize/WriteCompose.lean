import SszProofs.RISCV64.ssz_deserialize.WriteWords
import SszProofs.RISCV64.ssz_deserialize.WriteReady
import SszProofs.RISCV64.ssz_deserialize.WriteBytes

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.ssz_child_level (u64_lt)
open Ssz.Proofs.Reference.CallSite.DecodeTop
open Ssz.Proofs.Reference.Frame (descSame_of_agree)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {size J : Nat}
variable {xn : List (Addr × Addr)} {out : CPU} {tr : List Ssz.RISCV64.Event} {ec : Env}
variable {init : Memory} {W : List (Addr × Addr)} {oldNext : Nat}
variable (g : Good base e m a P) (C : CallFacts e m a P)
variable (hx : XN P xn) (O : Out base e m a P xn J out tr ec)
include g C hx O

/-- The final setup memory realizes the write pass's top call with the value address and
the exact native cursor. -/
theorem setupWriteCall
    (old : TopSetup m (mcOf base e a P xn) a.type (a.scratch + 96) (slN P) (slN P + 32)
      (startOf m a) (countOf m a) 0 oldNext)
    (w : WriteWords (writeMemory init W) a P size)
    (inRange : WritePlaces a P W) (hzero : ZeroPrefix out.mem (zeroStart a P) (a.value + size) init)
    (hs : writtenExtent m a = size)
    (hfixed : P.nSsz ≠ 0 → size = P.nMem) :
    let mc := writeMemory init W
    TopSetup m mc a.type (a.scratch + 96) (slN P) (slN P + 32) (startOf m a) (countOf m a) a.value
      (u64At mc (slN P + 40)) ∧ ctxWrite mc (a.scratch + 96) = 1 ∧
    ctxSha mc (a.scratch + 96) = a.scratch + 8 ∧ ctxZero mc (a.scratch + 96) = (zv base).toNat := by
  let mc := writeMemory init W
  obtain ⟨d, enc⟩ := writeInput_bytes g C hx O inRange hzero hs
  have word {k : Nat} (hk : k + 8 ≤ 144) (apart : k + 8 ≤ 112 ∨ 128 ≤ k) :
      u64At mc (a.scratch + k) = u64At (mcOf base e a P xn) (a.scratch + k) :=
    writeScratch_word g C hx O inRange hzero hs hk apart
  have sha : ctxSha mc (a.scratch + 96) = ctxSha (mcOf base e a P xn) (a.scratch + 96) := word (k := 128) (by decide) (by decide)
  have zero : ctxZero mc (a.scratch + 96) = ctxZero (mcOf base e a P xn) (a.scratch + 96) := word (k := 136) (by decide) (by decide)
  have oldSha : ctxSha (mcOf base e a P xn) (a.scratch + 96) = a.scratch + 8 := w_sha C hx
  have oldZero : ctxZero (mcOf base e a P xn) (a.scratch + 96) = (zv base).toNat := w_zero C hx
  have shalist : ShaList mc (ctxSha (mcOf base e a P xn) (a.scratch + 96)) := by
    have H := old.ctxOk.2.2.2.2.1
    rw [oldSha] at H ⊢
    obtain ⟨al, fit, h1, h2, h3⟩ := H
    exact ⟨al, fit, (word (k := 8) (by decide) (by decide)).trans h1,
      (word (k := 16) (by decide) (by decide)).trans h2,
      (word (k := 24) (by decide) (by decide)).trans h3⟩
  have ztable : ZeroTable mc (ctxZero (mcOf base e a P xn) (a.scratch + 96)) := by
    have H := old.ctxOk.2.2.2.2.2.1
    rw [oldZero] at H ⊢
    exact writeZeroTable g C hx O inRange hzero hs H
  obtain ⟨mode, endWord, pp, pb, scope, pos, var, fix⟩ := w
  have en : ctxEnd mc (a.scratch + 96) = startOf m a + countOf m a := by
    rw [endWord, st_eq g C, cnt_eq g C]
  have sc : slotScope mc (slN P) = countOf m a := scope.trans (cnt_eq g C)
  have p : HoldsU64 mc (slN P + 32) (startOf m a) := by
    rw [← st_eq g C]; exact pos
  have form : slotForm mc (slN P) = (deSlot (descriptorAt m a.type) a.value).form := by
    unfold deSlot
    rw [nrZ g]
    by_cases hz : P.nSsz = 0
    · rw [ite_eq_right (not_not_intro hz)]
      exact var hz
    · rw [ite_eq_left hz]
      exact (fix hz).1
  have nxFix (hz : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0) :
      u64At mc (slN P + 40) = a.value + (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize := by
    rw [nrM g]
    rw [nrZ g] at hz
    rw [(fix hz).2, hfixed hz]
  exact ⟨writeTopSetup old d enc (word (k := 96) (by decide) (by decide)) (word (k := 104) (by decide) (by decide))
    sha zero shalist ztable mode en pp pb form sc p ⟨u64_lt _ _, rfl⟩ nxFix, mode, sha.trans oldSha, zero.trans oldZero⟩

end

end Ssz.RISCV64.ssz_deserialize
