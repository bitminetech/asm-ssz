import SszProofs.ARM64.ssz_verify_merkle_proof.LoopStep

/-!
The whole loop of `ssz_verify_merkle_proof` by induction on the levels left:
from `LoopInv k` the call reaches `LoopInv count` at 8100. Its events are the
asm-ssz events `loopTrace` with the events of each `crypto_sha256` call
interleaved; those lie inside the `crypto_sha256` image and drop out of the
projection (`ownS`).
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha : BitVec 64} {s : State}

/-- An event of asm-ssz code: outside the `crypto_sha256` image. -/
def ownS (sha : BitVec 64) (ev : Event) : Bool := !decide ((ev.pc - sha).toNat < 896)

theorem filter_inside {sha : BitVec 64} {evs : List Event} (h : ∀ ev ∈ evs, (ev.pc - sha).toNat < 896) :
    evs.filter (ownS sha) = [] := by
  rw [List.filter_eq_nil_iff]
  intro ev hev
  have := h ev hev
  simp only [ownS, decide_eq_true this, Bool.not_true, Bool.false_eq_true, not_false_eq_true]

theorem loop_run (E : MEntry base sha s) (hn : (cntOf s).toNat < 64) :
    ∀ m k t, k + m = (cntOf s).toNat → LoopInv base sha s k t →
      ∃ u evs, Seg base sha (s.readReg64 (x 30)) t u evs ∧ LoopInv base sha s (cntOf s).toNat u ∧
        evs.filter (ownS sha) = (loopTrace base sha s.sp (argB s) (offOf s) (gOf s) k m).filter (ownS sha) ∧
        evs.length = (loopTrace base sha s.sp (argB s) (offOf s) (gOf s) k m).length + m * 6264
  | 0, k, t, hk, inv => ⟨t, [], Seg.nil _, by rw [← hk]; simpa using inv, rfl, rfl⟩
  | m + 1, k, t, hk, inv => by
    obtain ⟨u1, sha1, seg1, len1, in1, inv1⟩ := iteration E inv (by omega) hn
    obtain ⟨u, evs, seg, invN, filt, len⟩ := loop_run E hn m (k + 1) u1 (by omega) inv1
    refine ⟨u, _ ++ evs, seg1.trans seg, invN, ?_, ?_⟩
    · simp only [loopTrace, iterTrace, List.filter_append, filter_inside in1, List.append_nil, filt]
      rfl
    · simp only [loopTrace, iterTrace, List.length_append, len1, len]
      rw [show nodeAddr s k = argB s + offOf s + BitVec.ofNat 64 (32 * k) from rfl]
      ring

end Ssz.ARM64.ssz_verify_merkle_proof
