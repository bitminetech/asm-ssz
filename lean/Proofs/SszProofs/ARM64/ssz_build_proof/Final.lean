import SszProofs.ARM64.ssz_build_proof.Pass70

/-!
`ssz_build_proof`: the ends of a run after SETUP_CTX. `refuse_at`: a refusal label of the
loop (`RefAt`) to the RET. `ok_end`: label 79 (status OK) to the RET with the branch the
reference gives (`branch_nodes`). `Rest.pre`: a piece before a rest.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem Rest.pre {n k : Nat} {t u fn : State} {L : List Event} (p : Piece e m a n t u) (R : Rest e m a k u fn L) :
    ∃ L', Rest e m a (n + k) t fn L' := by
  obtain ⟨L0, s, g, l⟩ := p
  exact ⟨L0 ++ L, ⟨s.walk R.walk, g.append R.good, by rw [List.length_append]; have := R.len; omega, R.back, R.res,
    R.kept⟩⟩

theorem Rest.mono {n k : Nat} {t fn : State} {L : List Event} (R : Rest e m a n t fn L) (h : n ≤ k) :
    Rest e m a k t fn L :=
  ⟨R.walk, R.good, by have := R.len; omega, R.back, R.res, R.kept⟩

/-- A refusal label of the loop to the RET. -/
theorem refuse_at (A : Adm e m a) {g : State} {c : Nat} (cg : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g)
    (ra : RefAt e c g) (hres : ∀ m', result m a c m') : ∃ fn L, Rest e m a 9 g fn L := by
  rcases ra with ⟨rfl, pc⟩ | ⟨rfl, pc⟩ | ⟨rfl, pc⟩ | ⟨rfl, pc⟩ | ⟨rfl, pc, x0⟩
  · exact refuse_wall A cg pc (by decide) (by decide) i4448 i4452 (by decide) (hres _)
  · exact refuse_wall A cg pc (by decide) (by decide) i4456 i4460 (by decide) (hres _)
  · exact refuse_wall A cg pc (by decide) (by decide) i4464 i4468 (by decide) (hres _)
  · obtain ⟨u1, s1, c1, r1⟩ := hstep_movz (ret := ret e) cg pc (by decide) i4472 (by decide) (by decide)
    obtain ⟨fn, w, out⟩ := tail_end c1 r1.pc (al0 A) (frame_out A (fun p h => notStack A (Or.inr h))) (frame_perm A)
    refine ⟨fn, _, ⟨s1.walk w, (show GoodB e m a [pev e.base 4472 (S0 e.state)] from good_of_own (fun ev h => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rw [h]; exact ok_pev A)).append (good_leave A), ?_,
      ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_, ?_⟩⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, leaveTrace]; omega
    · rw [out.x0, show u1.readReg64 (x 0) = _ from r1.val]; exact hres _
    · intro p hw hs
      rw [out.mem, r1.mem, cg.same p (notWr A (le_refl _) hw hs)]
      exact m0_byte A hs
  · obtain ⟨fn, w, out⟩ := tail_end cg pc (al0 A) (frame_out A (fun p h => notStack A (Or.inr h))) (frame_perm A)
    refine ⟨fn, _, ⟨w, good_leave A, ?_,
      ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_, ?_⟩⟩
    · simp only [leaveTrace, List.length_cons, List.length_nil]; omega
    · rw [out.x0, show g.readReg64 (x 0) = BitVec.ofNat 64 Status.PATH_INTO_GAP from x0, toNat_ofNat_lt (by decide)]
      exact hres _
    · intro p hw hs
      rw [out.mem, cg.same p (notWr A (le_refl _) hw hs)]
      exact m0_byte A hs

/-- The branch nodes of the header and the nodes written: the nodes reversed. -/
theorem branch_nodes {M : Bytes} {nodes : List ByteArray} (hlen : nodes.length = dN m a)
    (hw : Written m a M nodes) (h8 : HoldsU64 M (a.branch + 8) 24) (h16 : HoldsU64 M (a.branch + 16) (dN m a)) :
    branchNodes M a.branch = nodes.reverse := by
  unfold branchNodes branchCount branchOffset
  rw [h16.2, h8.2]
  apply List.ext_getElem
  · simp [hlen]
  · intro k h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, List.getElem_reverse]
    rw [← hw (nodes.length - 1 - k) (by omega)]
    unfold rootAt
    congr 1
    show a.branch + 24 + 32 * k = a.branch + 24 + 32 * (dN m a - 1 - (nodes.length - 1 - k))
    congr 2
    omega

end

end Ssz.ARM64.ssz_build_proof
