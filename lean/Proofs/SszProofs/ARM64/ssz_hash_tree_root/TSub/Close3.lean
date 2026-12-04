import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Close2

/-!
The hash calls of the closing loop of `ssz_subtree_root`: at 1576 from 1568 with the
nodes in X1 and X2 (`close_hash`), and at 1612 from 1592 (`h` := hash(h, zero[j]),
`close_hashZ`).
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep RegOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem pw_after {t g : State} (he : SubtreeRoot.entry m a) (A : Adm e m a)
    (loc : ∀ p, Within (S0 e.state + 96#64) 32 p → g.mem.read8 p = t.mem.read8 p) :
    g.mem.read64 (S0 e.state + 104#64) = t.mem.read64 (S0 e.state + 104#64) :=
  read64_congr fun i hi => loc _ (local_within (c := 104) (by omega) (by omega) (within_offset _ i 8 hi (by omega)))

theorem close_hash (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : COut e m a s1 t 1568 j pend hc Fr)
    {L R : Nat} (hl : Node m a L) (hr : Node m a R)
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 L) (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 R) :
    ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧
      COut e m a s1 u 1616 j pend (hashPair (rootAt (fun p => t.mem.read8 p) L) (rootAt (fun p => t.mem.read8 p) R)) Fr ∧
      Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs ∧ evs.length ≤ 6297 := by
  have hs1 : s1.sp = S0 e.state := c1.sp
  have d := S0_dist he A
  obtain ⟨u1, s1', c1', r1⟩ := step_mov (ret := e.state.readReg64 (x 30)) C.ctx C.pc (by decide) i1568 (by decide)
    (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_mov (ret := e.state.readReg64 (x 30)) c1' r1.pc (by decide) i1572 (by decide)
    (by decide)
  have m2 : u2.mem = t.mem := by rw [r2.mem, r1.mem]
  have C2 := cout_same (o' := 1576) he C c2 r2.pc m2 (by rw [r2.other _ (by decide), r1.other _ (by decide)])
  obtain ⟨g, evs, sg, HO⟩ := hash_call (ret := e.state.readReg64 (x 30)) he A hz c1 c2 r2.pc (by decide) i1576
    (by rw [r2.pc]; bv_omega) hl hr
    (by rw [r2.other _ (by decide), r1.val]; exact (regs_of so C.ctx).x19)
    (by rw [r2.other _ (by decide), r1.other _ (by decide), h1])
    (by rw [r2.other _ (by decide), r1.other _ (by decide), h2])
    (by rw [r2.val]; exact (regs_of so c1').x28) C2.inv
  obtain ⟨u, s3, c3, j3⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 1616) HO.ctx HO.pc (by decide) i1580
    (by decide)
  refine ⟨u, _, s1'.trans (s2.trans (sg.trans s3)), ⟨c3, j3.pc, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [j3.regs, HO.regs 26#5 (Or.inr ⟨by decide, by decide⟩), C2.x26]
  · rw [j3.mem, pw_after he A HO.loc, ← C.pw, m2]
  · exact inv_of_same he HO.inv (fun p _ => by rw [j3.mem]) (by have w := HO.inv.walk; rw [← j3.mem] at w; exact w)
      (fun h => by have w := HO.inv.lwz h; rw [← j3.mem] at w; exact w)
  · rw [j3.mem, HO.res, m2]
  · rw [hs1] at *
    have g1 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
        [pev e.base 1568 (S0 e.state), pev e.base (1568 + 4) (S0 e.state)] :=
      good_of_own fun ev hev => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with rfl | rfl <;> exact ownOk_pev d
    have g3 : Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a)
        [pev e.base 1580 (S0 e.state)] :=
      good_of_own fun ev hev => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev; subst hev; exact ownOk_pev d
    have := g1.append (HO.good.append g3)
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using this
  · have := HO.steps
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

end

end Ssz.ARM64.ssz_subtree_root.T
