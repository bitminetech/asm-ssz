import SszProofs.ARM64.ssz_level_leaf.ChildG

/-!
`gap_pub_x`: the gap path of `ssz_level_leaf` (from the CBNZ at 1124 to the return) with its exact
events, for the two-run proof: a function of the base, `S0` and the `out` argument.
-/

namespace Ssz.ARM64.ssz_level_leaf

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : LevelLeaf.Args}

theorem gap_pub_x (he : LevelLeaf.entry m a) (A : Adm e m a) (hmode : (LevelLeaf.L m a).mode ≠ modePacked)
    (hg : childGap (LevelLeaf.D m a) (LevelLeaf.L m a) (LevelLeaf.idx m a) = true)
    {f : State} {evs0 : List Event} (co : ClOut e m a f evs0) :
    ∃ fin, Walk e.base e.sha (e.state.readReg64 (x 30)) f fin
      (pev e.base 1124 (S0 e.state) :: pairEv e.base 1168 (S0 e.state) true (BitVec.ofNat 64 a.out + 0#64) ::
        pairEv e.base 1172 (S0 e.state) true (BitVec.ofNat 64 a.out + 16#64) ::
        (pev e.base 1176 (S0 e.state) :: leaveTrace e.base 1180 (S0 e.state) 96)) ∧
      fin.mem = zeroMem f.mem (BitVec.ofNat 64 a.out) ∧ Returned e fin ∧ fin.readReg64 (x 0) = 0#64 := by
  have r := room he A
  have hO := out_fit he
  obtain ⟨_, _, _, _, _, _, _, hW, _, hOL, _⟩ := id he
  obtain ⟨_, hWO, _⟩ := hW hmode
  have x0ne := co.gapX hg
  obtain ⟨u1, s1, c1, j1⟩ := step_cbnz_taken (ret := e.state.readReg64 (x 30)) (d := 1168) co.ctx co.pc
    (by decide) i1124 (by decide) x0ne
  have x23 : u1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a.out := by rw [j1.regs, co.x23]
  have wr : ∀ c' : Nat, c' + 8 ≤ 32 → u1.mem.canWrite (BitVec.ofNat 64 a.out + BitVec.ofNat 64 c') 8 = true := by
    intro c' hc
    exact canWrite_range u1.mem _ 32 c' 8 hc (fun k hk => by
      rw [(c1.keep _).2]; exact out_canWrite he A hk)
  have reg8 : ∀ c' : Nat, c' + 16 ≤ 32 → ∀ p, Ssz.ARM64.Within (BitVec.ofNat 64 a.out + BitVec.ofNat 64 c') 8 p ∨
      Ssz.ARM64.Within (BitVec.ofNat 64 a.out + BitVec.ofNat 64 c' + 8#64) 8 p → Wall e m a p := fun c' hc p hp =>
    Or.inl (out_w he (pair_in (c := c') hc hp))
  have e0 : BitVec.ofNat 64 a.out + BitVec.ofNat 64 0 = BitVec.ofNat 64 a.out + 0#64 := rfl
  have e8 : BitVec.ofNat 64 a.out + BitVec.ofNat 64 8 = BitVec.ofNat 64 a.out + 0#64 + 8#64 := by bv_omega
  have e16 : BitVec.ofNat 64 a.out + BitVec.ofNat 64 16 = BitVec.ofNat 64 a.out + 16#64 := rfl
  have e24 : BitVec.ofNat 64 a.out + BitVec.ofNat 64 24 = BitVec.ofNat 64 a.out + 16#64 + 8#64 := by bv_omega
  have r0 := reg8 0 (by omega)
  have r16 := reg8 16 (by omega)
  rw [e0] at r0
  rw [e16] at r16
  obtain ⟨u2, s2, c2, pc2, m2, g2, _⟩ := step_stp (ret := e.state.readReg64 (x 30)) c1 j1.pc (by decide) i1168 rfl
    (by rw [x23, ← e0]; exact wr 0 (by omega)) (by rw [x23, ← e8]; exact wr 8 (by omega)) (by rw [x23]; exact r0)
  have x23' : u2.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a.out := by rw [g2, x23]
  obtain ⟨u3, s3, c3, pc3, m3, g3, _⟩ := step_stp (ret := e.state.readReg64 (x 30)) c2 pc2 (by decide) i1172 rfl
    (by rw [x23', m2, canWrite_write64, canWrite_write64, ← e16]; exact wr 16 (by omega))
    (by rw [x23', m2, canWrite_write64, canWrite_write64, ← e24]; exact wr 24 (by omega)) (by rw [x23']; exact r16)
  have mem3 : u3.mem = zeroMem f.mem (BitVec.ofNat 64 a.out) := by
    rw [m3, m2, x23', x23, j1.mem]; rfl
  obtain ⟨fin, wT, finMem, rt, x0⟩ := tail he A
    (frame_notW he A (Wc := LevelLeaf.writable m a) (fun p hp => notStack A (Or.inr hp)) (Bnd m a)) c3 pc3
  refine ⟨fin, ?_, by rw [finMem, mem3], rt, x0⟩
  have h := s1.trans (s2.trans s3)
  rw [x23, x23'] at h
  simpa only [List.cons_append, List.nil_append] using h.walk wT

end

end Ssz.ARM64.ssz_level_leaf
