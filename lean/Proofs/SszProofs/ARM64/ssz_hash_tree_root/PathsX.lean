import SszProofs.ARM64.ssz_hash_tree_root.Paths
import SszProofs.ARM64.ssz_hash_tree_root.CallVX
import SszProofs.ARM64.ssz_hash_tree_root.CallRX

/-!
`ssz_hash_tree_root` after the size check CMP (2324), with the exact events of each path
and the two callee walks: `small_path_x`, `ok_path_x` (copies of `small_path`, `ok_path`
that name the events, for the two-run proof of `publicTrace`).
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem small_path_x (he : entry m a) (A : Adm e m a) (sm : scratchSize m a.scratch < (rootNode m a.type).scratch)
    {u : State} (c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) u) (ho : HeadOut e.base e.state u) :
    ∃ fn, Walk e.base e.sha (ret e) u fn
      ([pev e.base 2328 (S0 e.state)] ++ (pev e.base 2504 (S0 e.state) :: leaveTrace e.base 2508 (S0 e.state) 128)) := by
  obtain ⟨u1, s1, c1, j1⟩ := hstep_bcond_taken (ret := ret e) (d := 2504) c0 ho.pc (by decide) i2328 (by decide)
    (by rw [ho.flags, cc_iff he A]; exact decide_eq_true sm)
  obtain ⟨fn, w, out⟩ := tail_small c1 j1.pc (al0 A) (frame_out A (fun _ h => h.elim)) (frame_perm A)
  exact ⟨fn, by simpa only [List.singleton_append] using s1.walk w⟩

theorem ok_path_x (tight : RootTight) (he : entry m a) (A : Adm e m a) (b8 : e.base.toNat % 8 = 0)
    (hfo : a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {u : State} (c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) u) (ho : HeadOut e.base e.state u) :
    ∃ (t f u2 g fn : State) (evsV evsR : List Event),
      Walk e.base e.sha (ret e) u fn ([pev e.base 2328 (S0 e.state)] ++ (setTr e.base e.state ++
        ((mkEvent e.sha (.bl 0xfffffffffffff6e8#64) t :: evsV) ++ (midTr e.base e.state ++
        ((mkEvent e.sha (.bl 0xfffffffffffffb04#64) u2 :: evsR) ++
        ([pev e.base 2496 (S0 e.state), pev e.base 2500 (S0 e.state)] ++ leaveTrace e.base 2508 (S0 e.state) 128)))))) ∧
      SetOut e.base e.state t ∧ VOut e m a t f evsV ∧ MidOut e.base e.state f u2 ∧ ROut e m a u2 g evsR ∧
      ValueLevel.entry (fun p => t.mem.read8 p) (HashTreeRootCall.vlArgs m a (slotN e.state)) ∧
      ssz_value_level.machine.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffff6e8#64) t 0)
        (fun p => t.mem.read8 p) (HashTreeRootCall.vlArgs m a (slotN e.state)) ∧
      DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl 0xfffffffffffff6e8#64) t 0).state f evsV ∧
      LevelRoot.entry (fun p => u2.mem.read8 p) (HashTreeRootCall.lrArgs m a) ∧
      rootM.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffffb04#64) u2
        (tR (rootLv (fun p => u2.mem.read8 p) (HashTreeRootCall.lrArgs m a))))
        (fun p => u2.mem.read8 p) (HashTreeRootCall.lrArgs m a) ∧
      DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl 0xfffffffffffffb04#64) u2
        (tR (rootLv (fun p => u2.mem.read8 p) (HashTreeRootCall.lrArgs m a)))).state g evsR := by
  have r := room A
  have al := al0 A
  have df := dfacts he
  obtain ⟨u1, s1, c1, j1⟩ := hstep_bcond_next (ret := ret e) c0 ho.pc (by decide) i2328
    (by rw [ho.flags, cc_iff he A]; exact decide_eq_false big)
  have hin : SetIn e.base e.state u1 :=
    ⟨j1.pc, by rw [j1.mem, ho.mem], c1.sp, by rw [j1.regs, ho.x0], by rw [j1.regs, ho.x20],
      by rw [j1.regs, ho.x21], by rw [j1.regs, ho.x22], by rw [j1.regs, ho.x23]⟩
  have c1w : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u1 := c1.widen (fun p h => by
    rcases h with h | h | h
    · exact h.elim
    · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
    · exact Or.inr (Or.inr h))
  obtain ⟨t, s2, c2, so⟩ := setup_steps (ret := ret e) c1w hin al
    (fun k hk => cw_scr0 he A big (by omega))
    (fun p hp => by rw [reg2 A] at hp; exact scr_wall he A big (c := 0) (n := 144) (by omega) p hp)
    (fun k hk => cw_slot0 A hk) (fun p hp => Or.inr (Or.inr hp))
    (rdT he A (k := 8) (by omega)) (rdT he A (k := 24) (by omega)) (rdN he A (k := 24) (by omega))
  obtain ⟨f, evs, s3, vo, entV, admV, wV⟩ := call_v_x (ret := ret e) he A big hfo c2 so
  have kp : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → Kept j := fun j h1 h2 => Or.inr ⟨h1, h2⟩
  have wr : f.mem.canWrite (wA e.state + 0#64) 8 = true := by
    rw [BitVec.add_zero, wA, show ((0x100#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 256 from rfl]
    exact canWrite_range f.mem (rS e.state) 328 256 8 (by omega) fun k hk => by
      rw [(vo.ctx.keep _).2]; exact cw_scr0 he A big hk
  obtain ⟨u2, s4, c4, mo⟩ := mid_steps (ret := ret e) vo.ctx vo.pc
    (by rw [vo.regs 19#5 (kp _ (by decide) (by decide)), so.x19])
    (by rw [vo.regs 22#5 (kp _ (by decide) (by decide)), so.x22])
    (by rw [vo.regs 23#5 (kp _ (by decide) (by decide)), so.x23])
    (by rw [vo.regs 24#5 (kp _ (by decide) (by decide)), so.x24])
    (canRead_range f.mem (rS e.state) 8 0 8 (le_refl _) fun k hk => (vo.ctx.keep _).1 (cr_scr0 he A hk))
    wr
    (fun p hp => by
      rw [BitVec.add_zero, wA, show ((0x100#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 256 from rfl,
        reg2 A, ofNat_add64] at hp
      exact scr_wall he A big (c := 256) (n := 8) (by omega) p hp)
  obtain ⟨g, evs', s5, ro, entR, admR, wR⟩ := call_r_x (ret := ret e) he A big hfo b8 tight ⟨so, vo, mo⟩ c4
  obtain ⟨fn, w, out⟩ := tail_ok ro.ctx ro.pc al (frame_out A (fun p h => notStack A (Or.inr h))) (frame_perm A)
  have h := s1.walk (s2.walk (s3.walk (s4.walk (s5.walk w))))
  exact ⟨t, f, u2, g, fn, evs, evs', (by simpa only [List.singleton_append] using h), so, vo, mo, ro, entV, admV, wV, entR, admR, wR⟩

end

end Ssz.ARM64.ssz_hash_tree_root
