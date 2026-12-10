import SszProofs.ARM64.ssz_hash_tree_root.Close2
import SszProofs.ARM64.ssz_hash_tree_root.CallR2

/-!
`ssz_hash_tree_root` after the size check CMP (2324): the two paths of the branch at
2328 to the RET. `small_path`: the branch is taken (status 1, BUFFER_TOO_SMALL).
`ok_path`: setup, `ssz_value_level`, the work size, `ssz_level_root` (under the tight
bound, `rootTight`), status 0.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.Measure Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- What the rest of a run from `u` gives, towards the guarantees: `n` bounds its events. -/
structure Rest (e : Env) (m : Bytes) (a : Args) (n : Nat) (u fn : State) (L : List Event) : Prop where
  walk : Walk e.base e.sha (ret e) u fn L
  good : GoodH e m a L
  len : L.length ≤ n
  back : Returned e fn
  res : result m a (fn.readReg64 (x 0)).toNat (fun p => fn.mem.read8 p)
  kept : ∀ p, ¬writable m a p → ¬stack e p → fn.mem.read8 p = m p

section
variable {e : Env} {m : Bytes} {a : Args}

theorem small_path (he : entry m a) (A : Adm e m a) (sm : scratchSize m a.scratch < (rootNode m a.type).scratch)
    {u : State} (c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) u) (ho : HeadOut e.base e.state u) :
    ∃ fn L, Rest e m a 9 u fn L := by
  obtain ⟨u1, s1, c1, j1⟩ := hstep_bcond_taken (ret := ret e) (d := 2504) c0 ho.pc (by decide) i2328 (by decide)
    (by rw [ho.flags, cc_iff he A]; exact decide_eq_true sm)
  obtain ⟨fn, w, out⟩ := tail_small c1 j1.pc (al0 A) (frame_out A (fun _ h => h.elim)) (frame_perm A)
  refine ⟨fn, _, ⟨s1.walk w, (good_pev1 A 2328).append ((good_pev1 A 2504).append (good_leave A)), ?_,
    ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_, ?_⟩⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, leaveTrace]
    omega
  · rw [out.x0]
    unfold result
    rw [if_pos (by unfold scratchNeed; exact sm)]
    rfl
  · intro p hw hs
    rw [out.mem, j1.mem, c0.same p (notWr A (Nat.zero_le _) id hs)]
    exact m0_byte A hs

theorem ok_path (tight : RootTight) (he : entry m a) (A : Adm e m a) (b8 : e.base.toNat % 8 = 0)
    (hfo : a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {u : State} (c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) u) (ho : HeadOut e.base e.state u) :
    ∃ fn L, Rest e m a (142 + Ssz.Proofs.Reference.CallSite.ProgressiveBounds.rootStepsP cst K (lvTop m a)) u fn L := by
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
  obtain ⟨f, evs, s3, vo⟩ := call_v (ret := ret e) he A big hfo c2 so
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
  obtain ⟨g, evs', s5, ro⟩ := call_r (ret := ret e) he A big hfo b8 tight ⟨so, vo, mo⟩ c4
  obtain ⟨fn, w, out⟩ := tail_ok ro.ctx ro.pc al (frame_out A (fun p h => notStack A (Or.inr h))) (frame_perm A)
  have h1 := vo.steps
  have h2 := ro.steps
  refine ⟨fn, _, ⟨s1.walk (s2.walk (s3.walk (s4.walk (s5.walk w)))),
    (good_pev1 A 2328).append ((good_set he A big).append (vo.good.append ((good_mid he A big).append
      (ro.good.append ((good_pev2 A 2496 2500).append (good_leave A)))))), ?_,
    ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_, ?_⟩⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, setTr, midTr, leaveTrace]
    omega
  · rw [out.x0, out.mem]
    exact ro.res
  · intro p hw hs
    rw [out.mem, ro.ctx.same p (notWr A (le_refl _) hw hs)]
    exact m0_byte A hs

end

end Ssz.ARM64.ssz_hash_tree_root
