import SszProofs.ARM64.ssz_build_proof.PubCallC2
import SszProofs.ARM64.ssz_build_proof.Next
import SszProofs.ARM64.ssz_build_proof.PubTreeH

/-!
`ssz_build_proof` public trace: after `ssz_child_level` (4096 to 4360) with exact events
(`child_next_x`, a copy of `child_next`) and its pair `Pr.childNext`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The own events after the child call. -/
def ncTr (base : BitVec 64) (s : State) (w : Nat) : List Event :=
  [pev base 4096 (S0 s), pev base 4100 (S0 s), aev base 4104 (S0 s) false (BitVec.ofNat 64 w), pev base 4108 (S0 s),
    aev base 4112 (S0 s) true (BitVec.ofNat 64 (w + 104)), pev base 4116 (S0 s), pev base 4120 (S0 s)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The status check after `ssz_child_level` with status 0 (exact event). -/
theorem child_nz_x {g : State} (cg : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g)
    (gpc : g.pc = e.base + BitVec.ofNat 64 4092) (x0 : g.readReg64 (.gpr 0#5) = 0#64) :
    ∃ g', Seg e.base e.sha (ret e) g g' [pev e.base 4092 (S0 e.state)] ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g' ∧
      g'.pc = e.base + BitVec.ofNat 64 4096 ∧ g'.mem = g.mem ∧
      (∀ j : BitVec 5, g'.readReg64 (.gpr j) = g.readReg64 (.gpr j)) := by
  obtain ⟨u, s1, c1, j1⟩ := hstep_cbnz_next (ret := ret e) cg gpc (by decide) i4092 x0
  exact ⟨u, s1, c1, j1.pc, j1.mem, fun j => by rw [j1.regs]⟩

/-- The status check after `ssz_child_level` at a gap (exact event). -/
theorem child_gap_exit_x {g : State} (cg : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g)
    (gpc : g.pc = e.base + BitVec.ofNat 64 4092) (x0 : g.readReg64 (.gpr 0#5) = BitVec.ofNat 64 Status.PATH_INTO_GAP) :
    ∃ g', Seg e.base e.sha (ret e) g g' [pev e.base 4092 (S0 e.state)] ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g' ∧
      g'.pc = e.base + BitVec.ofNat 64 4476 ∧ g'.readReg64 (.gpr 0#5) = BitVec.ofNat 64 Status.PATH_INTO_GAP ∧
      g'.mem = g.mem := by
  obtain ⟨u, s1, c1, j1⟩ := hstep_cbnz_taken (ret := ret e) (d := 4476) cg gpc (by decide) i4092 (by decide)
    (by rw [x0]; decide)
  exact ⟨u, s1, c1, j1.pc, by rw [j1.regs, x0], j1.mem⟩

theorem child_next_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q : Nat} {t0 u g : State}
    (h : AtC e m a P lv w i s used acc q t0 u)
    (hgap : Ssz.Reference.childGap (descriptorAt m a.type) (levelAt (fun p => u.mem.read8 p) lv) q = false)
    (cg : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g)
    (gpc : g.pc = e.base + BitVec.ofNat 64 4096)
    (gregs : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (hchild : HoldsLevel (fun p => g.mem.read8 p) (w + 8)
      (Ssz.Reference.childLevel (descriptorAt m a.type) m (levelAt (fun p => u.mem.read8 p) lv) q).1)
    (unch : ∀ p, ¬(Ssz.Layout.Within (w + 8) 96 p ∨ Ssz.Layout.Within (lv + 64) 16 p) →
      (¬stack e p ∨ (S0 e.state).toNat ≤ p.toNat) → g.mem.read8 p = u.mem.read8 p) :
    ∃ g', Seg e.base e.sha (ret e) g g' (ncTr e.base e.state w) ∧ At31 e m a P (w + 8) (w + 104)
      (cSlot m a (levelAt (fun p => u.mem.read8 p) lv) q).1 (cSlot m a (levelAt (fun p => u.mem.read8 p) lv) q).2
      used acc g' ∧ LvSame (w + 8) g g' := by
  have c0 := h.cr
  have hf := (scr_fit he).1
  have r := room A
  have S0N := S0_toNat r.1
  obtain ⟨l1, l2, l3⟩ := st_fit c0.st
  have hmb : (fun p => u.mem.read8 p) = (fun p => t0.mem.read8 p) := by rw [h.mem]
  have stU : LevelState m (fun p => u.mem.read8 p) a lv w i s := by rw [hmb]; exact c0.st
  have lf := lv_fields stU
  have hmode : (levelAt (fun p => u.mem.read8 p) lv).mode ≠ modePacked := by
    show u64At _ lv ≠ _; rw [lf.1]; exact h.hmode
  have hq : q < (levelAt (fun p => u.mem.read8 p) lv).count := by
    show q < u64At _ (lv + 8); rw [lf.2.1]; exact h.hq
  have wc := BuildProofCall.work_child he stU hmode hq hgap
  obtain ⟨_, hcv, _⟩ := Ssz.Proofs.Reference.ChildPositions.child_slot_any m a.type i s _ q he.1.1 stU.level hmode hq hgap
  have cw72 := work_need_ge he.1.1 hcv.1
  have wsU : w + workSize (fun p => u.mem.read8 p) w = a.scratch + scratchSize m a.scratch := stU.wEnd
  have x28 : g.readReg64 (.gpr 28#5) = BitVec.ofNat 64 w := by
    rw [gregs 28#5 (by decide) (by decide), h.rg 28#5 (by decide), c0.x28]
  obtain ⟨u1, s1, c1, r1⟩ := hstep_addi (ret := ret e) cg gpc (by decide) i4096 (by decide) (by decide)
  have v20 : u1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (w + 8) := by
    rw [r1.val, x28, show ((0x008#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 8 from rfl, ofNat_add64]
  obtain ⟨u2, s2, c2, r2⟩ := hstep_addi (ret := ret e) c1 r1.pc (by decide) i4100 (by decide) (by decide)
  have v9 : u2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (w + 104) := by
    rw [r2.val, v20, show ((0x060#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 96 from rfl, ofNat_add64]
  have x28' : u2.readReg64 (.gpr 28#5) = BitVec.ofNat 64 w := by
    rw [r2.other 28#5 (by decide), r1.other 28#5 (by decide), x28]
  -- the work size word
  have ws8 : ∀ p, Ssz.Layout.Within w 8 p → g.mem.read8 p = u.mem.read8 p := fun p hp =>
    unch p (fun q' => by rcases q' with q' | q' <;> unfold Ssz.Layout.Within at hp q' <;> omega)
      (Or.inl (notStack A (Or.inr (Or.inr (by unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega)))))
  obtain ⟨u3, s3, c3, r3⟩ := hstep_ldr (ret := ret e) c2 r2.pc (by decide) i4104 (by decide) (by decide)
    (by rw [x28', BitVec.add_zero]; exact (perm8 A c2 (scr_hi he (N := w) (by omega) (by omega))).1)
  rw [x28', BitVec.add_zero] at s3 r3
  have wsG : workSize (fun p => g.mem.read8 p) w = workSize (fun p => u.mem.read8 p) w :=
    u64At_same (sameBytes_of_agree (fun p hp => ws8 p hp) (by omega))
  have v10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (workSize (fun p => u.mem.read8 p) w) := by
    rw [r3.val, r2.mem, r1.mem, read64_u64At (fun p => g.mem.read8 p) g.mem (fun _ => rfl)]
    exact congrArg (BitVec.ofNat 64) wsG
  obtain ⟨u4, s4, c4, r4⟩ := hstep_subi (ret := ret e) c3 r3.pc (by decide) i4108 (by decide) (by decide)
  have wlt : workSize (fun p => u.mem.read8 p) w < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have v10' : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (workSize (fun p => u.mem.read8 p) w - 104) := by
    rw [r4.val, v10, show ((0x068#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 104 from rfl,
      ofNat_sub64 (by omega) wlt]
  have v9' : u4.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (w + 104) := by
    rw [r4.other 9#5 (by decide), r3.other 9#5 (by decide), v9]
  have W104 : ∀ k, k < 8 → writable m a (BitVec.ofNat 64 (w + 104 + k)) := scr_hi he (by omega) (by omega)
  obtain ⟨u5, s5, c5, pc5, m5, g5, _⟩ := hstep_str (ret := ret e) c4 r4.pc (by decide) i4112
    (by rw [v9', BitVec.add_zero]; exact (perm8 A c4 W104).2)
    (fun p hp => by
      rw [v9', BitVec.add_zero, within_nat_iff (by omega)] at hp
      left; right; unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega)
  rw [v9', BitVec.add_zero, v10'] at m5
  rw [v9', BitVec.add_zero] at s5
  obtain ⟨u6, s6, c6, r6⟩ := hstep_mov (ret := ret e) c5 pc5 (by decide) i4116 (by decide) (by decide)
  obtain ⟨u7, s7, c7, j7⟩ := hstep_b (ret := ret e) (d := 3636) c6 r6.pc (by decide) i4120 (by decide)
  have m7 : u7.mem = (u3.mem).write64 (BitVec.ofNat 64 (w + 104)) (BitVec.ofNat 64 (workSize (fun p => u.mem.read8 p) w - 104)) := by
    rw [j7.mem, r6.mem, m5, r4.mem]
  have m3 : u3.mem = g.mem := by rw [r3.mem, r2.mem, r1.mem]
  rw [m3] at m7
  have out104 : ∀ p, ¬Ssz.Layout.Within (w + 104) 8 p → u7.mem.read8 p = g.mem.read8 p := fun p hp => by
    rw [m7]; exact read8_write64_out _ _ _ _ (by rw [within_nat_iff (by omega)]; exact hp)
  have C1 : Seg e.base e.sha (ret e) g u4 [pev e.base 4096 (S0 e.state), pev e.base 4100 (S0 e.state),
      aev e.base 4104 (S0 e.state) false (BitVec.ofNat 64 w), pev e.base 4108 (S0 e.state)] :=
    s1.trans (s2.trans (s3.trans s4))
  have C2 : Seg e.base e.sha (ret e) u4 u7 [aev e.base 4112 (S0 e.state) true (BitVec.ofNat 64 (w + 104)),
      pev e.base 4116 (S0 e.state), pev e.base 4120 (S0 e.state)] := s5.trans (s6.trans s7)
  have ne : ∀ k : BitVec 5, k.toNat < 19 → ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ k := fun k hk j h1 q => by
    subst q; omega
  have rg7 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 28 → j ≠ 20#5 → j ≠ 28#5 →
      u7.readReg64 (.gpr j) = t0.readReg64 (.gpr j) := by
    intro j h1 h2 h20 h28
    rw [j7.regs, r6.other j h28, g5, r4.other j (ne _ (by decide) j h1), r3.other j (ne _ (by decide) j h1),
      r2.other j (ne _ (by decide) j h1), r1.other j h20, gregs j h1 (by omega), h.rg j h1]
  have hs : ∀ p, Prot0 e m a P used p → u7.mem.read8 p = t0.mem.read8 p := by
    intro p hp
    obtain ⟨_, _, _, _, hBS, _⟩ := id he
    unfold Ssz.Layout.Apart at hBS
    have bf := br_fit he
    have nsc : ¬(a.scratch + 160 ≤ p.toNat ∧ p.toNat < a.scratch + scratchSize m a.scratch) ∧
        (¬stack e p ∨ (S0 e.state).toNat ≤ p.toNat) := by
      rcases hp with hp | hp | hp | ⟨hP, hp⟩
      · refine ⟨fun q' => ?_, Or.inl (setKeep_ns he A big hp)⟩
        have := setKeep_in_scr he A hp (by omega) (by omega); omega
      · have := (within_S0 A (c := 152) (n := 8) (by omega) p).mp hp
        refine ⟨fun q' => ?_, Or.inr (by omega)⟩
        exact notStack A (Or.inr (Or.inr (by unfold scratchBytes Ssz.Layout.Within; omega)))
          (frame_within A (c := 152) (k := 8) (by omega) hp)
      · unfold Ssz.Layout.Within at hp
        exact ⟨fun q' => by omega, Or.inl (notStack A (Or.inr (Or.inl (by unfold Ssz.Layout.Within; omega))))⟩
      · obtain ⟨_, _, hb⟩ := c0.head hP
        have ud := c0.usedLe
        have e1 : 32 * (dN m a - used) + 32 * used = 32 * dN m a := by omega
        unfold Ssz.Layout.Within at hp
        exact ⟨fun q' => by omega, Or.inl (notStack A (Or.inr (Or.inl (by unfold Ssz.Layout.Within; omega))))⟩
    rw [out104 p (fun q' => nsc.1 (by unfold Ssz.Layout.Within at q'; omega)),
      unch p (fun q' => nsc.1 (by rcases q' with q' | q' <;> unfold Ssz.Layout.Within at q' <;> omega)) nsc.2, h.mem]
  have hchild' : HoldsLevel (fun p => u7.mem.read8 p) (w + 8)
      (Ssz.Reference.childLevel (descriptorAt m a.type) m (levelAt (fun p => u.mem.read8 p) lv) q).1 :=
    holds_same hchild (sameBytes_of_agree (fun p hp => out104 p (by unfold Ssz.Layout.Within at hp ⊢; omega))
      (by omega))
  have hwork : HoldsU64 (fun p => u7.mem.read8 p) (w + 104) (workSize (fun p => u.mem.read8 p) w - 104) :=
    ⟨by omega, by rw [u64At_read64 _ u7.mem (fun _ => rfl), m7, read64_write64_same, toNat_ofNat_lt (by omega)]⟩
  have st' := BuildProofCall.nextState he stU hmode hq hgap hchild' hwork
  have lvs : SameBytes (fun p => g.mem.read8 p) (fun p => u7.mem.read8 p) (w + 8) 96 :=
    sameBytes_of_agree (fun p hp => out104 p (by unfold Ssz.Layout.Within at hp ⊢; omega)) (by omega)
  refine ⟨u7, C1.trans C2, ⟨Cr.build he c0 c7 (fun j h1 h2 h20 => rg7 j h1 (by omega) h20 (fun q' => by subst q'; simp at h2))
    (by rw [j7.regs, r6.other 20#5 (by decide), g5, r4.other 20#5 (by decide), r3.other 20#5 (by decide),
      r2.other 20#5 (by decide), v20])
    (by rw [rg7 27#5 (by decide) (by decide) (by decide) (by decide), c0.x27])
    (by rw [j7.regs, r6.val, g5, v9']) hs st' c0.usedLe c0.len
    (fun hP => written_of he hP (c0.head hP).2.2 (c0.len hP) c0.usedLe (c0.nodes hP) hs), j7.pc⟩,
    fun k hk => lvs k (by omega)⟩
end

end Ssz.ARM64.ssz_build_proof
