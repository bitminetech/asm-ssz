import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.SetupB

/-!
`ssz_subtree_root` when `lo < count`, from the `cbz` on `level.mode` (6064) to the leaf
loop (6088), and the whole setup from the `b.lo` (`setup`).
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem wr8 (A : Adm e m a) {M : Arm64.Memory} (k : Keep e.state.mem M) {N : Nat} (hN : N + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within N 8 p → SubtreeRoot.writable m a p) :
    M.canWrite (BitVec.ofNat 64 N) 8 = true := by
  apply caller_write_of_bytes
  intro i hi
  exact perm_wr A k (h _ (by rw [← within_nat_iff hN]; exact within_offset _ i 8 hi (by omega)))

theorem rdok_wr (A : Adm e m a) {N : Nat} (hN : N + 8 ≤ 2 ^ 64) {V : BitVec 64 → Prop}
    (h : ∀ p, Ssz.Layout.Within N 8 p → SubtreeRoot.writable m a p) (hV : ∀ p, Ssz.Layout.Within N 8 p → ¬V p) :
    RdOk (s0 e.state) V (BitVec.ofNat 64 N) := by
  refine ⟨fun i hi => ?_, fun p hp => ?_⟩
  · rw [m0_eq]
    exact enter_canRead _ _ _ _ 1 (A.writePerm _ (h _ (within_offset_nat hN hi))).1
  · rw [within_nat_iff hN] at hp; exact hV p hp

/-- The local at SP + 112 is not in the leaf work's size word. -/
theorem local_notLw (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    (hm : (SubtreeRoot.L m a).mode ≠ modePacked) {p : BitVec 64} (hp : Within (S0 e.state + 96#64) 32 p) :
    ¬Within (BitVec.ofNat 64 (lw m a)) 8 p := by
  intro hw
  have hlw := (nums he).2.2.2.2.1
  have hW := (nums he).2.1
  have hsz : sz m a = workSize m a.work := rfl
  have h1 := lw_writable he hz hm p ((within_nat_iff (by have := lws_ge he hz hm; unfold levelSize at this; omega) p).mp hw)
  exact notStack A (Or.inr h1) (local_stack he A hp)

theorem local_self {S : BitVec 64} {c : Nat} (h1 : 96 ≤ c) (h2 : c + 8 ≤ 128) :
    Within (S + 96#64) 32 (S + BitVec.ofNat 64 c) :=
  local_within h1 h2 (by unfold Within; simp)

theorem l112_byte (S : BitVec 64) {i : Nat} (hi : i < 8) : Within (S + 96#64) 32 (S + 112#64 + BitVec.ofNat 64 i) := by
  rw [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, add_lit]
  exact local_self (by omega) (by omega)

theorem setup_c (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a) {u f : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (W0 e.state) f) (ho : HeadOut e.base e.state u) (bo : BOut e m a u f)
    (hu : u.mem = (s0 e.state).mem) :
    ∃ g evs, Seg e.base e.sha (e.state.readReg64 (x 30)) f g evs ∧ Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g ∧
      SOut e m a g ∧ evs.length ≤ 7 ∧
      Good e (SubtreeRoot.readable m a) (SubtreeRoot.writable m a) names (Bnd m a) evs := by
  have r := room he A
  obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
  have hsz : sz m a = workSize m a.work := rfl
  have d := S0_dist he A
  have hmF := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m a.level
  have hmode : (SubtreeRoot.L m a).mode = u64At m a.level := rfl
  have ft := fit A
  have lwF : lw m a < 2 ^ 64 := by omega
  -- the registers kept from the head
  have f19 : f.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx := by
    rw [bo.regs _ (by decide) (by decide) (by decide) (by decide) (by decide), ho.x19]; exact reg0 A
  have f20 : f.readReg64 (.gpr 20#5) = BitVec.ofNat 64 a.level := by
    rw [bo.regs _ (by decide) (by decide) (by decide) (by decide) (by decide), ho.x20]; exact reg1 A
  have f21 : f.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (lo m a) := by
    rw [bo.regs _ (by decide) (by decide) (by decide) (by decide) (by decide), ho.x21, lo_val he A]
  have f22 : f.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (dp m a) := by
    rw [bo.regs _ (by decide) (by decide) (by decide) (by decide) (by decide), ho.x22, dp_val he A]
  have f23 : f.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a.work := by
    rw [bo.regs _ (by decide) (by decide) (by decide) (by decide) (by decide), ho.x23]; exact reg3 A
  have f24 : f.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a.out := by
    rw [bo.regs _ (by decide) (by decide) (by decide) (by decide) (by decide), ho.x24]; exact reg4 A
  have fmem : f.mem = (s0 e.state).mem.write64 (S0 e.state + 112#64) (BitVec.ofNat 64 (lw m a)) := by
    rw [bo.mem, hu]
  have fout : ∀ p, ¬Within (S0 e.state + 96#64) 32 p → f.mem.read8 p = (s0 e.state).mem.read8 p := by
    intro p hp
    rw [fmem, read8_write64_out _ _ _ _ (fun h => hp (local_within (c := 112) (by omega) (by omega) h))]
  have f112 : f.mem.read64 (S0 e.state + 112#64) = BitVec.ofNat 64 (lw m a) := by
    rw [fmem, read64_write64_same]
  by_cases hp : (SubtreeRoot.L m a).mode = modePacked
  · -- packed: no size word
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_taken (ret := e.state.readReg64 (x 30)) (d := 6084) c bo.pc (by decide) i6064
      (by decide) (by rw [bo.x13, hp]; rfl)
    obtain ⟨g, s2, c2, r2⟩ := step_movz (ret := e.state.readReg64 (x 30)) c1 j1.pc (by decide) i6084 (by decide)
      (by decide)
    have gm : g.mem = f.mem := by rw [r2.mem, j1.mem]
    have gr : ∀ j : BitVec 5, j ≠ 26#5 → g.readReg64 (.gpr j) = f.readReg64 (.gpr j) := fun j h => by
      rw [r2.other _ h, j1.regs]
    refine ⟨g, _, s1.trans s2, c2.widen (fun p h => w0_wall (Bnd m a) (SubtreeRoot.writable m a) h),
      ⟨r2.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd hp h, ?_⟩, by simp, ?_⟩
    · rw [gr _ (by decide), f19]
    · rw [gr _ (by decide), f20]
    · rw [gr _ (by decide), f21]
    · rw [gr _ (by decide), f22]
    · rw [gr _ (by decide), f23]
    · rw [gr _ (by decide), f24]
    · rw [gr _ (by decide), bo.x25]
    · rw [r2.val]; rfl
    · rw [gr _ (by decide), bo.x27]
    · rw [gr _ (by decide), bo.x28]
    · rw [gm, f112]
    · intro p hp1 _; rw [gm, fout p hp1]
    · apply good_of_own
      intro ev hev
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with rfl | rfl <;> exact ownOk_pev d
  · -- not packed: the leaf work's size word
    have hlg := lws_ge he hz hp
    unfold levelSize at hlg
    have nz : f.readReg64 (.gpr 13#5) ≠ 0#64 := by
      rw [bo.x13]; intro h
      have := congrArg BitVec.toNat h
      rw [toNat_ofNat_lt (by rw [hmode]; exact hmF)] at this
      exact hp this
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := e.state.readReg64 (x 30)) c bo.pc (by decide) i6064 nz
    obtain ⟨u2, s2, c2, r2⟩ := step_subr (ret := e.state.readReg64 (x 30)) c1 j1.pc (by decide) i6068 (by decide)
      (by decide)
    have x11 : u2.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (lw m a - a.work) := by
      rw [r2.val, j1.regs, j1.regs, bo.x10, f23, sub_ofNat lwF (by omega)]
    have hwk : ∀ p, Ssz.Layout.Within (a.work + 0) 8 p → SubtreeRoot.writable m a p := fun p hp =>
      Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; rw [← hsz]; omega))
    have rK0 : rK e.state + 0#64 = BitVec.ofNat 64 (a.work + 0) := by
      show e.state.readReg64 (.gpr 3#5) + BitVec.ofNat 64 0 = _
      rw [reg3 A, ← BitVec.ofNat_add]
    have okW : RdOk (s0 e.state) (W0 e.state) (rK e.state + 0#64) := by
      rw [rK0]
      exact rdok_wr A (by omega) hwk (fun p hp hw => notStack A (Or.inr (hwk p hp)) (w0_stack he A hw))
    have u23 : u2.readReg64 (.gpr 23#5) = rK e.state := by
      rw [r2.other _ (by decide), j1.regs, f23]; exact (reg3 A).symm
    obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i6072 (by decide)
      (by decide) u23 okW
    have v3 : (s0 e.state).mem.read64 (rK e.state + 0#64) = BitVec.ofNat 64 (sz m a) := by
      rw [rK0, rd0 he A (by omega) (fun p hp => Or.inr (hwk p hp)), Nat.add_zero]; rfl
    obtain ⟨u4, s4, c4, r4⟩ := step_subr (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i6076 (by decide)
      (by decide)
    have x12 : u4.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (lws m a) := by
      rw [r4.val, r3.val, v3, r3.other _ (by decide), x11, sub_ofNat (by omega) (by omega)]; rfl
    have x10 : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (lw m a) := by
      rw [r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide), j1.regs, bo.x10]
    have m4 : u4.mem = f.mem := by rw [r4.mem, r3.mem, r2.mem, j1.mem]
    have k4 : Keep e.state.mem u4.mem := (enter_keep _).trans c4.keep
    have lwW := lw_writable he hz hp
    obtain ⟨u5, s5, c5, p5, m5, o5, _⟩ := step_str (ret := e.state.readReg64 (x 30))
      (c4.widen (fun p h => w0_wall (Bnd m a) (SubtreeRoot.writable m a) h)) r4.pc (by decide) i6080
      (by rw [x10, BitVec.add_zero]; exact wr8 A k4 (by omega) lwW)
      (fun p hp => by rw [x10, BitVec.add_zero, within_nat_iff (by omega)] at hp; exact Or.inl (lwW p hp))
    rw [x10, BitVec.add_zero, x12, m4] at m5
    rw [x10, BitVec.add_zero] at s5
    obtain ⟨g, s6, c6, r6⟩ := step_movz (ret := e.state.readReg64 (x 30)) c5 p5 (by decide) i6084 (by decide)
      (by decide)
    have gm : g.mem = f.mem.write64 (BitVec.ofNat 64 (lw m a)) (BitVec.ofNat 64 (lws m a)) := by rw [r6.mem, m5]
    have gr : ∀ j : BitVec 5, j ≠ 26#5 → j ≠ 11#5 → j ≠ 12#5 → g.readReg64 (.gpr j) = f.readReg64 (.gpr j) :=
      fun j h26 h11 h12 => by
        rw [r6.other _ h26, o5, r4.other _ h12, r3.other _ h12, r2.other _ h11, j1.regs]
    refine ⟨g, _, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6)))), c6,
      ⟨r6.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, ?_⟩
    · rw [gr _ (by decide) (by decide) (by decide), f19]
    · rw [gr _ (by decide) (by decide) (by decide), f20]
    · rw [gr _ (by decide) (by decide) (by decide), f21]
    · rw [gr _ (by decide) (by decide) (by decide), f22]
    · rw [gr _ (by decide) (by decide) (by decide), f23]
    · rw [gr _ (by decide) (by decide) (by decide), f24]
    · rw [gr _ (by decide) (by decide) (by decide), bo.x25]
    · rw [r6.val]; rfl
    · rw [gr _ (by decide) (by decide) (by decide), bo.x27]
    · rw [gr _ (by decide) (by decide) (by decide), bo.x28]
    · rw [gm]
      refine Eq.trans (read64_congr fun i hi => ?_) f112
      rw [read8_write64_out _ _ _ _ (local_notLw he A hz hp (l112_byte _ hi))]
    · intro _
      exact holds_of_read (by rw [gm, read64_write64_same]) (by omega)
    · intro p hp1 hp2
      rw [gm, read8_write64_out _ _ _ _ (fun h => hp2 hp ((within_nat_iff (by omega) p).mp h)), fout p hp1]
    · apply good_of_own
      intro ev hev
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ownOk_pev d
      · exact ownOk_pev d
      · exact ownOk_aev d fun p hp => by
          rw [rK0, within_nat_iff (by omega)] at hp
          exact Or.inr (Or.inr ⟨fun h => absurd h (by decide), fun _ => Or.inr (hwk p hp)⟩)
      · exact ownOk_pev d
      · exact ownOk_aev d fun p hp => by
          rw [within_nat_iff (by omega)] at hp
          exact Or.inr (Or.inr ⟨fun _ => lwW p hp, fun _ => Or.inr (lwW p hp)⟩)
      · exact ownOk_pev d

end

end Ssz.ARM64.ssz_subtree_root.T
