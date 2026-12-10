import SszProofs.ARM64.ssz_subtree_root.PubCloseTwo
import SszProofs.ARM64.ssz_subtree_root.SetupC

/-!
`setup_a_x`, `setup_c_x`, `zero_path_x`: the setup parts and the zero path of
`ssz_subtree_root` with exact event lists (`aTr`, `cTr`, `zTr`: functions of the
placement, SP, argument registers, public numbers and branch flags). Copies of
`setup_a`, `setup_c` and `zero_path` with the event list in the statement.
-/

namespace Ssz.ARM64.ssz_subtree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def aTr (base S : BitVec 64) : Bool → List Event
  | true => [pev base 1484 S, pev base 1516 S, pev base 1520 S, pev base 1524 S]
  | false => [pev base 1484 S, pev base 1516 S, pev base 1520 S, pev base 1524 S, pev base 1528 S,
      pev base 1532 S, pev base 1536 S, pev base 1540 S]

def cTr (base S K L : BitVec 64) : Bool → List Event
  | true => [pev base 1568 S, pev base 1588 S]
  | false => [pev base 1568 S, pev base 1572 S, aev base 1576 S false (K + 0#64), pev base 1580 S,
      aev base 1584 S true L, pev base 1588 S]

def zTr (base S C Z O : BitVec 64) : List Event :=
  [pev base 1484 S, aev base 1488 S false (C + 40#64), pev base 1492 S] ++
    (copyTr base 1496 S Z O ++ ([pev base 1512 S] ++ tailTr base S))

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem setup_a_x (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a) {u : State}
    {W : BitVec 64 → Prop} (c : Ctx e.base e.sha (s0 e.state) F18 W u) (ho : HeadOut e.base e.state u) :
    ∃ t, Seg e.base e.sha (e.state.readReg64 (x 30)) u t (aTr e.base (S0 e.state) (decide (64 ≤ dp m a))) ∧
      Ctx e.base e.sha (s0 e.state) F18 W t ∧ AOut e m a u t := by
  have hd := dp_le he
  have hlo := lo_lt m a
  have hc := cnt_lt m a
  have holds : ConditionHolds .CC u.pstate = true := by
    rw [ho.pstate, lo_val he A, cnt_val he A, cc_ofNat hlo hc]; simpa using hz
  obtain ⟨u1, s1, c1, j1⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 1516) c ho.pc (by decide)
    i1484 (by decide) holds
  obtain ⟨u2, s2, c2, r2⟩ := step_subr (ret := e.state.readReg64 (x 30)) c1 j1.pc (by decide) i1516 (by decide)
    (by decide)
  have x25 : u2.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (cnt m a - lo m a) := by
    rw [r2.val, j1.regs, j1.regs, ho.x9, ho.x21, lo_val he A, cnt_val he A, sub_ofNat hc (by omega)]
  have x22 : u2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (dp m a) := by
    rw [r2.other _ (by decide), j1.regs, ho.x22, dp_val he A]
  obtain ⟨u3, s3, c3, r3⟩ := step_cmpi (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i1520
  rw [x22] at r3
  have e64 : ((0x040#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 64 := by decide
  rw [e64] at r3
  by_cases h64 : 64 ≤ dp m a
  · -- depth 64: no cap
    obtain ⟨u4, s4, c4, j4⟩ := step_bcond_taken (ret := e.state.readReg64 (x 30)) (d := 1544) c3 r3.pc (by decide)
      i1524 (by decide) (by rw [r3.pstate, cs_ofNat (by omega) (by decide)]; simpa using h64)
    refine ⟨u4, (by rw [decide_eq_true h64]; simpa only [aTr, List.cons_append, List.nil_append] using s1.trans (s2.trans (s3.trans s4))),
      c4, ⟨j4.pc, ?_, ?_, ?_⟩⟩
    · rw [j4.mem, r3.mem, r2.mem, j1.mem]
    · rw [j4.regs, r3.regs, x25]
      unfold mm subtreeLeaves; rw [if_neg (by omega)]
    · intro j h25 _
      rw [j4.regs, r3.regs, r2.other _ h25, j1.regs]
  · -- depth below 64: m := min(count - lo, 2^depth)
    have hdl : dp m a < 64 := by omega
    obtain ⟨u4, s4, c4, j4⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i1524
      (by rw [r3.pstate, cs_ofNat (by omega) (by decide)]; simpa using hdl)
    obtain ⟨u5, s5, c5, r5⟩ := step_movz (ret := e.state.readReg64 (x 30)) c4 j4.pc (by decide) i1528 (by decide)
      (by decide)
    obtain ⟨u6, s6, c6, r6⟩ := step_lslv (ret := e.state.readReg64 (x 30)) c5 r5.pc (by decide) i1532 (by decide)
      (by decide)
    have x10 : u6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (2 ^ dp m a) := by
      rw [r6.val, r5.val, r5.other _ (by decide), j4.regs, r3.regs, x22, toNat_ofNat_lt (by omega),
        Nat.mod_eq_of_lt hdl, one_shl hdl]
    have x25' : u6.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (cnt m a - lo m a) := by
      rw [r6.other _ (by decide), r5.other _ (by decide), j4.regs, r3.regs, x25]
    obtain ⟨u7, s7, c7, r7⟩ := step_cmp (ret := e.state.readReg64 (x 30)) c6 r6.pc (by decide) i1536
    obtain ⟨u8, s8, c8, r8⟩ := step_csel_rr (ret := e.state.readReg64 (x 30)) c7 r7.pc (by decide) i1540
      (by decide) (by decide)
    have hp2 : 2 ^ dp m a < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hdl
    refine ⟨u8, (by rw [decide_eq_false h64]; simpa only [aTr, List.cons_append, List.nil_append] using s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))), c8,
      ⟨r8.pc, ?_, ?_, ?_⟩⟩
    · rw [r8.mem, r7.mem, r6.mem, r5.mem, j4.mem, r3.mem, r2.mem, j1.mem]
    · rw [r8.val, r7.pstate, r7.regs, r7.regs, x10, x25', c_ofNat (by omega) hp2]
      unfold mm subtreeLeaves; rw [if_pos hdl]
      by_cases hle : 2 ^ dp m a ≤ cnt m a - lo m a
      · simp only [hle, decide_true, Bool.true_eq_false, ite_false]
        rw [Nat.min_eq_right hle]
      · simp only [hle, decide_false, ite_true]
        rw [Nat.min_eq_left (by omega)]
    · intro j h25 h10
      rw [r8.other _ h25, r7.regs, r6.other _ h10, r5.other _ h10, j4.regs, r3.regs, r2.other _ h25, j1.regs]

theorem setup_c_x (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a) {u f : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (W0 e.state) f) (ho : HeadOut e.base e.state u) (bo : BOut e m a u f)
    (hu : u.mem = (s0 e.state).mem) :
    ∃ g, Seg e.base e.sha (e.state.readReg64 (x 30)) f g
        (cTr e.base (S0 e.state) (rK e.state) (BitVec.ofNat 64 (lw m a))
          (decide ((SubtreeRoot.L m a).mode = modePacked))) ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g ∧ SOut e m a g := by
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
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_taken (ret := e.state.readReg64 (x 30)) (d := 1588) c bo.pc (by decide) i1568
      (by decide) (by rw [bo.x13, hp]; rfl)
    obtain ⟨g, s2, c2, r2⟩ := step_movz (ret := e.state.readReg64 (x 30)) c1 j1.pc (by decide) i1588 (by decide)
      (by decide)
    have gm : g.mem = f.mem := by rw [r2.mem, j1.mem]
    have gr : ∀ j : BitVec 5, j ≠ 26#5 → g.readReg64 (.gpr j) = f.readReg64 (.gpr j) := fun j h => by
      rw [r2.other _ h, j1.regs]
    refine ⟨g, (by rw [decide_eq_true hp]; simpa only [cTr, List.cons_append, List.nil_append] using s1.trans s2),
      c2.widen (fun p h => w0_wall (Bnd m a) (SubtreeRoot.writable m a) h),
      ⟨r2.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd hp h, ?_⟩⟩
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
  · -- not packed: the leaf work's size word
    have hlg := lws_ge he hz hp
    unfold levelSize at hlg
    have nz : f.readReg64 (.gpr 13#5) ≠ 0#64 := by
      rw [bo.x13]; intro h
      have := congrArg BitVec.toNat h
      rw [toNat_ofNat_lt (by rw [hmode]; exact hmF)] at this
      exact hp this
    obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := e.state.readReg64 (x 30)) c bo.pc (by decide) i1568 nz
    obtain ⟨u2, s2, c2, r2⟩ := step_subr (ret := e.state.readReg64 (x 30)) c1 j1.pc (by decide) i1572 (by decide)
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
    obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i1576 (by decide)
      (by decide) u23 okW
    have v3 : (s0 e.state).mem.read64 (rK e.state + 0#64) = BitVec.ofNat 64 (sz m a) := by
      rw [rK0, rd0 he A (by omega) (fun p hp => Or.inr (hwk p hp)), Nat.add_zero]; rfl
    obtain ⟨u4, s4, c4, r4⟩ := step_subr (ret := e.state.readReg64 (x 30)) c3 r3.pc (by decide) i1580 (by decide)
      (by decide)
    have x12 : u4.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (lws m a) := by
      rw [r4.val, r3.val, v3, r3.other _ (by decide), x11, sub_ofNat (by omega) (by omega)]; rfl
    have x10 : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (lw m a) := by
      rw [r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide), j1.regs, bo.x10]
    have m4 : u4.mem = f.mem := by rw [r4.mem, r3.mem, r2.mem, j1.mem]
    have k4 : Keep e.state.mem u4.mem := (enter_keep _).trans c4.keep
    have lwW := lw_writable he hz hp
    obtain ⟨u5, s5, c5, p5, m5, o5, _⟩ := step_str (ret := e.state.readReg64 (x 30))
      (c4.widen (fun p h => w0_wall (Bnd m a) (SubtreeRoot.writable m a) h)) r4.pc (by decide) i1584
      (by rw [x10, BitVec.add_zero]; exact wr8 A k4 (by omega) lwW)
      (fun p hp => by rw [x10, BitVec.add_zero, within_nat_iff (by omega)] at hp; exact Or.inl (lwW p hp))
    rw [x10, BitVec.add_zero, x12, m4] at m5
    rw [x10, BitVec.add_zero] at s5
    obtain ⟨g, s6, c6, r6⟩ := step_movz (ret := e.state.readReg64 (x 30)) c5 p5 (by decide) i1588 (by decide)
      (by decide)
    have gm : g.mem = f.mem.write64 (BitVec.ofNat 64 (lw m a)) (BitVec.ofNat 64 (lws m a)) := by rw [r6.mem, m5]
    have gr : ∀ j : BitVec 5, j ≠ 26#5 → j ≠ 11#5 → j ≠ 12#5 → g.readReg64 (.gpr j) = f.readReg64 (.gpr j) :=
      fun j h26 h11 h12 => by
        rw [r6.other _ h26, o5, r4.other _ h12, r3.other _ h12, r2.other _ h11, j1.regs]
    refine ⟨g, (by rw [decide_eq_false hp]; simpa only [cTr, List.cons_append, List.nil_append] using s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))),
      c6, ⟨r6.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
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

theorem zero_path_x (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : cnt m a ≤ lo m a) {u : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (W0 e.state) u) (ho : HeadOut e.base e.state u) :
    ∃ fin, Walk e.base e.sha (e.state.readReg64 (x 30)) u fin
      (zTr e.base (S0 e.state) (rC e.state) (BitVec.ofNat 64 (ctxZero m a.ctx + 32 * dp m a)) (BitVec.ofNat 64 a.out)) ∧
      ∀ i, i < 80 → fin.mem.read8 (addr (a.level + i)) = m (addr (a.level + i)) := by
  have r := room he A
  have hd := dp_le he
  obtain ⟨_, hW, hhN, hlw, hlws, _, _⟩ := nums he
  have hsz : sz m a = workSize m a.work := rfl
  have sz72 : 72 ≤ workSize m a.work ∧ a.work + workSize m a.work < 2 ^ 64 := by
    rw [← hsz]; rw [hlw, hhN] at hlws; omega
  have zF := zero_fits he
  have cF := ctx_fits he
  have ft := fit A
  have kU : Keep e.state.mem u.mem := (enter_keep _).trans c.keep
  -- 1484: b.lo falls through
  have fails : ConditionHolds .CC u.pstate = false := by
    rw [ho.pstate, lo_val he A, cnt_val he A, cc_ofNat (lo_lt m a) (cnt_lt m a)]
    simp only [decide_eq_false_iff_not, Nat.not_lt]; exact hz
  obtain ⟨u1, s1, c1, j1⟩ := step_bcond_next (ret := e.state.readReg64 (x 30)) c ho.pc (by decide) i1484 fails
  -- 1488: x10 := ctx.zero
  have okZ : RdOk (s0 e.state) (W0 e.state) (rC e.state + 40#64) := by
    rw [show rC e.state + 40#64 = rC e.state + BitVec.ofNat 64 40 from rfl, rC_add A 40]
    exact rdok_w0 he A (by omega) (ctx_rd he (k := 40) (by omega))
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := e.state.readReg64 (x 30)) c1 j1.pc (by decide) i1488 (by decide)
    (by decide) (by rw [j1.regs, ho.x19]) okZ
  rw [zero_val he A] at r2
  -- 1492: x10 += depth << 5
  obtain ⟨u3, s3, c3, r3⟩ := step_addl (ret := e.state.readReg64 (x 30)) c2 r2.pc (by decide) i1492 (by decide)
    (by decide) (by decide)
  have x10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (ctxZero m a.ctx + 32 * dp m a) := by
    rw [r3.val, r2.val, r2.other _ (by decide), j1.regs, ho.x22, dp_val he A, add_shl5]
  have x24 : u3.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a.out := by
    rw [r3.other _ (by decide), r2.other _ (by decide), j1.regs, ho.x24]; exact reg4 A
  have m3 : u3.mem = (s0 e.state).mem := by rw [r3.mem, r2.mem, j1.mem, ho.mem]
  have k3 : Keep e.state.mem u3.mem := (enter_keep _).trans c3.keep
  have oF : a.out + 32 ≤ 2 ^ 64 := by have := he.2.2.2.2.2.2.2.2.2.1.2; unfold Fits at this; exact this
  have srcR : ∀ p, Ssz.Layout.Within (ctxZero m a.ctx + 32 * dp m a) 32 p → SubtreeRoot.readable m a p :=
    zero_rd he hd
  -- COPY32 out <- zero[depth]
  obtain ⟨u4, s4, c4, p4, m4, _⟩ := copy_seg (ret := e.state.readReg64 (x 30))
    (c3.widen (fun p h => w0_wall (Bnd m a) (SubtreeRoot.writable m a) h)) r3.pc
    (by decide) (by decide) (by decide) (by decide) i1496 i1500 i1504 i1508 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) x10 x24
    (fun k hk => perm_rd A k3 (Or.inl (srcR _ (within_offset_nat (by omega) hk))))
    (fun k hk => perm_wr A k3 (Or.inl (within_offset_nat oF hk)))
    (fun p hp => Or.inl (Or.inl ((within_nat_iff oF p).mp hp)))
  -- 1512: b 90f
  obtain ⟨u5, s5, c5, j5⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 1880) c4 p4 (by decide) i1512 (by decide)
  obtain ⟨fin, wT, finMem, rt, x0⟩ := tail he A c5 j5.pc
  refine ⟨fin, by simpa only [zTr, List.cons_append, List.nil_append, List.append_assoc] using s1.walk (s2.walk (s3.walk (s4.walk (s5.walk wT)))), ?_⟩
  intro i hi
  have h11 := he.2.2.2.2.2.2.2.2.2.2.1
  have h13 := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF := level_fit he
  unfold Ssz.Layout.Apart at h11 h13; unfold levelSize at h13
  have hp : Ssz.Layout.Within a.level 80 (addr (a.level + i)) := by
    unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hr : SubtreeRoot.readable m a (addr (a.level + i)) :=
    Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))
  have ns := notStack A (Or.inl hr)
  rw [finMem, j5.mem, m4, copy_out _ oF (by
    unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), m3]
  exact m0_byte he A ns

end

end Ssz.ARM64.ssz_subtree_root
