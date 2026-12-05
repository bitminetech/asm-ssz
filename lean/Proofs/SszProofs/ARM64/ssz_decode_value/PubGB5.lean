import SszProofs.ARM64.ssz_decode_value.PubGB4

/-!
Public trace, group B, one run: the head of a `ByteList` part (5664 to 5704) with its events.

`bytelist_ev`: a refusal `LIMIT`, a refusal `TRUNCATED`, or the state at 7052 with the cursor words and the
walk state `blSt`, each with the events of its stretch.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At ctxWrite u64Bytes partRefBytes bytesAt byteAt roundUp8)
open Ssz.Reference (DState decStep decFinish)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt step_part)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- 5664 to 5672. -/
def blHeadEv1 (base sp : BitVec 64) (node : Nat) : List Event :=
  [aev base 5664 sp false (BitVec.ofNat 64 node + BitVec.ofNat 64 8), pev base 5668 sp, pev base 5672 sp]

/-- 5676 to 5692. -/
def blHeadEv2 (base sp : BitVec 64) (ctx cursor : Nat) : List Event :=
  [aev base 5676 sp false (BitVec.ofNat 64 cursor + BitVec.ofNat 64 0),
    aev base 5680 sp false (BitVec.ofNat 64 ctx + BitVec.ofNat 64 24), pev base 5684 sp, pev base 5688 sp, pev base 5692 sp]

/-- 5696 to 5704. -/
def blHeadEv3 (base sp : BitVec 64) (cursor : Nat) : List Event :=
  [pev base 5696 sp, aev base 5700 sp true (BitVec.ofNat 64 cursor + BitVec.ofNat 64 0),
    aev base 5704 sp false (BitVec.ofNat 64 cursor + BitVec.ofNat 64 8)]

theorem ErrOut.of_eq {e : Env} {m : Bytes} {a : Args} {u₀ : State} {evs₀ L L' : List Event} {c : Nat}
    (h : L = L') (x : ErrOut e m a u₀ evs₀ L c) : ErrOut e m a u₀ evs₀ L' c := by subst h; exact x

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A `ByteList` part from 5664. -/
theorem bytelist_ev (he : entry m a) (A : Adm e m a) (bl : BaseLe)
    {u₀ u : State} {evs₀ L : List Event} {r b : Nat} {stp : DState} (core : Acc e m a u₀ evs₀ u L)
    (pc : u.pc = e.base + BitVec.ofNat 64 5664)
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hk : (nd m a).kind = Ssz.Layout.kindByteList)
    (pr : PartRegs m a u r b) (cur : CurAt m a u stp) :
    ((nd m a).length < scope m a ∧
      ErrOut e m a u₀ evs₀ (L ++ blHeadEv1 e.base (T0 e).sp a.node ++ [pev e.base 7128 (T0 e).sp, pev e.base 7132 (T0 e).sp]) 17) ∨
    (¬ (nd m a).length < scope m a ∧ endAddr m a - pos m a < scope m a ∧
      ErrOut e m a u₀ evs₀ (L ++ blHeadEv1 e.base (T0 e).sp a.node ++ blHeadEv2 e.base (T0 e).sp a.ctx a.cursor ++
        [pev e.base 7104 (T0 e).sp, pev e.base 7108 (T0 e).sp]) 5) ∨
    (¬ (nd m a).length < scope m a ∧ ¬ endAddr m a - pos m a < scope m a ∧
      ∃ v, Acc e m a u₀ evs₀ v (L ++ blHeadEv1 e.base (T0 e).sp a.node ++ blHeadEv2 e.base (T0 e).sp a.ctx a.cursor ++
        blHeadEv3 e.base (T0 e).sp a.cursor ++
        blTailEv e.base (T0 e).sp a.ctx a.cursor r stp.pos stp.next (scope m a) (writes m a)) ∧
        v.pc = e.base + BitVec.ofNat 64 7052 ∧ CurAt m a v (blSt m a r b stp)) := by
  obtain ⟨hsw, hsp, hs0, hbc⟩ := part_facts he bl hp
  have sclt := scope_lt he hs0
  have e63 : endAddr m a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  have pe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have nlt : stp.next < 2 ^ 64 := part_next_lt he hp
  have hw0 := bl_part hp hk
  have wvq := wv_eq m a
  -- 5664: length
  obtain ⟨okL, valL, gL, Llt⟩ := node_len he A 5664
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret e) core.ctx pc (by decide) i5664 rfl (by decide) core.x20 okL
  have v10 : u1.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).length := by rw [r1.val, valL]
  have core1 := core.ext s1 c1 gL (fun j hj => r1.other _ (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r1.mem])
  -- 5668: scope against length
  obtain ⟨u2, s2, c2, f2⟩ := step_cmp (ret := ret e) c1 r1.pc (by decide) i5668
  have core2 := core1.ext s2 c2 (good_pev1 A 5668) (fun j _ => f2.regs j) (fun p _ => by rw [f2.mem])
  have x25 : u1.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) := by rw [r1.other _ (by decide)]; exact pr.x25
  have hi2 : ConditionHolds .HI u2.pstate = decide ((nd m a).length < scope m a) := by
    rw [f2.pstate, hi_iff', x25, v10, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt Llt,
      Nat.mod_eq_of_lt (by omega)]
  by_cases hlim : (nd m a).length < scope m a
  · obtain ⟨u3, s3, c3, j3⟩ := step_bcond_taken (ret := ret e) (d := 7128) c2 f2.pc (by decide) i5672 (by decide)
      (by rw [hi2]; simp [hlim])
    have core3 := core2.ext s3 c3 (good_pev1 A 5672) (fun j _ => j3.regs j) (fun p _ => by rw [j3.mem])
    exact Or.inl ⟨hlim, (done_err_ev A core3 j3.pc (c := 17) (by simp [refusals])
      (by rw [wvq, hw0, if_pos hlim]; rfl)).of_eq (by simp [blHeadEv1])⟩
  obtain ⟨u3, s3, c3, j3⟩ := step_bcond_next (ret := ret e) c2 f2.pc (by decide) i5672 (by rw [hi2]; simp [hlim])
  have core3 := core2.ext s3 c3 (good_pev1 A 5672) (fun j _ => j3.regs j) (fun p _ => by rw [j3.mem])
  have m3 : u3.mem = u.mem := by rw [j3.mem, f2.mem, r1.mem]
  have k3 : ∀ j, j ≠ 10#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [j3.regs, f2.regs, r1.other _ hj]
  -- 5676: cursor.pos
  obtain ⟨u4, s4, c4, r4⟩ := step_ldr (ret := ret e) c3 j3.pc (by decide) i5676 (by decide) (by decide)
    (by rw [core3.x21]; exact cur_rd he A c3)
  rw [core3.x21] at s4 r4
  have v11 : u4.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by
    rw [r4.val, m3, ← hsp]; exact cur_pos_val cur
  have core4 := core3.ext s4 c4 (good_cur he A (c := 0) (by omega) 5676 false)
    (fun j hj => r4.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r4.mem])
  -- 5680: ctx.end
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have hE : ∀ q, Ssz.Layout.Within (a.ctx + 24) 8 q → RdV m a q := fun q hq =>
    Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  have okE := rdok he A (x := a.ctx + 24) (by omega) hE
  have vE := rd_val0 A (x := a.ctx + 24) (by omega) hE
  have gE := good_rd A (x := a.ctx + 24) (by omega) hE 5680
  rw [← ofNat_add] at okE vE gE
  obtain ⟨u5, s5, c5, r5⟩ := step_ld (ret := ret e) c4 r4.pc (by decide) i5680 rfl (by decide)
    (by rw [r4.other _ (by decide)]; exact core3.x19) okE
  have v13 : u5.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (endAddr m a) := by rw [r5.val, vE]; rfl
  have core5 := core4.ext s5 c5 gE
    (fun j hj => r5.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r5.mem])
  -- 5684: bytes left, ctx.end - pos
  obtain ⟨u6, s6, c6, r6⟩ := step_subr (ret := ret e) c5 r5.pc (by decide) i5684 rfl (by decide)
  have v12' : u6.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (endAddr m a - pos m a) := by
    rw [r6.val, v13, r5.other 11#5 (by decide), v11, ofNat_sub64 pe (by omega)]
  have core6 := core5.ext s6 c6 (good_pev1 A 5684)
    (fun j hj => r6.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r6.mem])
  -- 5688, 5692: TRUNCATED
  obtain ⟨u7, s7, c7, f7⟩ := step_cmp (ret := ret e) c6 r6.pc (by decide) i5688
  have core7 := core6.ext s7 c7 (good_pev1 A 5688) (fun j _ => f7.regs j) (fun p _ => by rw [f7.mem])
  have x25_6 : u6.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) := by
    rw [r6.other 25#5 (by decide), r5.other 25#5 (by decide), r4.other 25#5 (by decide), k3 _ (by decide)]
    exact pr.x25
  have lo7 : ConditionHolds .CC u7.pstate = decide (endAddr m a - pos m a < scope m a) := by
    rw [f7.pstate, cc_iff', v12', x25_6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show endAddr m a - pos m a < 2 ^ 64 by omega), Nat.mod_eq_of_lt sclt]
  by_cases htr : endAddr m a - pos m a < scope m a
  · obtain ⟨u8, s8, c8, j8⟩ := step_bcond_taken (ret := ret e) (d := 7104) c7 f7.pc (by decide) i5692 (by decide)
      (by rw [lo7]; simp [htr])
    have core8 := core7.ext s8 c8 (good_pev1 A 5692) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
    refine Or.inr (Or.inl ⟨hlim, htr, (done_err_ev A core8 j8.pc (c := 5) (by simp [refusals]) ?_).of_eq
      (by simp [blHeadEv1, blHeadEv2])⟩)
    rw [wvq, hw0, if_neg hlim, if_pos (by rw [hsp]; exact (Ssz.Proofs.Reference.DecodeBounds2.cmp_left _ _ _ pe).mpr htr)]; rfl
  have hfit : pos m a + scope m a < 2 ^ 64 :=
    Ssz.Proofs.Reference.DecodeBounds2.label31_fits _ _ _ e63 ((Ssz.Proofs.Reference.DecodeBounds2.cmp_left _ _ _ pe).not.mpr htr) |>.1
  have htr' : ¬ endAddr m a < pos m a + scope m a := (Ssz.Proofs.Reference.DecodeBounds2.cmp_left _ _ _ pe).not.mpr htr
  obtain ⟨ub, sb, cb, jb⟩ := step_bcond_next (ret := ret e) c7 f7.pc (by decide) i5692 (by rw [lo7]; simp [htr])
  have coreb := core7.ext sb cb (good_pev1 A 5692) (fun j _ => jb.regs j) (fun p _ => by rw [jb.mem])
  -- 5696: pos + scope
  obtain ⟨u8, s8, c8, r8⟩ := step_addr (ret := ret e) cb jb.pc (by decide) i5696 (by decide) (by decide)
  have x11_b : ub.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by
    rw [jb.regs, f7.regs, r6.other 11#5 (by decide), r5.other 11#5 (by decide)]; exact v11
  have x25_b : ub.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) := by
    rw [jb.regs, f7.regs]; exact x25_6
  have x12 : u8.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + scope m a) := by
    rw [r8.val, x11_b, x25_b, ofNat_add]
  have x11_8 : u8.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by
    rw [r8.other 11#5 (by decide)]; exact x11_b
  have core8 := coreb.ext s8 c8 (good_pev1 A 5696)
    (fun j hj => r8.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r8.mem])
  have m8 : u8.mem = u.mem := by rw [r8.mem, jb.mem, f7.mem, r6.mem, r5.mem, r4.mem, m3]
  have k8 : ∀ j, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → u8.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h10 h11 h12 h13 => by
      rw [r8.other j h12, jb.regs, f7.regs, r6.other j h12, r5.other j h13, r4.other j h11, k3 _ h10]
  have x21 : u8.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := core8.x21
  -- 5700: cursor.pos := pos + scope
  obtain ⟨u9, s9, c9, pc9, m9, g9, _⟩ := step_str (ret := ret e) c8 r8.pc (by decide) i5700
    (by rw [x21]; exact cur_wr8 he A c8 0 (by omega)) (by rw [x21]; exact cur_ws he 0 (by omega))
  rw [x21, x12, m8] at m9
  rw [x21] at s9
  have cur9 : CurAt m a u9 { stp with pos := pos m a + scope m a } :=
    cur_pos he cur hsw m9 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have core9 := core8.ext s9 c9 (good_cur he A (c := 0) (by omega) 5700 true) (fun j _ => g9 j)
    (fun p hp => by rw [m9, ← m8]; exact read8_write64_out _ _ _ _ (cur_fr he A 0 (by omega) p hp))
  -- 5704: cursor.next
  obtain ⟨u10, s10, c10, r10⟩ := step_ldr (ret := ret e) c9 pc9 (by decide) i5704 (by decide) (by decide)
    (by rw [g9, x21]; exact cur_rd8 he A c9 8 (by omega))
  rw [g9, x21] at s10 r10
  have v26 : u10.readReg64 (.gpr 26#5) = BitVec.ofNat 64 stp.next := by
    rw [r10.val]; exact cur_next_val (st := { stp with pos := pos m a + scope m a }) cur9
  have core10 := core9.ext s10 c10 (good_cur he A (c := 8) (by omega) 5704 false)
    (fun j hj => r10.other _ (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r10.mem])
  have k10 : ∀ j, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 26#5 →
      u10.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h10 h11 h12 h13 h26 => by
    rw [r10.other _ h26, g9, k8 _ h10 h11 h12 h13]
  obtain ⟨v, accv, pcv, curv⟩ := bl_tail_ev he A core10
    (by rw [r10.pc]) (by rw [hw0, if_neg hlim, if_neg (by rw [hsp]; exact htr')]) hsw hbc nlt sclt
    (Nat.le_of_eq hsp.symm) (by rw [hsp]; omega)
    (by rw [k10 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact pr.x22)
    (by rw [k10 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact pr.x23)
    (by rw [k10 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact pr.x25) v26
    (by rw [r10.other _ (by decide), g9, x11_8, hsp])
    (by rw [hsp]; exact cur9.mem_eq (by rw [r10.mem]))
  exact Or.inr (Or.inr ⟨hlim, htr, v, accv.of_eq (by simp [blHeadEv1, blHeadEv2, blHeadEv3]), pcv, curv⟩)

end

end Ssz.ARM64.ssz_decode_value.Pub
