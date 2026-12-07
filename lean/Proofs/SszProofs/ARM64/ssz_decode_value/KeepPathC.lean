import SszProofs.ARM64.ssz_decode_value.PathC
import SszProofs.ARM64.ssz_decode_value.KeepDeCall
import SszProofs.ARM64.ssz_decode_value.KeepLabels

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags)
open Ssz.Layout (u64At SlotRef TypeNode)
open Ssz.Reference (DState decStep decFinish decFixedEntries DecChild nodeRec)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}
theorem c_iter_keeping (en : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a) (keep : KeepIH m a)
    (F : CFacts m a) {k : Nat} {u : State} {evs : List Event} {stk : DState} (I : CInv e m a k u evs stk)
    (hkl : k < (nd m a).length) (before : KeepsUnstored m a u stk)
    (next : ∀ u' evs' stk', CInv e m a (k + 1) u' evs' stk' → KeepsUnstored m a u' stk' → DoneKeeping e m a stB) : DoneKeeping e m a stB := by
  have hX : 1 ≤ 2 ^ (72 * rank m a) := Nat.one_le_two_pow
  have hst := stB_ge m a
  -- 5504: cbz x27 falls through
  obtain ⟨u1, q1, c1, j1⟩ := step_cbz_next (ret := ret e) I.core.ctx I.pc (by decide) i5504
    (by have := F.lenlt; rw [I.x27]; intro h; have := (ofNat_eq_iff (by omega) (by decide)).mp h; omega)
  have core1 := I.core.ext q1 c1 (good_pev1 A 5504) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
  -- 5508: x24 = the element's ssz_size
  obtain ⟨nf, nr⟩ := node_bytes he _ F.hel 24 (by omega)
  have ok := rdok he A nf nr
  have v := rd_val0 A nf nr
  have g := good_rd A nf nr 5508
  rw [← ofNat_add] at ok v g
  obtain ⟨u2, q2, c2, r2⟩ := step_ld (ret := ret e) c1 j1.pc (by decide) i5508 (by decide) (by decide)
    (by rw [j1.regs]; exact I.x26) ok
  have core2 := core1.ext q2 c2 g (fun j hj => r2.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r2.mem])
  have k2 : ∀ j : BitVec 5, j ≠ 24#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [r2.other _ hj, j1.regs]
  have x24 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (el m a).sszSize := by rw [r2.val, v]; rfl
  -- 5512 to 5552: DE_CHILD and the call
  have hdc := DecCall.vec F.hpl F.hs F.hk9 F.hk7 F.hsc k hkl stk I.walk
  obtain ⟨g3, evs3, core3, pc3, len3, kept3, _, res3⟩ :=
    de_call_keeping (j := (nd m a).element)
      (t := ⟨(slotRef m a).p + k * (el m a).memSize, (slotRef m a).b, Ssz.Layout.formPlace⟩)
      (sc := (el m a).sszSize) (st' := stk) en cs he A ih keep core2 dc5512 r2.pc (by decide) (by decide) i5548
      (by decide) (by decide) (by decide) (by decide)
      (by rw [k2 _ (by decide)]; exact I.x28) (by rw [k2 _ (by decide)]; exact I.x23)
      (by show (0#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formPlace; decide) x24
      (by rw [k2 _ (by decide)]; exact I.x26)
      (g_cur I.cur (by rw [r2.mem, j1.mem])) I.si hdc (before.mem_eq (by rw [r2.mem, j1.mem]))
  have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 24#5 → g3.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h1 h2 h3 => by rw [kept3 j h1 h2, k2 j h3]
  revert res3
  cases hk : kid m a (nd m a).element ⟨(slotRef m a).p + k * (el m a).memSize, (slotRef m a).b,
      Ssz.Layout.formPlace⟩ (el m a).sszSize stk with
  | error c =>
    intro res3
    obtain ⟨h0, hc⟩ := res3
    obtain ⟨u4, q4, c4, j4⟩ := step_cbnz_taken (ret := ret e) (d := 7212) core3.ctx pc3 (by decide) i5552 (by decide)
      (by rw [c_rr]; intro hz; apply hc; rw [← h0]; show (g3.readReg64 (.gpr 0#5)).toNat = 0; rw [hz]; rfl)
    have core4 := core3.ext q4 c4 (good_pev1 A 5552) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
    have hl := I.len
    have hb := c_budget F (k := k + 1) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hb
    have bad := c_err F hkl I.walk hk
    exact keep_of_error bad (done_here (c := c) core4 j4.pc (by rw [x, j4.regs]; exact h0) bad
      (by
        simp only [List.length_append, List.length_cons, List.length_nil]
        generalize k * (17 + 2 ^ (72 * rank m a)) = KX at hb hl
        omega))
  | ok st'' =>
    intro res3
    obtain ⟨h0, cur3, si3, keep3⟩ := res3
    obtain ⟨u4, q4, c4, j4⟩ := step_cbnz_next (ret := ret e) core3.ctx pc3 (by decide) i5552 (by rw [c_rr]; exact h0)
    have core4 := core3.ext q4 c4 (good_pev1 A 5552) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
    -- 5556: x10 = the element's mem_size
    obtain ⟨nf5, nr5⟩ := node_bytes he _ F.hel 32 (by omega)
    have ok5 := rdok he A nf5 nr5
    have v5 := rd_val0 A nf5 nr5
    have g5 := good_rd A nf5 nr5 5556
    rw [← ofNat_add] at ok5 v5 g5
    obtain ⟨u5, q5, c5, r5⟩ := step_ld (ret := ret e) c4 j4.pc (by decide) i5556 (by decide) (by decide)
      (by rw [j4.regs, kk _ (by decide) (by decide) (by decide)]; exact I.x26) ok5
    have core5 := core4.ext q5 c5 g5 (fun j hj => r5.other j (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r5.mem])
    have x10 : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (el m a).memSize := by rw [r5.val, v5]; rfl
    -- 5560: x28 += mem_size
    obtain ⟨u6, q6, c6, r6⟩ := step_addr (ret := ret e) c5 r5.pc (by decide) i5560 (by decide) (by decide)
    have core6 := core5.ext q6 c6 (good_pev1 A 5560)
      (fun j hj => r6.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r6.mem])
    -- 5564: x27 -= 1
    obtain ⟨u7, q7, c7, r7⟩ := step_subi (ret := ret e) c6 r6.pc (by decide) i5564 (by decide) (by decide)
    have core7 := core6.ext q7 c7 (good_pev1 A 5564)
      (fun j hj => r7.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r7.mem])
    -- 5568: b 5504
    obtain ⟨u8, q8, c8, j8⟩ := step_b (ret := ret e) (d := 5504) c7 r7.pc (by decide) i5568 (by decide)
    have core8 := core7.ext q8 c8 (good_pev1 A 5568) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
    have m8 : u8.mem = g3.mem := by rw [j8.mem, r7.mem, r6.mem, r5.mem, j4.mem]
    have y28 : u5.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((slotRef m a).p + k * (el m a).memSize) := by
      rw [r5.other _ (by decide), j4.regs, kk _ (by decide) (by decide) (by decide), I.x28]
    have y27 : u6.readReg64 (.gpr 27#5) = BitVec.ofNat 64 ((nd m a).length - k) := by
      rw [r6.other _ (by decide), r5.other _ (by decide), j4.regs, kk _ (by decide) (by decide) (by decide), I.x27]
    refine next u8 _ st'' ⟨core8, ?_, j8.pc, by omega, ?_, ?_, ?_, ?_, g_cur cur3 m8, si3, ?_⟩ (keep3.mem_eq m8)
    · have hl := I.len
      simp only [List.length_append, List.length_cons, List.length_nil] at hl len3 ⊢
      rw [Nat.add_mul, Nat.one_mul]
      generalize k * (17 + 2 ^ (72 * rank m a)) = KX at hl ⊢
      omega
    · rw [j8.regs, r7.val, y27]
      have hl := F.lenlt
      rw [show ((1#12 : BitVec 12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        g_sub_ofN (by omega) (by omega)]
      congr 1
    · rw [j8.regs, r7.other _ (by decide), r6.val, y28, x10, ofNat_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    · rw [j8.regs, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs,
        kk _ (by decide) (by decide) (by decide)]
      exact I.x26
    · rw [j8.regs, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs,
        kk _ (by decide) (by decide) (by decide)]
      exact I.x23
    · rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ, I.walk]; exact hk

/-- The end of the loop: 5504 to label 288. -/
theorem c_exit_keeping (he : entry m a) (A : Adm e m a) (j288 : J288K stB e m a) (F : CFacts m a)
    {u : State} {evs : List Event} {stk : DState} (I : CInv e m a (nd m a).length u evs stk)
    (before : KeepsUnstored m a u stk) : DoneKeeping e m a stB := by
  obtain ⟨u1, q1, c1, j1⟩ := step_cbz_taken (ret := ret e) (d := 7052) I.core.ctx I.pc (by decide) i5504 (by decide)
    (by rw [I.x27, Nat.sub_self])
  have core1 := I.core.ext q1 c1 (good_pev1 A 5504) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
  have hb := c_budget F (Nat.le_refl _)
  have hl := I.len
  refine j288 u1 _ stk core1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j1.pc ?_
    (g_cur I.cur j1.mem) (before.mem_eq j1.mem)
  rw [c_step _ _ _ _ _ _ _ _ F.hpl F.hs F.hk9 F.hk7, if_neg (fun h => h F.hsc), I.walk]

/-- The loop from 5504 to `Done`. -/
theorem c_loop_keeping (en : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a) (keep : KeepIH m a)
    (j288 : J288K stB e m a) (F : CFacts m a) :
    ∀ n k u evs stk, (nd m a).length - k = n → CInv e m a k u evs stk → KeepsUnstored m a u stk → DoneKeeping e m a stB
  | 0, k, u, evs, stk, hn, I, before => by
    have hk : k = (nd m a).length := by have := I.kle; omega
    subst hk
    exact c_exit_keeping he A j288 F I before
  | n + 1, k, u, evs, stk, hn, I, before =>
    c_iter_keeping en cs he A ih keep F I (by omega) before fun u' evs' stk' I' next =>
      c_loop_keeping en cs he A ih keep j288 F n (k + 1) u' evs' stk' (by omega) I' next


theorem path_c_of_keeping (en : ErrNZ) (cs : CallStores) :
    ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → KeepIH m a → J288K stB e m a → J20K stB e m a := by
  intro e m a he adm ih keep j288 u evs core hl pc hpl hs hk7 pr x10 cur before
  have A : Adm e m a := adm
  have ssl : (nd m a).sszSize < 2 ^ 64 := by rw [nd, (node_of he).2.2]; exact u64_lt m _
  have scl : scope m a < 2 ^ 64 := u64_lt m _
  -- 5472, 5476: the scope
  obtain ⟨u1, q1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (by decide) i5472
  have core1 := core.ext q1 c1 (good_pev1 A 5472) (fun j _ => f1.regs j) (fun p _ => by rw [f1.mem])
  by_cases hsc : scope m a = (nd m a).sszSize
  · obtain ⟨u2, q2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i5476
      (by rw [f1.pstate, ne_iff', pr.x25, x10, hsc]; simp)
    have core2 := core1.ext q2 c2 (good_pev1 A 5476) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    have k2 : ∀ j, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
    have F := c_facts he hpl hs hk7 hsc
    -- 5480: x11 = element
    obtain ⟨ok3, val3, g3⟩ := node_word he A (c := 16) (by omega) 5480
    obtain ⟨u3, q3, c3, r3⟩ := step_ld (ret := ret e) c2 j2.pc (by decide) i5480 (by decide) (by decide)
      (by rw [k2]; exact core.x20) ok3
    have core3 := core2.ext q3 c3 g3 (fun j hj => r3.other j (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r3.mem])
    have v11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (nd m a).element := by
      rw [r3.val, val3, nd, (node_of he).2.2]; rfl
    -- 5484: x16 = the nodes table
    have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
    have rc : ∀ q, Ssz.Layout.Within (a.ctx + 0) 8 q → RdV m a q := fun q hq =>
      Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
    have ok4 := rdok he A (x := a.ctx + 0) (by omega) rc
    have v4 := rd_val0 A (x := a.ctx + 0) (by omega) rc
    have g4 := good_rd A (x := a.ctx + 0) (by omega) rc 5484
    rw [← ofNat_add] at ok4 v4 g4
    obtain ⟨u4, q4, c4, r4⟩ := step_ld (ret := ret e) c3 r3.pc (by decide) i5484 (by decide) (by decide)
      (by rw [r3.other 19#5 (by decide), k2]; exact core.x19) ok4
    have core4 := core3.ext q4 c4 g4 (fun j hj => r4.other j (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r4.mem])
    have v16 : u4.readReg64 (.gpr 16#5) = BitVec.ofNat 64 ((D m a).base + (D m a).nodesOffset) := by
      rw [r4.val, v4]
      have h2 : Ssz.Layout.ctxNodes m a.ctx = a.desc + (Ssz.Layout.descriptorAt m a.desc).nodesOffset :=
        he.1.2.2.2.1
      unfold Ssz.Layout.ctxNodes at h2
      rw [Nat.add_zero, h2]; rfl
    -- 5488, 5492: x26 = the element node
    obtain ⟨u5, q5, c5, r5⟩ := step_movz (ret := ret e) c4 r4.pc (by decide) i5488 (by decide) (by decide)
    have core5 := core4.ext q5 c5 (good_pev1 A 5488)
      (fun j hj => r5.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r5.mem])
    obtain ⟨u6, q6, c6, r6⟩ := step_madd (ret := ret e) c5 r5.pc (by decide) i5492 (by decide) (by decide)
    have core6 := core5.ext q6 c6 (good_pev1 A 5492)
      (fun j hj => r6.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r6.mem])
    have v26 : u6.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element) := by
      rw [r6.val, r5.other 16#5 (by decide), v16, r5.other 11#5 (by decide), r4.other 11#5 (by decide), v11, r5.val]
      exact c_naddr m a _
    -- 5496: x27 = length
    obtain ⟨ok7, val7, g7⟩ := node_word he A (c := 8) (by omega) 5496
    obtain ⟨u7, q7, c7, r7⟩ := step_ld (ret := ret e) c6 r6.pc (by decide) i5496 (by decide) (by decide)
      (by rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), k2]
          exact core.x20) ok7
    have core7 := core6.ext q7 c7 g7 (fun j hj => r7.other j (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r7.mem])
    have v27 : u7.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (nd m a).length := by
      rw [r7.val, val7, nd, (node_of he).2.2]; rfl
    -- 5500: x28 = p
    obtain ⟨u8, q8, c8, r8⟩ := step_mov (ret := ret e) c7 r7.pc (by decide) i5500 (by decide) (by decide)
    have core8 := core7.ext q8 c8 (good_pev1 A 5500)
      (fun j hj => r8.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r8.mem])
    have kk : ∀ j : BitVec 5, j.toNat < 10 ∨ (17 < j.toNat ∧ j.toNat < 26) →
        u7.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
      intro j hj
      have n11 : j ≠ 11#5 := by intro h; subst h; simp at hj
      have n16 : j ≠ 16#5 := by intro h; subst h; simp at hj
      have n17 : j ≠ 17#5 := by intro h; subst h; simp at hj
      have n26 : j ≠ 26#5 := by intro h; subst h; simp at hj
      have n27 : j ≠ 27#5 := by intro h; subst h; simp at hj
      rw [r7.other _ n27, r6.other _ n26, r5.other _ n17, r4.other _ n16, r3.other _ n11, k2]
    have m8 : u8.mem = u.mem := by
      rw [r8.mem, r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, j2.mem, f1.mem]
    refine c_loop_keeping en cs he A ih keep j288 F _ 0 u8 _ (st0 m a) rfl ⟨core8, ?_, r8.pc, Nat.zero_le _, ?_, ?_, ?_, ?_,
      g_cur cur m8, storesIn_nil m a _ _, rfl⟩ (before.mem_eq m8)
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · rw [r8.other _ (by decide), v27, Nat.sub_zero]
    · rw [r8.val, kk _ (by decide), Nat.zero_mul, Nat.add_zero]; exact pr.x22
    · rw [r8.other _ (by decide), r7.other _ (by decide), v26]
    · rw [r8.other _ (by decide), kk _ (by decide)]; exact pr.x23
  · obtain ⟨u2, q2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 7096) c1 f1.pc (by decide) i5476 (by decide)
      (by rw [f1.pstate, ne_iff', pr.x25, x10]
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro h
          exact hsc ((ofNat_eq_iff scl ssl).mp h))
    have core2 := core1.ext q2 c2 (good_pev1 A 5476) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    have hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer := by rw [hk7]; decide
    have hX := stB_big m a
    refine done_err_keeping A core2 j2.pc (o := 7096) (c := 2) (by decide) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [wv_eq, c_step _ _ _ _ _ _ _ _ hpl hs hk9 hk7, if_pos hsc]
    rfl


end
end Ssz.ARM64.ssz_decode_value
