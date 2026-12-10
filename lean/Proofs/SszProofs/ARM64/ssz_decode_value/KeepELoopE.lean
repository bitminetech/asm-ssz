import SszProofs.ARM64.ssz_decode_value.PathE10
import SszProofs.ARM64.ssz_decode_value.KeepDeCall
import SszProofs.ARM64.ssz_decode_value.KeepLabels

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At roundUp8 SlotRef)
open Ssz.Reference (DState decStep decFinish decFixedEntries DecChild nodeRec)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall elemStart)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem e_iter_keeping (en' : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a) (keep : KeepIH m a)
    {r b : Nat} {stp : DState} (F : EF m a r b stp) {k : Nat} {u : State} {evs : List Event} {stk : DState}
    (I : EInv e m a r b stp k u evs stk) (hkl : k < cnt m a)
    (before : KeepsUnstored m a u stk)
    (next : ∀ u' evs' stk', EInv e m a r b stp (k + 1) u' evs' stk' → KeepsUnstored m a u' stk' → DoneKeeping e m a stB) : DoneKeeping e m a stB := by
  have hX : 1 ≤ 2 ^ (72 * rank m a) := Nat.one_le_two_pow
  have hst := stB_ge m a
  have cl := e_cnt_lt F
  obtain ⟨k1, k2, k3⟩ := pe_kinds F.hs
  -- 7864: cbz x27 falls through
  obtain ⟨u1, q1, c1, j1⟩ := step_cbz_next (ret := ret e) I.core.ctx I.pc (by decide) i7864
    (by rw [I.x27]; intro h; have := (ofNat_eq_iff (by omega) (by decide)).mp h; omega)
  have core1 := I.core.ext q1 c1 (good_pev1 A 7864) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
  -- 7868: x24 = the element's ssz_size
  obtain ⟨nf, nr⟩ := node_bytes he _ F.hel 24 (by omega)
  have ok := rdok he A nf nr
  have v := rd_val0 A nf nr
  have g := good_rd A nf nr 7868
  rw [← ofNat_add] at ok v g
  obtain ⟨u2, q2, c2, r2⟩ := step_ld (ret := ret e) c1 j1.pc (by decide) i7868 (by decide) (by decide)
    (by rw [j1.regs]; exact I.x26) ok
  have core2 := core1.ext q2 c2 g (fun j hj => r2.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r2.mem])
  have k2' : ∀ j : BitVec 5, j ≠ 24#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [r2.other _ hj, j1.regs]
  have x24 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (en m a).sszSize := by rw [r2.val, v]; rfl
  -- 7872 to 7912: DE_CHILD and the call
  obtain ⟨g3, evs3, core3, pc3, len3, kept3, _, res3⟩ :=
    de_call_keeping (j := (nd m a).element)
      (t := ⟨stp.next + k * (en m a).memSize, b, Ssz.Layout.formPlace⟩)
      (sc := (en m a).sszSize) (st' := stk) en' cs he A ih keep core2 dc6624 r2.pc (by decide) (by decide) i7908
      (by decide) (by decide) (by decide) (by decide)
      (by rw [k2' _ (by decide)]; exact I.x28) (by rw [k2' _ (by decide)]; exact I.x23)
      (by show (0#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formPlace; decide) x24
      (by rw [k2' _ (by decide)]; exact I.x26)
      (g_cur I.cur (by rw [r2.mem, j1.mem])) I.si
      (DecCall.elemFixed r b stp F.part k1 k2 k3 F.hes F.h0 F.hdiv F.hlen k hkl stk I.walk) (before.mem_eq (by rw [r2.mem, j1.mem]))
  have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 24#5 → g3.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h1 h2 h3 => by rw [kept3 j h1 h2, k2' j h3]
  revert res3
  cases hk : kid m a (nd m a).element ⟨stp.next + k * (en m a).memSize, b, Ssz.Layout.formPlace⟩
      (en m a).sszSize stk with
  | error c =>
    intro res3
    obtain ⟨h0, hc⟩ := res3
    obtain ⟨u4, q4, c4, j4⟩ := step_cbnz_taken (ret := ret e) (d := 8460) core3.ctx pc3 (by decide) i7912 (by decide)
      (by rw [e_rr]; intro hz; apply hc; rw [← h0]; show (g3.readReg64 (.gpr 0#5)).toNat = 0; rw [hz]; rfl)
    have core4 := core3.ext q4 c4 (good_pev1 A 7912) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
    have hl := I.len
    have hb := e_budget F (k := k + 1) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hb
    have bad := pe_fixed_err F.walk F.hes F.h0 F.hdiv F.hlen hkl I.walk hk
    exact keep_of_error bad (done_here (c := c) core4 j4.pc (by rw [x, j4.regs]; exact h0)
      bad
      (by
        simp only [List.length_append, List.length_cons, List.length_nil]
        generalize k * (17 + 2 ^ (72 * rank m a)) = KX at hb hl
        omega))
  | ok st'' =>
    intro res3
    obtain ⟨h0, cur3, si3, keep3⟩ := res3
    obtain ⟨u4, q4, c4, j4⟩ := step_cbnz_next (ret := ret e) core3.ctx pc3 (by decide) i7912 (by rw [e_rr]; exact h0)
    have core4 := core3.ext q4 c4 (good_pev1 A 7912) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
    -- 7916: x10 = the element's mem_size
    obtain ⟨nf5, nr5⟩ := node_bytes he _ F.hel 32 (by omega)
    have ok5 := rdok he A nf5 nr5
    have v5 := rd_val0 A nf5 nr5
    have g5 := good_rd A nf5 nr5 7916
    rw [← ofNat_add] at ok5 v5 g5
    obtain ⟨u5, q5, c5, r5⟩ := step_ld (ret := ret e) c4 j4.pc (by decide) i7916 (by decide) (by decide)
      (by rw [j4.regs, kk _ (by decide) (by decide) (by decide)]; exact I.x26) ok5
    have core5 := core4.ext q5 c5 g5 (fun j hj => r5.other j (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r5.mem])
    have x10 : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (en m a).memSize := by rw [r5.val, v5]; rfl
    -- 7920: x28 += mem_size
    obtain ⟨u6, q6, c6, r6⟩ := step_addr (ret := ret e) c5 r5.pc (by decide) i7920 (by decide) (by decide)
    have core6 := core5.ext q6 c6 (good_pev1 A 7920)
      (fun j hj => r6.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r6.mem])
    -- 7924: x27 -= 1
    obtain ⟨u7, q7, c7, r7⟩ := step_subi (ret := ret e) c6 r6.pc (by decide) i7924 (by decide) (by decide)
    have core7 := core6.ext q7 c7 (good_pev1 A 7924)
      (fun j hj => r7.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r7.mem])
    -- 7928: b 7864
    obtain ⟨u8, q8, c8, j8⟩ := step_b (ret := ret e) (d := 7864) c7 r7.pc (by decide) i7928 (by decide)
    have core8 := core7.ext q8 c8 (good_pev1 A 7928) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
    have m8 : u8.mem = g3.mem := by rw [j8.mem, r7.mem, r6.mem, r5.mem, j4.mem]
    have y28 : u5.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (stp.next + k * (en m a).memSize) := by
      rw [r5.other _ (by decide), j4.regs, kk _ (by decide) (by decide) (by decide), I.x28]
    have y27 : u6.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (cnt m a - k) := by
      rw [r6.other _ (by decide), r5.other _ (by decide), j4.regs, kk _ (by decide) (by decide) (by decide), I.x27]
    refine next u8 _ st'' ⟨core8, ?_, j8.pc, by omega, ?_, ?_, ?_, ?_, g_cur cur3 m8, si3, ?_⟩ (keep3.mem_eq m8)
    · have hl := I.len
      simp only [List.length_append, List.length_cons, List.length_nil] at hl len3 ⊢
      rw [Nat.add_mul, Nat.one_mul]
      generalize k * (17 + 2 ^ (72 * rank m a)) = KX at hl ⊢
      omega
    · rw [j8.regs, r7.val, y27]
      rw [show ((1#12 : BitVec 12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        g_sub_ofN (by omega) (by omega), Nat.sub_sub]
    · rw [j8.regs, r7.other _ (by decide), r6.val, y28, x10, ofNat_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    · rw [j8.regs, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs,
        kk _ (by decide) (by decide) (by decide)]
      exact I.x26
    · rw [j8.regs, r7.other _ (by decide), r6.other _ (by decide), r5.other _ (by decide), j4.regs,
        kk _ (by decide) (by decide) (by decide)]
      exact I.x23
    · rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ, I.walk]; exact hk

/-- The end of the loop: 7864 to label 288. -/
theorem e_exit_keeping (A : Adm e m a) (j288 : J288K stB e m a) {r b : Nat} {stp : DState} (F : EF m a r b stp)
    {u : State} {evs : List Event} {stk : DState} (I : EInv e m a r b stp (cnt m a) u evs stk) (before : KeepsUnstored m a u stk) : DoneKeeping e m a stB := by
  obtain ⟨u1, q1, c1, j1⟩ := step_cbz_taken (ret := ret e) (d := 8300) I.core.ctx I.pc (by decide) i7864 (by decide)
    (by rw [I.x27, Nat.sub_self])
  have core1 := I.core.ext q1 c1 (good_pev1 A 7864) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
  have hb := e_budget F (Nat.le_refl _)
  have hl := I.len
  refine j288 u1 _ stk core1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j1.pc ?_
    (g_cur I.cur j1.mem) (before.mem_eq j1.mem)
  rw [F.walk, pe_elems_fixed F.hes F.h0 F.hdiv F.hlen, I.walk]

/-- The loop from 7864 to `Done`. -/
theorem e_loop_keeping (en' : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a) (keep : KeepIH m a)
    (j288 : J288K stB e m a) {r b : Nat} {stp : DState} (F : EF m a r b stp) :
    ∀ n k u evs stk, cnt m a - k = n → EInv e m a r b stp k u evs stk → KeepsUnstored m a u stk → DoneKeeping e m a stB
  | 0, k, u, evs, stk, hn, I, before => by
    have hk : k = cnt m a := by have := I.kle; omega
    subst hk
    exact e_exit_keeping A j288 F I before
  | n + 1, k, u, evs, stk, hn, I, before =>
    e_iter_keeping en' cs he A ih keep F I (by omega) before fun u' evs' stk' I' next =>
      e_loop_keeping en' cs he A ih keep j288 F n (k + 1) u' evs' stk' (by omega) I' next

end
end Ssz.ARM64.ssz_decode_value
