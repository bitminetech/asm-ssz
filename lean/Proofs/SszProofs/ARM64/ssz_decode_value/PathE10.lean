import SszProofs.ARM64.ssz_decode_value.PathE9

/-!
Group (e), label 52 (2908 to 2972): the loop over the fixed-size entries of a part, one self
call per entry (`DE_CHILD` 2916 to 2952), a refusal to 280, the next entry; at the end
label 288.

- `EF`: the facts of the part the loop needs.
- `EInv k`: the state at 2908 after `k` entries.
- `e_iter`: one entry (2908 to 2972). `e_exit`: the end (2908 to 3344). `e_loop`: the loop
  to `Done`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At roundUp8 SlotRef)
open Ssz.Reference (DState decStep decFinish decFixedEntries DecChild nodeRec)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall elemStart)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The facts of a part of fixed-size elements after the checks. -/
structure EF (m : Bytes) (a : Args) (r b : Nat) (stp : DState) : Prop where
  part : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp
  walk : peWalk m a r b stp
  hs : (nd m a).kind = Ssz.Layout.kindVector ∨ (nd m a).kind = Ssz.Layout.kindList
  hes : (en m a).sszSize ≠ 0
  h0 : scope m a ≠ 0
  hdiv : scope m a % (en m a).sszSize = 0
  hlen : cnt m a ≤ (nd m a).length
  hel : (nd m a).element < (D m a).nodesCount
  scl : scope m a < 2 ^ 32
  fit : stp.next + roundUp8 ((en m a).memSize * cnt m a) < 2 ^ 64
  ess : (en m a).sszSize < 2 ^ 62

/-- The state at 2908 after `k` entries. -/
structure EInv (e : Env) (m : Bytes) (a : Args) (r b : Nat) (stp : DState) (k : Nat) (u : State)
    (evs : List Event) (stk : DState) : Prop where
  core : Core e m a u evs
  len : evs.length ≤ 300 + k * (17 + 2 ^ (72 * rank m a))
  pc : u.pc = e.base + BitVec.ofNat 64 2908
  kle : k ≤ cnt m a
  x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (cnt m a - k)
  x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (stp.next + k * (en m a).memSize)
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element)
  x23 : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b
  cur : CurAt m a u stk
  si : StoresIn m a stk
  walk : decFixedEntries (kid m a) (nd m a).element k stp.next (en m a).memSize b (en m a).sszSize
    (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) = .ok stk

/-- The DE_CHILD words of label 52. -/
theorem dc2916 : DeCode 2916 28#5 23#5 0#16 24#5 26#5 :=
  ⟨i2916, i2920, i2924, i2928, i2932, i2936, i2940, i2944, i2948⟩

theorem e_rr (t : State) (r : Reg) : t.readReg .W64 r = t.readReg64 r := rfl

section
variable {e : Env} {m : Bytes} {a : Args}

theorem e_cnt_lt {r b : Nat} {stp : DState} (F : EF m a r b stp) : cnt m a < 2 ^ 32 := by
  have := Nat.div_le_self (scope m a) (en m a).sszSize
  have := F.scl
  unfold cnt; omega

/-- The step bound covers the whole loop. -/
theorem e_budget {r b : Nat} {stp : DState} (F : EF m a r b stp) {k : Nat} (hk : k ≤ cnt m a) :
    300 + k * (17 + 2 ^ (72 * rank m a)) + 40 ≤ stB m a := by
  have hX : 1 ≤ 2 ^ (72 * rank m a) := Nat.one_le_two_pow
  have hst := stB_ge m a
  have h1 : k * (17 + 2 ^ (72 * rank m a)) ≤ 2 ^ 32 * (17 + 2 ^ (72 * rank m a)) :=
    Nat.mul_le_mul_right _ (by have := e_cnt_lt F; omega)
  generalize 2 ^ (72 * rank m a) = X at *
  have e32 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  have e72 : (2 : Nat) ^ 72 = 4722366482869645213696 := by norm_num
  rw [e32, Nat.mul_add 4294967296] at h1
  rw [e72] at hst
  generalize k * (17 + X) = KX at *
  omega

/-- Entry `k` starts below 2^64. -/
theorem e_pk {r b : Nat} {stp : DState} (F : EF m a r b stp) {k : Nat} (hk : k < cnt m a) :
    stp.next + k * (en m a).memSize < 2 ^ 64 := by
  have h1 : (k + 1) * (en m a).memSize ≤ cnt m a * (en m a).memSize := Nat.mul_le_mul_right _ (by omega)
  have h2 := pe_le_round8 ((en m a).memSize * cnt m a)
  have h3 := F.fit
  rw [Nat.succ_mul, Nat.mul_comm (cnt m a)] at h1
  generalize (en m a).memSize * cnt m a = MC at *
  generalize k * (en m a).memSize = KM at *
  omega

/-- One entry: 2908 to 2972, back to 2908 with `EInv (k + 1)`, or a refusal. -/
theorem e_iter (en' : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    {r b : Nat} {stp : DState} (F : EF m a r b stp) {k : Nat} {u : State} {evs : List Event} {stk : DState}
    (I : EInv e m a r b stp k u evs stk) (hkl : k < cnt m a)
    (next : ∀ u' evs' stk', EInv e m a r b stp (k + 1) u' evs' stk' → Done e m a stB) : Done e m a stB := by
  have hX : 1 ≤ 2 ^ (72 * rank m a) := Nat.one_le_two_pow
  have hst := stB_ge m a
  have cl := e_cnt_lt F
  obtain ⟨k1, k2, k3⟩ := pe_kinds F.hs
  -- 2908: cbz x27 falls through
  obtain ⟨u1, q1, c1, j1⟩ := step_cbz_next (ret := ret e) I.core.ctx I.pc (by decide) i2908
    (by rw [I.x27]; intro h; have := (ofNat_eq_iff (by omega) (by decide)).mp h; omega)
  have core1 := I.core.ext q1 c1 (good_pev1 A 2908) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
  -- 2912: x24 = the element's ssz_size
  obtain ⟨nf, nr⟩ := node_bytes he _ F.hel 24 (by omega)
  have ok := rdok he A nf nr
  have v := rd_val0 A nf nr
  have g := good_rd A nf nr 2912
  rw [← ofNat_add] at ok v g
  obtain ⟨u2, q2, c2, r2⟩ := step_ld (ret := ret e) c1 j1.pc (by decide) i2912 (by decide) (by decide)
    (by rw [j1.regs]; exact I.x26) ok
  have core2 := core1.ext q2 c2 g (fun j hj => r2.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r2.mem])
  have k2' : ∀ j : BitVec 5, j ≠ 24#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [r2.other _ hj, j1.regs]
  have x24 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (en m a).sszSize := by rw [r2.val, v]; rfl
  -- 2916 to 2956: DE_CHILD and the call
  have hpk := e_pk F hkl
  have hpos : stk.pos < 2 ^ 64 := by rw [← I.cur.pos]; exact u64_lt _ _
  have hnext : stk.next < 2 ^ 64 := by rw [← I.cur.next]; exact u64_lt _ _
  obtain ⟨g3, evs3, core3, pc3, len3, kept3, _, res3⟩ :=
    de_call (j := (nd m a).element)
      (t := ⟨stp.next + k * (en m a).memSize, b, Ssz.Layout.formPlace⟩)
      (sc := (en m a).sszSize) (st' := stk) en' cs he A ih core2 dc2916 r2.pc (by decide) (by decide) i2952
      (by decide) (by decide) (by decide) (by decide)
      (by rw [k2' _ (by decide)]; exact I.x28) (by rw [k2' _ (by decide)]; exact I.x23)
      (by show (0#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formPlace; decide) x24
      (by rw [k2' _ (by decide)]; exact I.x26) hpk (pe_b_lt F.part)
      (show Ssz.Layout.formPlace < 2 ^ 64 by decide) (by have := F.ess; omega)
      (g_cur I.cur (by rw [r2.mem, j1.mem])) I.si hpos hnext
      (DecCall.elemFixed r b stp F.part k1 k2 k3 F.hes F.h0 F.hdiv F.hlen k hkl stk I.walk)
  have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 24#5 → g3.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h1 h2 h3 => by rw [kept3 j h1 h2, k2' j h3]
  revert res3
  cases hk : kid m a (nd m a).element ⟨stp.next + k * (en m a).memSize, b, Ssz.Layout.formPlace⟩
      (en m a).sszSize stk with
  | error c =>
    intro res3
    obtain ⟨h0, hc⟩ := res3
    obtain ⟨u4, q4, c4, j4⟩ := step_cbnz_taken (ret := ret e) (d := 3504) core3.ctx pc3 (by decide) i2956 (by decide)
      (by rw [e_rr]; intro hz; apply hc; rw [← h0]; show (g3.readReg64 (.gpr 0#5)).toNat = 0; rw [hz]; rfl)
    have core4 := core3.ext q4 c4 (good_pev1 A 2956) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
    have hl := I.len
    have hb := e_budget F (k := k + 1) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hb
    exact done_here (c := c) core4 j4.pc (by rw [x, j4.regs]; exact h0)
      (pe_fixed_err F.walk F.hes F.h0 F.hdiv F.hlen hkl I.walk hk)
      (by
        simp only [List.length_append, List.length_cons, List.length_nil]
        generalize k * (17 + 2 ^ (72 * rank m a)) = KX at hb hl
        omega)
  | ok st'' =>
    intro res3
    obtain ⟨h0, cur3, si3⟩ := res3
    obtain ⟨u4, q4, c4, j4⟩ := step_cbnz_next (ret := ret e) core3.ctx pc3 (by decide) i2956 (by rw [e_rr]; exact h0)
    have core4 := core3.ext q4 c4 (good_pev1 A 2956) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
    -- 2960: x10 = the element's mem_size
    obtain ⟨nf5, nr5⟩ := node_bytes he _ F.hel 32 (by omega)
    have ok5 := rdok he A nf5 nr5
    have v5 := rd_val0 A nf5 nr5
    have g5 := good_rd A nf5 nr5 2960
    rw [← ofNat_add] at ok5 v5 g5
    obtain ⟨u5, q5, c5, r5⟩ := step_ld (ret := ret e) c4 j4.pc (by decide) i2960 (by decide) (by decide)
      (by rw [j4.regs, kk _ (by decide) (by decide) (by decide)]; exact I.x26) ok5
    have core5 := core4.ext q5 c5 g5 (fun j hj => r5.other j (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r5.mem])
    have x10 : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (en m a).memSize := by rw [r5.val, v5]; rfl
    -- 2964: x28 += mem_size
    obtain ⟨u6, q6, c6, r6⟩ := step_addr (ret := ret e) c5 r5.pc (by decide) i2964 (by decide) (by decide)
    have core6 := core5.ext q6 c6 (good_pev1 A 2964)
      (fun j hj => r6.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r6.mem])
    -- 2968: x27 -= 1
    obtain ⟨u7, q7, c7, r7⟩ := step_subi (ret := ret e) c6 r6.pc (by decide) i2968 (by decide) (by decide)
    have core7 := core6.ext q7 c7 (good_pev1 A 2968)
      (fun j hj => r7.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r7.mem])
    -- 2972: b 2908
    obtain ⟨u8, q8, c8, j8⟩ := step_b (ret := ret e) (d := 2908) c7 r7.pc (by decide) i2972 (by decide)
    have core8 := core7.ext q8 c8 (good_pev1 A 2972) (fun j _ => j8.regs j) (fun p _ => by rw [j8.mem])
    have m8 : u8.mem = g3.mem := by rw [j8.mem, r7.mem, r6.mem, r5.mem, j4.mem]
    have y28 : u5.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (stp.next + k * (en m a).memSize) := by
      rw [r5.other _ (by decide), j4.regs, kk _ (by decide) (by decide) (by decide), I.x28]
    have y27 : u6.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (cnt m a - k) := by
      rw [r6.other _ (by decide), r5.other _ (by decide), j4.regs, kk _ (by decide) (by decide) (by decide), I.x27]
    refine next u8 _ st'' ⟨core8, ?_, j8.pc, by omega, ?_, ?_, ?_, ?_, g_cur cur3 m8, si3, ?_⟩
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

/-- The end of the loop: 2908 to label 288. -/
theorem e_exit (A : Adm e m a) (j288 : J288 stB e m a) {r b : Nat} {stp : DState} (F : EF m a r b stp)
    {u : State} {evs : List Event} {stk : DState} (I : EInv e m a r b stp (cnt m a) u evs stk) : Done e m a stB := by
  obtain ⟨u1, q1, c1, j1⟩ := step_cbz_taken (ret := ret e) (d := 3344) I.core.ctx I.pc (by decide) i2908 (by decide)
    (by rw [I.x27, Nat.sub_self])
  have core1 := I.core.ext q1 c1 (good_pev1 A 2908) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
  have hb := e_budget F (Nat.le_refl _)
  have hl := I.len
  refine j288 u1 _ stk core1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j1.pc ?_
    (g_cur I.cur j1.mem)
  rw [F.walk, pe_elems_fixed F.hes F.h0 F.hdiv F.hlen, I.walk]

/-- The loop from 2908 to `Done`. -/
theorem e_loop (en' : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    (j288 : J288 stB e m a) {r b : Nat} {stp : DState} (F : EF m a r b stp) :
    ∀ n k u evs stk, cnt m a - k = n → EInv e m a r b stp k u evs stk → Done e m a stB
  | 0, k, u, evs, stk, hn, I => by
    have hk : k = cnt m a := by have := I.kle; omega
    subst hk
    exact e_exit A j288 F I
  | n + 1, k, u, evs, stk, hn, I =>
    e_iter en' cs he A ih F I (by omega) fun u' evs' stk' I' =>
      e_loop en' cs he A ih j288 F n (k + 1) u' evs' stk' (by omega) I'

end

end Ssz.ARM64.ssz_decode_value
