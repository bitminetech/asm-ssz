import SszProofs.ARM64.ssz_decode_value.PathE13
import SszProofs.ARM64.ssz_decode_value.KeepDeCall
import SszProofs.ARM64.ssz_decode_value.KeepLabels

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At SlotRef)
open Ssz.Reference (DState u32At decStep decFinish DecChild nodeRec checkOffsets)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall varTable nestedStep nestedStart nestedStop)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem n_iter_keeping (en' : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a) (keep : KeepIH m a)
    {r b : Nat} {stp : DState} {count : Nat} (F : NF m a r b stp count) {k : Nat} {u : State} {evs : List Event}
    {stk : DState} (I : NInv e m a r b stp count k u evs stk) (hkl : k < count)
    (before : KeepsUnstored m a u stk)
    (next : ∀ u' evs' stk', NInv e m a r b stp count (k + 1) u' evs' stk' → KeepsUnstored m a u' stk' → DoneKeeping e m a stB) : DoneKeeping e m a stB := by
  have fit := F.fit
  have scl := F.scl
  have fsc := F.fsc
  have e63 := pe_e63 he
  have ppe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have c64 : count < 2 ^ 64 := by omega
  have hpp : stp.pos = pos m a := pe_pos F.part
  obtain ⟨k1, k2, k3⟩ := pe_kinds F.hs
  -- 8204, 8208
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) I.core.ctx I.pc (by decide) i8204
  have core1 := I.core.flag s1 c1 (good_pev1 A 8204) f1
  have cs1 : ConditionHolds .CS u1.pstate = false := by
    rw [f1.pstate, cs_iff', I.x24, I.x27, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt c64]
    exact decide_eq_false (by omega)
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i8208 cs1
  have core2 := core1.jump s2 c2 (good_pev1 A 8208) j2
  have kk2 : ∀ j, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
  have m2 : u2.mem = u.mem := by rw [j2.mem, f1.mem]
  -- 8212: X11 = t
  obtain ⟨u3, s3, c3, r3⟩ := ld_loc A c2 j2.pc (by decide) i8212 rfl (by decide) (k := 168) (by omega)
  have core3 := core2.reg s3 c3 (fr_good A (c := 168) (by omega) 8212 false) r3
  have x11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by rw [r3.val, m2]; exact I.w168
  -- 8216: X12 = the start offset of entry k
  obtain ⟨rd4, vw4, g4⟩ := pe_word he A c3 (x := pos m a + 4 * k) (by omega) (by omega) 8216
  have ad4 : u3.readReg64 (.gpr 11#5) + u3.readReg64 (.gpr 24#5) <<< 2 = BitVec.ofNat 64 (pos m a + 4 * k) := by
    rw [x11, r3.other _ (by decide), kk2, I.x24]; exact pe_reg4 (by omega)
  obtain ⟨u4, s4, c4, r4⟩ := step_ldrw_reg (ret := ret e) c3 r3.pc (by decide) i8216 rfl (by decide)
    (by rw [ad4]; exact rd4)
  rw [ad4] at s4 r4
  have core4 := core3.reg s4 c4 g4 r4
  have v12 : u4.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (u32At m (pos m a + 4 * k)) := by rw [r4.val]; exact vw4
  -- 8220: X13 = k + 1
  obtain ⟨u5, s5, c5, r5⟩ := step_addi (ret := ret e) c4 r4.pc (by decide) i8220 rfl (by decide)
  have core5 := core4.reg s5 c5 (good_pev1 A 8220) r5
  have v13 : u5.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (k + 1) := by
    rw [r5.val, r4.other _ (by decide), r3.other _ (by decide), kk2, I.x24,
      show ((1#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat_add]
  -- 8224: X14 = scope
  obtain ⟨u6, s6, c6, r6⟩ := step_mov (ret := ret e) c5 r5.pc (by decide) i8224 rfl (by decide)
  have core6 := core5.reg s6 c6 (good_pev1 A 8224) r6
  have k6 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 →
      u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h11 h12 h13 h14 => by
    rw [r6.other _ h14, r5.other _ h13, r4.other _ h12, r3.other _ h11, kk2]
  have m6 : u6.mem = u.mem := by rw [r6.mem, r5.mem, r4.mem, r3.mem, m2]
  -- 8228 to 8240: X14 = stop
  obtain ⟨u7, evs7, core7, hl7, pc7, v14, k7, m7⟩ := n_stop he A F hkl core6 r6.pc
    (by rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide)]; exact x11)
    (by rw [r6.other _ (by decide)]; exact v13)
    (by rw [r6.val, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), kk2]; exact I.x25)
    (by rw [k6 _ (by decide) (by decide) (by decide) (by decide)]; exact I.x27)
  -- 8240: X15 = stop − start
  have hss := chk_at F.hchk hkl
  have hsl : nestedStop m (pos m a) (scope m a) count k < 2 ^ 64 := by
    rcases n_stop_lt (m := m) (a := a) (count := count) (k := k) with h | h <;> omega
  obtain ⟨u8, s8, c8, r8⟩ := step_subr (ret := ret e) core7.ctx pc7 (by decide) i8240 (by decide) (by decide)
  have core8 := core7.reg s8 c8 (good_pev1 A 8240) r8
  have v15 : u8.readReg64 (.gpr 15#5) = BitVec.ofNat 64
      (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) := by
    rw [r8.val, v14, k7 _ (by decide), r6.other _ (by decide), r5.other _ (by decide), v12]
    exact g_sub_ofN hss hsl
  have m8 : u8.mem = u.mem := by rw [r8.mem, m7, m6]
  -- 8244: X28 = cursor.next
  obtain ⟨u9, s9, c9, r9, g9⟩ := pe_curN he A core8 (g_cur I.cur m8) r8.pc (by decide) i8244 rfl (by decide)
  have core9 := core8.reg s9 c9 g9 r9
  have m9 : u9.mem = u.mem := by rw [r9.mem, m8]
  have k9 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → j ≠ 15#5 → j ≠ 28#5 →
      u9.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h11 h12 h13 h14 h15 h28 => by
    rw [r9.other _ h28, r8.other _ h15, k7 _ h14, k6 _ h11 h12 h13 h14]
  obtain ⟨E9, core9', hlen9⟩ : ∃ E, Core e m a u9 E ∧ E.length ≤ evs.length + 12 :=
    ⟨_, core9, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
  -- 8248 to 8288: DE_CHILD and the call
  have htop : Ssz.Proofs.Reference.CallSite.DecodeChild.TopCall m a (nd m a).element
      ⟨stk.next, stk.next, Ssz.Layout.formNested⟩
      (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) stk := by
    have h := DecCall.elemNested r b stp F.part k1 k2 k3 F.hes F.hne count (by rw [hpp]; exact F.htab)
      (by rw [hpp]; exact F.hchk) k hkl stk (by rw [hpp]; exact I.walk)
    rw [hpp] at h
    exact h
  obtain ⟨g10, evs10, core10, pc10, len10, kept10, fr10, res10⟩ :=
    de_call_keeping (j := (nd m a).element) (t := ⟨stk.next, stk.next, Ssz.Layout.formNested⟩)
      (sc := nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) (st' := stk)
      en' cs he A ih keep core9' dc7000 r9.pc (by decide) (by decide) i8284
      (by decide) (by decide) (by decide) (by decide)
      r9.val r9.val
      (by show (1#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formNested; decide) (by rw [r9.other _ (by decide)]; exact v15)
      (by rw [k9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact I.x26)
      (g_cur I.cur m9) I.si htop (before.mem_eq m9)
  have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 28#5 → g10.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h1 h2 h3 => by
      rw [kept10 j h1 h2]
      apply k9 j _ _ _ _ _ h3 <;> intro hj <;> subst hj <;> simp at h1
  revert res10
  cases hk : kid m a (nd m a).element ⟨stk.next, stk.next, Ssz.Layout.formNested⟩
      (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) stk with
  | error c =>
    intro res10
    obtain ⟨h0, hc⟩ := res10
    obtain ⟨u11, q11, c11, j11⟩ := step_cbnz_taken (ret := ret e) (d := 8460) core10.ctx pc10 (by decide) i8288
      (by decide)
      (by rw [e_rr]; intro hz; apply hc; rw [← h0]; show (g10.readReg64 (.gpr 0#5)).toNat = 0; rw [hz]; rfl)
    have core11 := core10.ext q11 c11 (good_pev1 A 8288) (fun j _ => j11.regs j) (fun p _ => by rw [j11.mem])
    have hl := I.len
    have hb := n_budget F (k := k + 1) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hb
    have bad := pe_nested_err F.part F.walk F.hes F.hne F.htab F.hchk hkl I.walk hk
    exact keep_of_error bad (done_here (c := c) core11 j11.pc (by rw [x, j11.regs]; exact h0)
      bad
      (by
        simp only [List.length_append, List.length_cons, List.length_nil]
        generalize k * (30 + 2 ^ (72 * rank m a)) = KX at hb hl
        omega))
  | ok st'' =>
    intro res10
    obtain ⟨h0, cur10, si10, keep10⟩ := res10
    obtain ⟨u11, q11, c11, j11⟩ := step_cbnz_next (ret := ret e) core10.ctx pc10 (by decide) i8288
      (by rw [e_rr]; exact h0)
    have core11 := core10.ext q11 c11 (good_pev1 A 8288) (fun j _ => j11.regs j) (fun p _ => by rw [j11.mem])
    -- 8292: X24 = k + 1
    obtain ⟨u12, q12, c12, r12⟩ := step_addi (ret := ret e) c11 j11.pc (by decide) i8292 rfl (by decide)
    have core12 := core11.reg q12 c12 (good_pev1 A 8292) r12
    -- 8296: b 8204
    obtain ⟨u13, q13, c13, j13⟩ := step_b (ret := ret e) (d := 8204) c12 r12.pc (by decide) i8296 (by decide)
    have core13 := core12.jump q13 c13 (good_pev1 A 8296) j13
    have m13 : u13.mem = g10.mem := by rw [j13.mem, r12.mem, j11.mem]
    have k13 : ∀ j : BitVec 5, j ≠ 24#5 → u13.readReg64 (.gpr j) = g10.readReg64 (.gpr j) := fun j hj => by
      rw [j13.regs, r12.other _ hj, j11.regs]
    refine next u13 _ st'' ⟨core13, ?_, j13.pc, by omega, ?_, ?_, ?_, ?_, ?_, g_cur cur10 m13, si10, ?_⟩ (keep10.mem_eq m13)
    · have hl := I.len
      simp only [List.length_append, List.length_cons, List.length_nil] at hl len10 ⊢
      rw [Nat.add_mul, Nat.one_mul]
      generalize k * (30 + 2 ^ (72 * rank m a)) = KX at hl ⊢
      omega
    · rw [j13.regs, r12.val, j11.regs, kk _ (by decide) (by decide) (by decide), I.x24,
        show ((1#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat_add]
    · rw [k13 _ (by decide), kk _ (by decide) (by decide) (by decide)]; exact I.x25
    · rw [k13 _ (by decide), kk _ (by decide) (by decide) (by decide)]; exact I.x26
    · rw [k13 _ (by decide), kk _ (by decide) (by decide) (by decide)]; exact I.x27
    · rw [m13, read64_congr fun j hj => fr10 _ (by unfold Within; bv_omega), m9]
      exact I.w168
    · rw [nest_succ, I.walk]; exact hk

/-- The end of the loop: 8204 to label 288. -/
theorem n_exit_keeping (A : Adm e m a) (j288 : J288K stB e m a) {r b : Nat} {stp : DState} {count : Nat}
    (F : NF m a r b stp count) {u : State} {evs : List Event} {stk : DState}
    (I : NInv e m a r b stp count count u evs stk) (before : KeepsUnstored m a u stk) : DoneKeeping e m a stB := by
  have c64 : count < 2 ^ 64 := by have := F.fsc; have := F.scl; omega
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) I.core.ctx I.pc (by decide) i8204
  have core1 := I.core.flag s1 c1 (good_pev1 A 8204) f1
  have cs1 : ConditionHolds .CS u1.pstate = true := by
    rw [f1.pstate, cs_iff', I.x24, I.x27]; exact decide_eq_true (le_refl _)
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 8300) c1 f1.pc (by decide) i8208 (by decide) cs1
  have core2 := core1.jump s2 c2 (good_pev1 A 8208) j2
  have hb := n_budget F (Nat.le_refl _)
  have hl := I.len
  refine j288 u2 _ stk core2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j2.pc ?_
    (g_cur I.cur (by rw [j2.mem, f1.mem])) (before.mem_eq (by rw [j2.mem, f1.mem]))
  rw [F.walk, pe_nested_eq F.part F.hes F.hne F.htab F.hchk, I.walk]

/-- The loop from 8204 to `Done`. -/
theorem n_loop_keeping (en' : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a) (keep : KeepIH m a)
    (j288 : J288K stB e m a) {r b : Nat} {stp : DState} {count : Nat} (F : NF m a r b stp count) :
    ∀ n k u evs stk, count - k = n → NInv e m a r b stp count k u evs stk → KeepsUnstored m a u stk → DoneKeeping e m a stB
  | 0, k, u, evs, stk, hn, I, before => by
    have hk : k = count := by have := I.kle; omega
    subst hk
    exact n_exit_keeping A j288 F I before
  | n + 1, k, u, evs, stk, hn, I, before =>
    n_iter_keeping en' cs he A ih keep F I (by omega) before fun u' evs' stk' I' next =>
      n_loop_keeping en' cs he A ih keep j288 F n (k + 1) u' evs' stk' (by omega) I' next

end
end Ssz.ARM64.ssz_decode_value
