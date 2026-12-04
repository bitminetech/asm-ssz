import SszProofs.ARM64.ssz_decode_value.PathE12

/-!
Group (e), label 68 (3248 to 3340): the loop over the variable-size entries of a part, one
self call per entry (`DE_CHILD` 3292 to 3328, slot `⟨next, next, NESTED⟩`, scope
`stop − start` from the offset table at `t`, saved at `S0 + 168`), a refusal to 280, the next
entry; at the end label 288.

- `NF`: the facts of the part the loop needs. `NInv k`: the state at 3248 after `k` entries.
- `n_stop`: 3272 to 3284 (X14 = the end offset of entry `k`).
- `n_iter`: one entry. `n_exit`: the end (3248 to 3344). `n_loop`: the loop to `Done`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At SlotRef)
open Ssz.Reference (DState u32At decStep decFinish DecChild nodeRec checkOffsets)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall varTable nestedStep nestedStart nestedStop)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The facts of a part of variable-size elements after the offset checks. -/
structure NF (m : Bytes) (a : Args) (r b : Nat) (stp : DState) (count : Nat) : Prop where
  part : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp
  walk : peWalk m a r b stp
  hs : (nd m a).kind = Ssz.Layout.kindVector ∨ (nd m a).kind = Ssz.Layout.kindList
  hes : (en m a).sszSize = 0
  hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0)
  htab : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count
  hchk : checkOffsets m (pos m a) (scope m a) count = .ok ()
  scl : scope m a < 2 ^ 32
  fit : pos m a + 4 * count ≤ endAddr m a
  fsc : 4 * count ≤ scope m a

/-- The state at 3248 after `k` entries. -/
structure NInv (e : Env) (m : Bytes) (a : Args) (r b : Nat) (stp : DState) (count k : Nat) (u : State)
    (evs : List Event) (stk : DState) : Prop where
  core : Core e m a u evs
  len : evs.length ≤ 2 ^ 71 + 20 + k * (30 + 2 ^ (72 * rank m a))
  pc : u.pc = e.base + BitVec.ofNat 64 3248
  kle : k ≤ count
  x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 k
  x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a)
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element)
  x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count
  w168 : u.mem.read64 (S0 e.state + BitVec.ofNat 64 168) = BitVec.ofNat 64 (pos m a)
  cur : CurAt m a u stk
  si : StoresIn m a stk
  walk : (List.range k).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
    (nestedStart r b stp count) = .ok stk

/-- The DE_CHILD words of label 68. -/
theorem dc3292 : DeCode 3292 28#5 28#5 1#16 15#5 26#5 :=
  ⟨i3292, i3296, i3300, i3304, i3308, i3312, i3316, i3320, i3324⟩

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The step bound covers the whole loop. -/
theorem n_budget {r b : Nat} {stp : DState} {count : Nat} (F : NF m a r b stp count) {k : Nat} (hk : k ≤ count) :
    2 ^ 71 + 20 + k * (30 + 2 ^ (72 * rank m a)) + 40 ≤ stB m a := by
  have hX : 2 ^ 72 ≤ 2 ^ (72 * rank m a) := Nat.pow_le_pow_right (by decide) (by have := rank_pos m a; omega)
  have hst := stB_ge m a
  have h1 : k * (30 + 2 ^ (72 * rank m a)) ≤ 2 ^ 32 * (30 + 2 ^ (72 * rank m a)) :=
    Nat.mul_le_mul_right _ (by have := F.fsc; have := F.scl; omega)
  generalize 2 ^ (72 * rank m a) = X at *
  have e32 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  have e71 : (2 : Nat) ^ 71 = 2361183241434822606848 := by norm_num
  have e72 : (2 : Nat) ^ 72 = 4722366482869645213696 := by norm_num
  rw [e32, Nat.mul_add 4294967296] at h1
  rw [e72] at hst hX
  rw [e71]
  generalize k * (30 + X) = KX at *
  omega

theorem n_stop_lt {count k : Nat} : nestedStop m (pos m a) (scope m a) count k < 2 ^ 32 ∨
    nestedStop m (pos m a) (scope m a) count k = scope m a := by
  unfold nestedStop
  split
  · exact Or.inl (Ssz.Proofs.Reference.DecodeEntry2.u32_lt m _)
  · exact Or.inr rfl

/-- 3272 to 3284: X14 = the end offset of entry `k`. -/
theorem n_stop (he : entry m a) (A : Adm e m a) {r b : Nat} {stp : DState} {count k : Nat}
    (F : NF m a r b stp count) (hkl : k < count) {u : State} {evs : List Event} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 3272)
    (x11 : u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a))
    (x13 : u.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (k + 1))
    (x14 : u.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (scope m a))
    (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count) :
    ∃ v evs', Core e m a v (evs ++ evs') ∧ evs'.length ≤ 3 ∧ v.pc = e.base + BitVec.ofNat 64 3284 ∧
      v.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (nestedStop m (pos m a) (scope m a) count k) ∧
      (∀ j, j ≠ 14#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧ v.mem = u.mem := by
  have fit := F.fit
  have scl := F.scl
  have e63 := pe_e63 he
  have c64 : count < 2 ^ 64 := by omega
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (by decide) i3272
  have core1 := core.flag s1 c1 (good_pev1 A 3272) f1
  have cs1 : ConditionHolds .CS u1.pstate = decide (count ≤ k + 1) := by
    rw [f1.pstate, cs_iff', x13, x27, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt c64]
  by_cases hlast : count ≤ k + 1
  · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 3284) c1 f1.pc (by decide) i3276 (by decide)
      (by rw [cs1]; exact decide_eq_true hlast)
    have core2 := core1.jump s2 c2 (good_pev1 A 3276) j2
    refine ⟨u2, _, by simpa only [List.append_assoc] using core2, by simp, j2.pc, ?_,
      fun j _ => by rw [j2.regs, f1.regs], by rw [j2.mem, f1.mem]⟩
    rw [j2.regs, f1.regs, x14]
    unfold nestedStop; rw [if_neg (by omega)]
  · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i3276
      (by rw [cs1]; exact decide_eq_false hlast)
    have core2 := core1.jump s2 c2 (good_pev1 A 3276) j2
    obtain ⟨rd3, vw3, g3⟩ := pe_word he A c2 (x := pos m a + 4 * (k + 1)) (by omega) (by omega) 3280
    have ad3 : u2.readReg64 (.gpr 11#5) + u2.readReg64 (.gpr 13#5) <<< 2 =
        BitVec.ofNat 64 (pos m a + 4 * (k + 1)) := by
      rw [j2.regs, f1.regs, j2.regs, f1.regs, x11, x13]; exact pe_reg4 (by omega)
    obtain ⟨u3, s3, c3, r3⟩ := step_ldrw_reg (ret := ret e) c2 j2.pc (by decide) i3280 rfl (by decide)
      (by rw [ad3]; exact rd3)
    rw [ad3] at s3 r3
    have core3 := core2.reg s3 c3 g3 r3
    refine ⟨u3, _, by simpa only [List.append_assoc] using core3, by simp, r3.pc, ?_,
      fun j hj => by rw [r3.other _ hj, j2.regs, f1.regs], by rw [r3.mem, j2.mem, f1.mem]⟩
    rw [r3.val, vw3]
    unfold nestedStop; rw [if_pos (by omega)]

/-- One entry: 3248 to 3340, back to 3248 with `NInv (k + 1)`, or a refusal. -/
theorem n_iter (en' : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    {r b : Nat} {stp : DState} {count : Nat} (F : NF m a r b stp count) {k : Nat} {u : State} {evs : List Event}
    {stk : DState} (I : NInv e m a r b stp count k u evs stk) (hkl : k < count)
    (next : ∀ u' evs' stk', NInv e m a r b stp count (k + 1) u' evs' stk' → Done e m a stB) : Done e m a stB := by
  have fit := F.fit
  have scl := F.scl
  have fsc := F.fsc
  have e63 := pe_e63 he
  have ppe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have c64 : count < 2 ^ 64 := by omega
  have hpp : stp.pos = pos m a := pe_pos F.part
  obtain ⟨k1, k2, k3⟩ := pe_kinds F.hs
  -- 3248, 3252
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) I.core.ctx I.pc (by decide) i3248
  have core1 := I.core.flag s1 c1 (good_pev1 A 3248) f1
  have cs1 : ConditionHolds .CS u1.pstate = false := by
    rw [f1.pstate, cs_iff', I.x24, I.x27, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt c64]
    exact decide_eq_false (by omega)
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i3252 cs1
  have core2 := core1.jump s2 c2 (good_pev1 A 3252) j2
  have kk2 : ∀ j, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
  have m2 : u2.mem = u.mem := by rw [j2.mem, f1.mem]
  -- 3256: X11 = t
  obtain ⟨u3, s3, c3, r3⟩ := ld_loc A c2 j2.pc (by decide) i3256 rfl (by decide) (k := 168) (by omega)
  have core3 := core2.reg s3 c3 (fr_good A (c := 168) (by omega) 3256 false) r3
  have x11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by rw [r3.val, m2]; exact I.w168
  -- 3260: X12 = the start offset of entry k
  obtain ⟨rd4, vw4, g4⟩ := pe_word he A c3 (x := pos m a + 4 * k) (by omega) (by omega) 3260
  have ad4 : u3.readReg64 (.gpr 11#5) + u3.readReg64 (.gpr 24#5) <<< 2 = BitVec.ofNat 64 (pos m a + 4 * k) := by
    rw [x11, r3.other _ (by decide), kk2, I.x24]; exact pe_reg4 (by omega)
  obtain ⟨u4, s4, c4, r4⟩ := step_ldrw_reg (ret := ret e) c3 r3.pc (by decide) i3260 rfl (by decide)
    (by rw [ad4]; exact rd4)
  rw [ad4] at s4 r4
  have core4 := core3.reg s4 c4 g4 r4
  have v12 : u4.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (u32At m (pos m a + 4 * k)) := by rw [r4.val]; exact vw4
  -- 3264: X13 = k + 1
  obtain ⟨u5, s5, c5, r5⟩ := step_addi (ret := ret e) c4 r4.pc (by decide) i3264 rfl (by decide)
  have core5 := core4.reg s5 c5 (good_pev1 A 3264) r5
  have v13 : u5.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (k + 1) := by
    rw [r5.val, r4.other _ (by decide), r3.other _ (by decide), kk2, I.x24,
      show ((1#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat_add]
  -- 3268: X14 = scope
  obtain ⟨u6, s6, c6, r6⟩ := step_mov (ret := ret e) c5 r5.pc (by decide) i3268 rfl (by decide)
  have core6 := core5.reg s6 c6 (good_pev1 A 3268) r6
  have k6 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 →
      u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h11 h12 h13 h14 => by
    rw [r6.other _ h14, r5.other _ h13, r4.other _ h12, r3.other _ h11, kk2]
  have m6 : u6.mem = u.mem := by rw [r6.mem, r5.mem, r4.mem, r3.mem, m2]
  -- 3272 to 3284: X14 = stop
  obtain ⟨u7, evs7, core7, hl7, pc7, v14, k7, m7⟩ := n_stop he A F hkl core6 r6.pc
    (by rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide)]; exact x11)
    (by rw [r6.other _ (by decide)]; exact v13)
    (by rw [r6.val, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), kk2]; exact I.x25)
    (by rw [k6 _ (by decide) (by decide) (by decide) (by decide)]; exact I.x27)
  -- 3284: X15 = stop − start
  have hss := chk_at F.hchk hkl
  have hsl : nestedStop m (pos m a) (scope m a) count k < 2 ^ 64 := by
    rcases n_stop_lt (m := m) (a := a) (count := count) (k := k) with h | h <;> omega
  obtain ⟨u8, s8, c8, r8⟩ := step_subr (ret := ret e) core7.ctx pc7 (by decide) i3284 (by decide) (by decide)
  have core8 := core7.reg s8 c8 (good_pev1 A 3284) r8
  have v15 : u8.readReg64 (.gpr 15#5) = BitVec.ofNat 64
      (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) := by
    rw [r8.val, v14, k7 _ (by decide), r6.other _ (by decide), r5.other _ (by decide), v12]
    exact g_sub_ofN hss hsl
  have m8 : u8.mem = u.mem := by rw [r8.mem, m7, m6]
  -- 3288: X28 = cursor.next
  obtain ⟨u9, s9, c9, r9, g9⟩ := pe_curN he A core8 (g_cur I.cur m8) r8.pc (by decide) i3288 rfl (by decide)
  have core9 := core8.reg s9 c9 g9 r9
  have m9 : u9.mem = u.mem := by rw [r9.mem, m8]
  have k9 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → j ≠ 15#5 → j ≠ 28#5 →
      u9.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h11 h12 h13 h14 h15 h28 => by
    rw [r9.other _ h28, r8.other _ h15, k7 _ h14, k6 _ h11 h12 h13 h14]
  obtain ⟨E9, core9', hlen9⟩ : ∃ E, Core e m a u9 E ∧ E.length ≤ evs.length + 12 :=
    ⟨_, core9, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
  -- 3292 to 3332: DE_CHILD and the call
  have hpos : stk.pos < 2 ^ 64 := by rw [← I.cur.pos]; exact u64_lt _ _
  have hnext : stk.next < 2 ^ 64 := by rw [← I.cur.next]; exact u64_lt _ _
  have htop : Ssz.Proofs.Reference.CallSite.DecodeChild.TopCall m a (nd m a).element
      ⟨stk.next, stk.next, Ssz.Layout.formNested⟩
      (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) stk := by
    have h := DecCall.elemNested r b stp F.part k1 k2 k3 F.hes F.hne count (by rw [hpp]; exact F.htab)
      (by rw [hpp]; exact F.hchk) k hkl stk (by rw [hpp]; exact I.walk)
    rw [hpp] at h
    exact h
  obtain ⟨g10, evs10, core10, pc10, len10, kept10, fr10, res10⟩ :=
    de_call (j := (nd m a).element) (t := ⟨stk.next, stk.next, Ssz.Layout.formNested⟩)
      (sc := nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) (st' := stk)
      en' cs he A ih core9' dc3292 r9.pc (by decide) (by decide) i3328
      (by decide) (by decide) (by decide) (by decide)
      r9.val r9.val
      (by show (1#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formNested; decide) (by rw [r9.other _ (by decide)]; exact v15)
      (by rw [k9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact I.x26)
      hnext hnext (show Ssz.Layout.formNested < 2 ^ 64 by decide) (by omega)
      (g_cur I.cur m9) I.si hpos hnext htop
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
    obtain ⟨u11, q11, c11, j11⟩ := step_cbnz_taken (ret := ret e) (d := 3504) core10.ctx pc10 (by decide) i3332
      (by decide)
      (by rw [e_rr]; intro hz; apply hc; rw [← h0]; show (g10.readReg64 (.gpr 0#5)).toNat = 0; rw [hz]; rfl)
    have core11 := core10.ext q11 c11 (good_pev1 A 3332) (fun j _ => j11.regs j) (fun p _ => by rw [j11.mem])
    have hl := I.len
    have hb := n_budget F (k := k + 1) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hb
    exact done_here (c := c) core11 j11.pc (by rw [x, j11.regs]; exact h0)
      (pe_nested_err F.part F.walk F.hes F.hne F.htab F.hchk hkl I.walk hk)
      (by
        simp only [List.length_append, List.length_cons, List.length_nil]
        generalize k * (30 + 2 ^ (72 * rank m a)) = KX at hb hl
        omega)
  | ok st'' =>
    intro res10
    obtain ⟨h0, cur10, si10⟩ := res10
    obtain ⟨u11, q11, c11, j11⟩ := step_cbnz_next (ret := ret e) core10.ctx pc10 (by decide) i3332
      (by rw [e_rr]; exact h0)
    have core11 := core10.ext q11 c11 (good_pev1 A 3332) (fun j _ => j11.regs j) (fun p _ => by rw [j11.mem])
    -- 3336: X24 = k + 1
    obtain ⟨u12, q12, c12, r12⟩ := step_addi (ret := ret e) c11 j11.pc (by decide) i3336 rfl (by decide)
    have core12 := core11.reg q12 c12 (good_pev1 A 3336) r12
    -- 3340: b 3248
    obtain ⟨u13, q13, c13, j13⟩ := step_b (ret := ret e) (d := 3248) c12 r12.pc (by decide) i3340 (by decide)
    have core13 := core12.jump q13 c13 (good_pev1 A 3340) j13
    have m13 : u13.mem = g10.mem := by rw [j13.mem, r12.mem, j11.mem]
    have k13 : ∀ j : BitVec 5, j ≠ 24#5 → u13.readReg64 (.gpr j) = g10.readReg64 (.gpr j) := fun j hj => by
      rw [j13.regs, r12.other _ hj, j11.regs]
    refine next u13 _ st'' ⟨core13, ?_, j13.pc, by omega, ?_, ?_, ?_, ?_, ?_, g_cur cur10 m13, si10, ?_⟩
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

/-- The end of the loop: 3248 to label 288. -/
theorem n_exit (A : Adm e m a) (j288 : J288 stB e m a) {r b : Nat} {stp : DState} {count : Nat}
    (F : NF m a r b stp count) {u : State} {evs : List Event} {stk : DState}
    (I : NInv e m a r b stp count count u evs stk) : Done e m a stB := by
  have c64 : count < 2 ^ 64 := by have := F.fsc; have := F.scl; omega
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) I.core.ctx I.pc (by decide) i3248
  have core1 := I.core.flag s1 c1 (good_pev1 A 3248) f1
  have cs1 : ConditionHolds .CS u1.pstate = true := by
    rw [f1.pstate, cs_iff', I.x24, I.x27]; exact decide_eq_true (le_refl _)
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 3344) c1 f1.pc (by decide) i3252 (by decide) cs1
  have core2 := core1.jump s2 c2 (good_pev1 A 3252) j2
  have hb := n_budget F (Nat.le_refl _)
  have hl := I.len
  refine j288 u2 _ stk core2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j2.pc ?_
    (g_cur I.cur (by rw [j2.mem, f1.mem]))
  rw [F.walk, pe_nested_eq F.part F.hes F.hne F.htab F.hchk, I.walk]

/-- The loop from 3248 to `Done`. -/
theorem n_loop (en' : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    (j288 : J288 stB e m a) {r b : Nat} {stp : DState} {count : Nat} (F : NF m a r b stp count) :
    ∀ n k u evs stk, count - k = n → NInv e m a r b stp count k u evs stk → Done e m a stB
  | 0, k, u, evs, stk, hn, I => by
    have hk : k = count := by have := I.kle; omega
    subst hk
    exact n_exit A j288 F I
  | n + 1, k, u, evs, stk, hn, I =>
    n_iter en' cs he A ih F I (by omega) fun u' evs' stk' I' =>
      n_loop en' cs he A ih j288 F n (k + 1) u' evs' stk' (by omega) I'

end

end Ssz.ARM64.ssz_decode_value
