import SszProofs.ARM64.ssz_decode_value.PubGE3

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut)
open Ssz.Layout (u64At SlotRef)
open Ssz.Reference (DState u32At decStep decFinish nodeRec checkOffsets)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall nestedStop)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem Acc.flagE {u₀ u v : State} {evs₀ L E : List Event} {o : Nat} {ps : PState}
    (acc : Acc e m a u₀ evs₀ u L) (sg : Seg e.base e.sha (ret e) u v E)
    (ctx : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (good : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) E)
    (r : FlagOut e.base o u v ps) : Acc e m a u₀ evs₀ v (L ++ E) :=
  acc.ext sg ctx good (fun j _ => r.regs j) (fun q _ => by rw [r.mem])

theorem Acc.jumpE {u₀ u v : State} {evs₀ L E : List Event} {o : Nat}
    (acc : Acc e m a u₀ evs₀ u L) (sg : Seg e.base e.sha (ret e) u v E)
    (ctx : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (good : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) E)
    (r : JumpOut e.base o u v) : Acc e m a u₀ evs₀ v (L ++ E) :=
  acc.ext sg ctx good (fun j _ => r.regs j) (fun q _ => by rw [r.mem])

def nStopEv (base sp : BitVec 64) (pos count k : Nat) : List Event :=
  [pev base 6980 sp, pev base 6984 sp] ++
    if k + 1 < count then [bev base 6988 sp false (BitVec.ofNat 64 (pos + 4 * (k + 1))) 4]
    else []

theorem n_stop_trace (he : entry m a) (A : Adm e m a) {r b : Nat} {stp : DState} {count k : Nat}
    (F : NF m a r b stp count) (hkl : k < count) {u₀ u : State} {evs L : List Event}
    (core : Acc e m a u₀ evs u L) (pc : u.pc = e.base + BitVec.ofNat 64 6980)
    (x11 : u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a))
    (x13 : u.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (k + 1))
    (x14 : u.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (scope m a))
    (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count) :
    ∃ v, Acc e m a u₀ evs v (L ++ nStopEv e.base (T0 e).sp (pos m a) count k) ∧
      v.pc = e.base + BitVec.ofNat 64 6992 ∧
      v.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (nestedStop m (pos m a) (scope m a) count k) ∧
      (∀ j, j ≠ 14#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧ v.mem = u.mem := by
  have fit := F.fit
  have scl := F.scl
  have e63 := pe_e63 he
  have c64 : count < 2 ^ 64 := by omega
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (by decide) i6980
  have core1 := core.flagE s1 c1 (good_pev1 A 6980) f1
  have cs1 : ConditionHolds .CS u1.pstate = decide (count ≤ k + 1) := by
    rw [f1.pstate, cs_iff', x13, x27, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt c64]
  by_cases hlast : count ≤ k + 1
  · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 6992) c1 f1.pc (by decide) i6984 (by decide)
      (by rw [cs1]; exact decide_eq_true hlast)
    have core2 := core1.jumpE s2 c2 (good_pev1 A 6984) j2
    refine ⟨u2, ?_, j2.pc, ?_,
      fun j _ => by rw [j2.regs, f1.regs], by rw [j2.mem, f1.mem]⟩
    · exact Acc.of_eq (by simp [nStopEv, show ¬k + 1 < count by omega]) core2
    · rw [j2.regs, f1.regs, x14]
      unfold nestedStop; rw [if_neg (by omega)]
  · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i6984
      (by rw [cs1]; exact decide_eq_false hlast)
    have core2 := core1.jumpE s2 c2 (good_pev1 A 6984) j2
    obtain ⟨rd3, vw3, g3⟩ := pe_word he A c2 (x := pos m a + 4 * (k + 1)) (by omega) (by omega) 6988
    have ad3 : u2.readReg64 (.gpr 11#5) + u2.readReg64 (.gpr 13#5) <<< 2 =
        BitVec.ofNat 64 (pos m a + 4 * (k + 1)) := by
      rw [j2.regs, f1.regs, j2.regs, f1.regs, x11, x13]; exact pe_reg4 (by omega)
    obtain ⟨u3, s3, c3, r3⟩ := step_ldrw_reg (ret := ret e) c2 j2.pc (by decide) i6988 rfl (by decide)
      (by rw [ad3]; exact rd3)
    rw [ad3] at s3 r3
    have core3 := core2.regE s3 c3 g3 r3
    refine ⟨u3, ?_, r3.pc, ?_,
      fun j hj => by rw [r3.other _ hj, j2.regs, f1.regs], by rw [r3.mem, j2.mem, f1.mem]⟩
    · exact Acc.of_eq (by simp [nStopEv, show k + 1 < count by omega, sp_T0]) core3
    · rw [r3.val, vw3]
      unfold nestedStop; rw [if_pos (by omega)]

/-- Read the offset bounds and load the cursor before the nested child call. -/
def nPreEv (base sp S : BitVec 64) (pos cursor count k : Nat) : List Event :=
  [pev base 6956 sp, pev base 6960 sp, aev base 6964 sp false (S + 168#64),
    bev base 6968 sp false (BitVec.ofNat 64 (pos + 4 * k)) 4,
    pev base 6972 sp, pev base 6976 sp] ++ nStopEv base sp pos count k ++
    [pev base 6992 sp, aev base 6996 sp false (BitVec.ofNat 64 cursor + 8#64)]

theorem n_pre_trace (he : entry m a) (A : Adm e m a) {r b count k : Nat} {stp stk : DState}
    (F : NF m a r b stp count) {u : State} {evs : List Event} (I : NIP e m a r b stp count k u evs stk)
    (hkl : k < count) :
    let sc := nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)
    ∃ v, Acc e m a u evs v (nPreEv e.base (T0 e).sp (S0 e.state) (pos m a) a.cursor count k) ∧
      v.pc = e.base + BitVec.ofNat 64 7000 ∧ v.readReg64 (.gpr 28#5) = BitVec.ofNat 64 stk.next ∧
      v.readReg64 (.gpr 15#5) = BitVec.ofNat 64 sc ∧
      v.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element) ∧ CurAt m a v stk ∧
      (∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → j ≠ 15#5 → j ≠ 28#5 →
        v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧ v.mem = u.mem ∧
      TopCall m a (nd m a).element ⟨stk.next, stk.next, Ssz.Layout.formNested⟩ sc stk := by
  have fit := F.fit
  have scl := F.scl
  have fsc := F.fsc
  have e63 := pe_e63 he
  have ppe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have c64 : count < 2 ^ 64 := by omega
  have hpp : stp.pos = pos m a := pe_pos F.part
  obtain ⟨k1, k2, k3⟩ := pe_kinds F.hs
  have acc := Acc.start I.core
  -- 6956, 6960
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) I.core.ctx I.pc (by decide) i6956
  have core1 := acc.flagE s1 c1 (good_pev1 A 6956) f1
  have cs1 : ConditionHolds .CS u1.pstate = false := by
    rw [f1.pstate, cs_iff', I.x24, I.x27, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt c64]
    exact decide_eq_false (by omega)
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i6960 cs1
  have core2 := core1.jumpE s2 c2 (good_pev1 A 6960) j2
  have kk2 : ∀ j, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
  have m2 : u2.mem = u.mem := by rw [j2.mem, f1.mem]
  -- 6964: X11 = t
  obtain ⟨u3, s3, c3, r3⟩ := ld_loc A c2 j2.pc (by decide) i6964 rfl (by decide) (k := 168) (by omega)
  have core3 := core2.regE s3 c3 (fr_good A (c := 168) (by omega) 6964 false) r3
  have x11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by rw [r3.val, m2]; exact I.w168
  -- 6968: X12 = the start offset of entry k
  obtain ⟨rd4, vw4, g4⟩ := pe_word he A c3 (x := pos m a + 4 * k) (by omega) (by omega) 6968
  have ad4 : u3.readReg64 (.gpr 11#5) + u3.readReg64 (.gpr 24#5) <<< 2 = BitVec.ofNat 64 (pos m a + 4 * k) := by
    rw [x11, r3.other _ (by decide), kk2, I.x24]; exact pe_reg4 (by omega)
  obtain ⟨u4, s4, c4, r4⟩ := step_ldrw_reg (ret := ret e) c3 r3.pc (by decide) i6968 rfl (by decide)
    (by rw [ad4]; exact rd4)
  rw [ad4] at s4 r4
  have core4 := core3.regE s4 c4 g4 r4
  have v12 : u4.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (u32At m (pos m a + 4 * k)) := by rw [r4.val]; exact vw4
  -- 6972: X13 = k + 1
  obtain ⟨u5, s5, c5, r5⟩ := step_addi (ret := ret e) c4 r4.pc (by decide) i6972 rfl (by decide)
  have core5 := core4.regE s5 c5 (good_pev1 A 6972) r5
  have v13 : u5.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (k + 1) := by
    rw [r5.val, r4.other _ (by decide), r3.other _ (by decide), kk2, I.x24,
      show ((1#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofNat_add]
  -- 6976: X14 = scope
  obtain ⟨u6, s6, c6, r6⟩ := step_mov (ret := ret e) c5 r5.pc (by decide) i6976 rfl (by decide)
  have core6 := core5.regE s6 c6 (good_pev1 A 6976) r6
  have k6 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 →
      u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h11 h12 h13 h14 => by
    rw [r6.other _ h14, r5.other _ h13, r4.other _ h12, r3.other _ h11, kk2]
  have m6 : u6.mem = u.mem := by rw [r6.mem, r5.mem, r4.mem, r3.mem, m2]
  -- 6980 to 6992: X14 = stop
  obtain ⟨u7, core7, pc7, v14, k7, m7⟩ := n_stop_trace he A F hkl core6 r6.pc
    (by rw [r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide)]; exact x11)
    (by rw [r6.other _ (by decide)]; exact v13)
    (by rw [r6.val, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), kk2]; exact I.x25)
    (by rw [k6 _ (by decide) (by decide) (by decide) (by decide)]; exact I.x27)
  -- 6992: X15 = stop − start
  have hss := chk_at F.hchk hkl
  have hsl : nestedStop m (pos m a) (scope m a) count k < 2 ^ 64 := by
    rcases n_stop_lt (m := m) (a := a) (count := count) (k := k) with h | h <;> omega
  obtain ⟨u8, s8, c8, r8⟩ := step_subr (ret := ret e) core7.ctx pc7 (by decide) i6992 (by decide) (by decide)
  have core8 := core7.regE s8 c8 (good_pev1 A 6992) r8
  have v15 : u8.readReg64 (.gpr 15#5) = BitVec.ofNat 64
      (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) := by
    rw [r8.val, v14, k7 _ (by decide), r6.other _ (by decide), r5.other _ (by decide), v12]
    exact g_sub_ofN hss hsl
  have m8 : u8.mem = u.mem := by rw [r8.mem, m7, m6]
  -- 6996: X28 = cursor.next
  obtain ⟨u9, s9, c9, r9, g9⟩ := pe_curN he A core8.core (g_cur I.cur m8) r8.pc (by decide) i6996 rfl (by decide)
  have core9 := core8.regE s9 c9 g9 r9
  have m9 : u9.mem = u.mem := by rw [r9.mem, m8]
  have k9 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → j ≠ 15#5 → j ≠ 28#5 →
      u9.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h11 h12 h13 h14 h15 h28 => by
    rw [r9.other _ h28, r8.other _ h15, k7 _ h14, k6 _ h11 h12 h13 h14]
  -- 7000 to 7040: DE_CHILD and the call
  have htop : Ssz.Proofs.Reference.CallSite.DecodeChild.TopCall m a (nd m a).element
      ⟨stk.next, stk.next, Ssz.Layout.formNested⟩
      (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) stk := by
    have h := DecCall.elemNested r b stp F.part k1 k2 k3 F.hes F.hne count (by rw [hpp]; exact F.htab)
      (by rw [hpp]; exact F.hchk) k hkl stk (by rw [hpp]; exact I.walk)
    rw [hpp] at h
    exact h

  have L : Acc e m a u evs u9 (nPreEv e.base (T0 e).sp (S0 e.state) (pos m a) a.cursor count k) := by
    apply Acc.of_eq _ core9
    simp only [nPreEv, List.append_assoc, List.cons_append, List.nil_append, sp_T0]
  refine ⟨u9, L, r9.pc, r9.val, ?_, ?_, g_cur I.cur m9, k9, m9, htop⟩
  · rw [r9.other _ (by decide)]; exact v15
  · rw [k9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact I.x26

/-- Advance the offset-table index after a successful nested child. -/
theorem n_post_ok_trace (A : Adm e m a) {r b count k : Nat} {stp stk st' : DState}
    {u v g : State} {evs callEvs : List Event} (I : NIP e m a r b stp count k u evs stk)
    (hkl : k < count) (core : Core e m a g callEvs) (pc : g.pc = e.base + BitVec.ofNat 64 7040)
    (kept : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g.readReg64 (.gpr j) = v.readReg64 (.gpr j))
    (keepRegs : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → j ≠ 15#5 → j ≠ 28#5 →
      v.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (frame : ∀ p, Within (S0 e.state + 128#64) 64 p → g.mem.read8 p = v.mem.read8 p)
    (mem : v.mem = u.mem) (h0 : g.readReg64 (x 0) = 0#64) (cur : CurAt m a g st') (si : StoresIn m a st')
    (hk : Ssz.Proofs.Reference.CallSite.DecodeRel.nestedStep m (kid m a) (nd m a).element
      (pos m a) (scope m a) count stk k = .ok st') :
    let L := [pev e.base 7040 (T0 e).sp, pev e.base 7044 (T0 e).sp, pev e.base 7048 (T0 e).sp]
    ∃ w, Seg e.base e.sha (ret e) g w L ∧ NIP e m a r b stp count (k + 1) w (callEvs ++ L) st' := by
  have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 28#5 → g.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h1 h2 h3
    rw [kept j h1 h2]
    apply keepRegs j _ _ _ _ _ h3 <;> intro hj <;> subst hj <;> simp at h1
  obtain ⟨w1, q1, c1, j1⟩ := step_cbnz_next (ret := ret e) core.ctx pc (by decide) i7040 (by rw [e_rr]; exact h0)
  have a1 := (Acc.start core).jumpE q1 c1 (good_pev1 A 7040) j1
  obtain ⟨w2, q2, c2, r2⟩ := step_addi (ret := ret e) c1 j1.pc (by decide) i7044 rfl (by decide)
  have a2 := a1.regE q2 c2 (good_pev1 A 7044) r2
  obtain ⟨w3, q3, c3, j3⟩ := step_b (ret := ret e) (d := 6956) c2 r2.pc (by decide) i7048 (by decide)
  have a3 := a2.jumpE q3 c3 (good_pev1 A 7048) j3
  have m3 : w3.mem = g.mem := by rw [j3.mem, r2.mem, j1.mem]
  have k3 (j : BitVec 5) (hj : j ≠ 24#5) : w3.readReg64 (.gpr j) = g.readReg64 (.gpr j) := by
    rw [j3.regs, r2.other _ hj, j1.regs]
  have acc : Acc e m a g callEvs w3 [pev e.base 7040 (T0 e).sp, pev e.base 7044 (T0 e).sp, pev e.base 7048 (T0 e).sp] :=
    Acc.of_eq (by simp [sp_T0]) a3
  refine ⟨w3, acc.seg, ⟨acc.core, j3.pc, by omega, ?_, ?_, ?_, ?_, ?_, g_cur cur m3, si, ?_⟩⟩
  · rw [j3.regs, r2.val, j1.regs, kk _ (by decide) (by decide) (by decide), I.x24, show (1#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl, ofNat_add]
  · rw [k3 _ (by decide), kk _ (by decide) (by decide) (by decide)]; exact I.x25
  · rw [k3 _ (by decide), kk _ (by decide) (by decide) (by decide)]; exact I.x26
  · rw [k3 _ (by decide), kk _ (by decide) (by decide) (by decide)]; exact I.x27
  · rw [m3, read64_congr fun j hj => frame _ (by unfold Within; bv_omega), mem]; exact I.w168
  · rw [nest_succ, I.walk]; exact hk

/-- The nested child refused, so branch to the common error return. -/
theorem n_post_err_trace {u : State} {evs : List Event} (A : Adm e m a) (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 7040) {c : Nat} (h0 : (u.readReg64 (x 0)).toNat = c) (hc : c ≠ 0) :
    ∃ v, Seg e.base e.sha (ret e) u v [pev e.base 7040 (T0 e).sp] ∧
      Core e m a v (evs ++ [pev e.base 7040 (T0 e).sp]) ∧ v.pc = e.base + BitVec.ofNat 64 7212 ∧
      (v.readReg64 (x 0)).toNat = c := by
  obtain ⟨v, sg, ctx, j⟩ := step_cbnz_taken (ret := ret e) (d := 7212) core.ctx pc (by decide) i7040 (by decide)
    (by rw [e_rr]; intro hz; apply hc; rw [← h0]; show (u.readReg64 (.gpr 0#5)).toNat = 0; rw [hz]; rfl)
  exact ⟨v, sg, core.ext sg ctx (good_pev1 A 7040) (fun j' _ => j.regs j') (fun p _ => by rw [j.mem]),
    j.pc, by rw [x, j.regs]; exact h0⟩

/-- The loop has processed the offset table and can return the accepted value. -/
theorem n_exit_trace (A : Adm e m a) {r b : Nat} {stp : DState} {count : Nat}
    (F : NF m a r b stp count) {u : State} {evs : List Event} {stk : DState}
    (I : NIP e m a r b stp count count u evs stk) :
    let L := [pev e.base 6956 (T0 e).sp, pev e.base 6960 (T0 e).sp]
    ∃ v, Seg e.base e.sha (ret e) u v L ∧ At288 e m a v (evs ++ L) stk ∧
      decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
        decFinish (slotRef m a) (.ok stk) := by
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) I.core.ctx I.pc (by decide) i6956
  have a1 := (Acc.start I.core).flagE s1 c1 (good_pev1 A 6956) f1
  have cs1 : ConditionHolds .CS u1.pstate = true := by
    rw [f1.pstate, cs_iff', I.x24, I.x27]; exact decide_eq_true (le_refl _)
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 7052) c1 f1.pc (by decide) i6960 (by decide) cs1
  have a2 := a1.jumpE s2 c2 (good_pev1 A 6960) j2
  refine ⟨u2, a2.seg, ⟨a2.core, j2.pc, g_cur I.cur (by rw [j2.mem, f1.mem])⟩, ?_⟩
  rw [F.walk, pe_nested_eq F.part F.hes F.hne F.htab F.hchk, I.walk]

end

end Ssz.ARM64.ssz_decode_value.Pub
