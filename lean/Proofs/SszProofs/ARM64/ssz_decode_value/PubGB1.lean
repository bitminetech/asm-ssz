import SszProofs.ARM64.ssz_decode_value.PathG2
import SszProofs.ARM64.ssz_decode_value.PubGB0

/-!
Public trace, group G, one run: label 288 (7052 to 7084) to label 289 with the events written out.

- `g288Ev`: the events of the segment from 7052 to 7088 (they depend on the load base, the entry
  stack pointer, the frame base, the `ctx` address, the cursor, `slot.p`, whether the slot is
  nested and whether the call writes).
- `g288St`: the walk state at 289 (the size store of a nested value in write mode).
- `g288_run`: from `Core` at 7052 with an accepted step, a segment with exactly these events to
  a `DoneOkN` state.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At ctxWrite u64Bytes byteAt)
open Ssz.Reference (DState decStep decFinish)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The events of label 288 (7052) to 7088. -/
def g288Ev (base sp0 S : BitVec 64) (ctx cursor p : Nat) (nested w : Bool) : List Event :=
  aev base 7052 sp0 false (S + 0x98#64) :: pev base 7056 sp0 :: pev base 7060 sp0 ::
    (if nested then
      aev base 7064 sp0 false (BitVec.ofNat 64 ctx + 16#64) :: pev base 7068 sp0 ::
        (if w then
          [aev base 7072 sp0 false (S + 0x90#64), aev base 7076 sp0 false (BitVec.ofNat 64 cursor + BitVec.ofNat 64 8),
            pev base 7080 sp0, aev base 7084 sp0 true (BitVec.ofNat 64 p + 0#64)]
        else [])
    else [])

/-- The walk state at 289. -/
def g288St (m : Bytes) (a : Args) (st : DState) : DState :=
  if (slotRef m a).form = Ssz.Layout.formNested then
    st.store ((slotRef m a).p, u64Bytes (st.next - (slotRef m a).p)) else st

section
variable {e : Env} {m : Bytes} {a : Args}

theorem g_done_n {v : State} {evs : List Event} {st : DState}
    (core : Core e m a v evs) (pc : v.pc = e.base + BitVec.ofNat 64 7088)
    (hw : wv m a = .ok st) (cur : CurAt m a v st) : DoneOkN e m a v evs st :=
  ⟨core.seg, core.ctx, pc, core.good, hw, cur.pos, cur.next, cur.stores⟩

/-- Write mode, a nested value: 7072 to 7084, the size store, then 7088. -/
theorem g_write_n (sf : SizeFacts) (he : entry m a) (A : Adm e m a)
    (hw : writes m a = true) (hn : (slotRef m a).form = Ssz.Layout.formNested)
    {u v : State} {evs' : List Event} {st : DState}
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st))
    (hwk : wv m a = .ok (if (slotRef m a).form = Ssz.Layout.formNested then
      st.store ((slotRef m a).p, u64Bytes (st.next - (slotRef m a).p)) else st))
    (cur : CurAt m a u st) (core : Core e m a v evs')
    (pc : v.pc = e.base + BitVec.ofNat 64 7072) (hm : v.mem = u.mem) :
    ∃ w, Seg e.base e.sha (ret e) v w
        [aev e.base 7072 (T0 e).sp false (S0 e.state + 0x90#64),
          aev e.base 7076 (T0 e).sp false (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 8),
          pev e.base 7080 (T0 e).sp, aev e.base 7084 (T0 e).sp true (BitVec.ofNat 64 (slotRef m a).p + 0#64)] ∧
      DoneOkN e m a w (evs' ++
        [aev e.base 7072 (T0 e).sp false (S0 e.state + 0x90#64),
          aev e.base 7076 (T0 e).sp false (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 8),
          pev e.base 7080 (T0 e).sp, aev e.base 7084 (T0 e).sp true (BitVec.ofNat 64 (slotRef m a).p + 0#64)])
        (st.store ((slotRef m a).p, u64Bytes (st.next - (slotRef m a).p))) := by
  obtain ⟨hp8, hn64, hreg, hfit⟩ := sf m a st he hw hn hstep
  rw [if_pos hn] at hwk
  generalize hP : (slotRef m a).p = p at hp8 hreg hwk core ⊢
  have usp : v.sp = S0 e.state := by rw [core.ctx.sp, sp_T0]
  obtain ⟨s1N, s2N, s3N⟩ := s0_nat A
  have al : v.sp.toNat % 16 = 0 := by rw [usp]; exact s3N
  have hp64 : p + 8 ≤ 2 ^ 64 := by omega
  -- 7072: p
  obtain ⟨u6, q6, c6, r6⟩ := step_ldr_sp (ret := ret e) core.ctx pc (by decide) i7072 (by decide) (by decide) al
    (by rw [usp]; exact canRead_range _ _ 192 144 8 (by omega) (fun k hk => frame_rd_u A core.ctx hk))
  have x11 : u6.readReg64 (.gpr 11#5) = BitVec.ofNat 64 p := by
    rw [r6.val, usp, ← hP]; exact core.slotP
  have g6 : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [aev e.base 7072 (T0 e).sp false (v.sp + 0x90#64)] := by
    rw [usp]; exact g_fr A (c := 144) (by omega) 7072 false
  have core6 := core.ext q6 c6 g6 (fun j hj => r6.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r6.mem])
  -- 7076: next
  have x21 : u6.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := core6.x21
  have hcf : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have crd : ∀ k, k < 16 → u6.mem.canRead (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k) 1 = true := fun k hk => by
    have := (c6.keep _).1 (cur_rd_T0 he A hk); rwa [BitVec.add_zero] at this
  obtain ⟨u7, q7, c7, r7⟩ := step_ldr (ret := ret e) c6 r6.pc (by decide) i7076 (by decide) (by decide)
    (by rw [x21]; exact canRead_range _ _ 16 8 8 (by omega) crd)
  have nx : u6.mem.read64 (BitVec.ofNat 64 a.cursor + 0x8#64) = BitVec.ofNat 64 st.next := by
    rw [r6.mem, hm]
    have h := cur.next
    rw [u64At_read64 _ u.mem (fun _ => rfl)] at h
    rw [show BitVec.ofNat 64 a.cursor + 0x8#64 = BitVec.ofNat 64 (a.cursor + 8) from (ofNat_add _ _)]
    apply BitVec.eq_of_toNat_eq
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have x12 : u7.readReg64 (.gpr 12#5) = BitVec.ofNat 64 st.next := by rw [r7.val, x21, nx]
  rw [x21] at q7
  have core7 := core6.ext q7 c7 (good_cur he A (c := 8) (by omega) 7076 false)
    (fun j hj => r7.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r7.mem])
  -- 7080: next - p
  obtain ⟨u8, q8, c8, r8⟩ := step_subr (ret := ret e) c7 r7.pc (by decide) i7080 (by decide) (by decide)
  have x12' : u8.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.next - p) := by
    rw [r8.val, x12, r7.other _ (by decide), x11, g_sub_ofN (by omega) hn64]
  have x11' : u8.readReg64 (.gpr 11#5) = BitVec.ofNat 64 p := by
    rw [r8.other _ (by decide), r7.other _ (by decide), x11]
  have core8 := core7.ext q8 c8 (good_pev1 A 7080)
    (fun j hj => r8.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r8.mem])
  -- 7084: the size store
  have vr := fun k (hk : k < 8) => g_vr he A hw (hreg k hk)
  have cw : ∀ k, k < 8 → u8.mem.canWrite (BitVec.ofNat 64 p + BitVec.ofNat 64 k) 1 = true := fun k hk => by
    rw [(c8.keep _).2, ofNat_add]; exact (vr k hk).2.2.1
  have inW : ∀ q, Within (BitVec.ofNat 64 p + 0#64) 8 q → ∃ k, k < 8 ∧ q = BitVec.ofNat 64 (p + k) :=
    fun q hq => g_within8 hp64 hq
  obtain ⟨u9, q9, c9, pc9, m9, k9, _⟩ := step_str (ret := ret e) c8 r8.pc (by decide) i7084
    (by rw [x11']; exact canWrite_range _ _ 8 0 8 (by omega) cw)
    (fun q hq => by
      rw [x11'] at hq
      obtain ⟨k, hk, rfl⟩ := inW q hq
      exact (vr k hk).2.1)
  rw [x11', x12'] at m9
  rw [x11'] at q9
  have out : ∀ q, (¬Contract.stack e q → False) → ¬Within (BitVec.ofNat 64 p + 0#64) 8 q := by
    intro q hs hq
    obtain ⟨k, hk, rfl⟩ := inW q hq
    exact hs (vr k hk).2.2.2.1
  have core9 := core8.ext q9 c9 (g_wrp A hw hp64 hreg 7084) (fun j _ => k9 j)
    (fun q hq => by
      rw [m9]
      apply read8_write64_out
      apply out q
      intro hs
      apply hs
      apply in_frame A
      unfold Within at hq
      bv_omega)
  have curb : ∀ i, i < 16 → ¬Within (BitVec.ofNat 64 p + 0#64) 8 (Ssz.Layout.addr (a.cursor + i)) := by
    intro i hi hq
    obtain ⟨k, hk, he'⟩ := inW _ hq
    apply (vr k hk).2.2.2.2
    rw [← he']
    unfold Ssz.Layout.Within Ssz.Layout.addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have dn : DoneOkN e m a u9 (evs' ++ [aev e.base 7072 (T0 e).sp false (v.sp + 0x90#64)] ++
      [aev e.base 7076 (T0 e).sp false (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 8)] ++ [pev e.base 7080 (T0 e).sp] ++
      [aev e.base 7084 (T0 e).sp true (BitVec.ofNat 64 p + 0#64)]) (st.store (p, u64Bytes (st.next - p))) := by
    refine g_done_n core9 pc9 hwk
      ⟨?_, ?_, fun _ => ?_⟩
    · show u64At (fun q => u9.mem.read8 q) a.cursor = st.pos
      rw [← cur.pos]
      apply Ssz.ARM64.Contract.u64At_congr
      intro i hi
      rw [m9, read8_write64_out _ _ _ _ (curb i (by omega)), r8.mem, r7.mem, r6.mem, hm]
    · show u64At (fun q => u9.mem.read8 q) (a.cursor + 8) = st.next % 2 ^ 64
      rw [← cur.next]
      apply Ssz.ARM64.Contract.u64At_congr
      intro i hi
      have := curb (8 + i) (by omega)
      rw [show a.cursor + 8 + i = a.cursor + (8 + i) by omega]
      rw [m9, read8_write64_out _ _ _ _ this, r8.mem, r7.mem, r6.mem, hm]
    · rw [m9, r8.mem, r7.mem, r6.mem, hm]
      exact g_size_stores hp8 hn64 hfit (cur.stores hw)
  have sg : Seg e.base e.sha (ret e) v u9
      ([aev e.base 7072 (T0 e).sp false (v.sp + 0x90#64)] ++
      [aev e.base 7076 (T0 e).sp false (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 8)] ++ [pev e.base 7080 (T0 e).sp] ++
      [aev e.base 7084 (T0 e).sp true (BitVec.ofNat 64 p + 0#64)]) := ((q6.trans q7).trans q8).trans q9
  rw [usp] at dn sg
  exact ⟨u9, by simpa only [List.cons_append, List.nil_append] using sg,
    by simpa only [List.append_assoc, List.cons_append, List.nil_append] using dn⟩

/-- Label 288 for one run. -/
theorem g288_run (he : entry m a) (A : Adm e m a) {u : State} {evs : List Event} {st : DState}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 7052)
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st))
    (cur : CurAt m a u st) :
    ∃ v, Seg e.base e.sha (ret e) u v (g288Ev e.base (T0 e).sp (S0 e.state) a.ctx a.cursor (slotRef m a).p
        (decide ((slotRef m a).form = Ssz.Layout.formNested)) (writes m a)) ∧
      DoneOkN e m a v (evs ++ g288Ev e.base (T0 e).sp (S0 e.state) a.ctx a.cursor (slotRef m a).p
        (decide ((slotRef m a).form = Ssz.Layout.formNested)) (writes m a)) (g288St m a st) := by
  have usp : u.sp = S0 e.state := by rw [core.ctx.sp, sp_T0]
  obtain ⟨s1N, s2N, s3N⟩ := s0_nat A
  have al : u.sp.toNat % 16 = 0 := by rw [usp]; exact s3N
  have hwk := g_walk hstep
  have flt : (slotRef m a).form < 2 ^ 64 := u64_lt m _
  -- 7052: the slot form
  obtain ⟨u1, q1, c1, r1⟩ := step_ldr_sp (ret := ret e) core.ctx pc (by decide) i7052 (by decide) (by decide) al
    (by rw [usp]; exact canRead_range _ _ 192 152 8 (by omega) (fun k hk => frame_rd_u A core.ctx hk))
  have f9 : u1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form := by
    rw [r1.val, usp]; exact core.slotForm
  have g1 : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [aev e.base 7052 (T0 e).sp false (u.sp + 0x98#64)] := by
    rw [usp]; exact g_fr A (c := 152) (by omega) 7052 false
  -- 7056: cmp form, 1
  obtain ⟨u2, q2, c2, f2⟩ := step_cmpi (ret := ret e) c1 r1.pc (by decide) i7056
  have k2 : ∀ j, j ≠ 9#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [f2.regs, r1.other _ hj]
  have m2 : u2.mem = u.mem := by rw [f2.mem, r1.mem]
  have core2 := core.ext (q1.trans q2) c2 (g1.append (good_pev1 A 7056))
    (fun j hj => k2 j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [m2])
  have sg2 : Seg e.base e.sha (ret e) u u2 ([aev e.base 7052 (T0 e).sp false (u.sp + 0x98#64)] ++
      [pev e.base 7056 (T0 e).sp]) := q1.trans q2
  by_cases hn : (slotRef m a).form = Ssz.Layout.formNested
  · obtain ⟨u3, q3, c3, j3⟩ := step_bcond_next (ret := ret e) c2 f2.pc (by decide) i7060
      (by rw [f2.pstate, ne_iff', f9, hn]; decide)
    have core3 := core2.ext q3 c3 (good_pev1 A 7060) (fun j _ => j3.regs j) (fun p _ => by rw [j3.mem])
    -- 7064: ctx.write
    obtain ⟨ok, v, h01, gw⟩ := g_ctxw he A c3
    have x19 : u3.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx := core3.x19
    obtain ⟨u4, q4, c4, r4⟩ := step_ld (ret := ret e) c3 j3.pc (by decide) i7064 (by decide) (by decide) x19 ok
    have core4 := core3.ext q4 c4 gw (fun j hj => r4.other j (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r4.mem])
    have x10 : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (ctxWrite m a.ctx) := by rw [r4.val, v]
    have sg4 : Seg e.base e.sha (ret e) u u4 ([aev e.base 7052 (T0 e).sp false (u.sp + 0x98#64)] ++
        [pev e.base 7056 (T0 e).sp] ++ [pev e.base 7060 (T0 e).sp] ++
        [aev e.base 7064 (T0 e).sp false (BitVec.ofNat 64 a.ctx + 16#64)]) :=
      ((q1.trans q2).trans q3).trans q4
    by_cases hw : writes m a = true
    · have hw1 : ctxWrite m a.ctx = 1 := (g_wr_iff he).mp hw
      obtain ⟨u5, q5, c5, j5⟩ := step_cbz_next (ret := ret e) c4 r4.pc (by decide) i7068
        (by rw [x10, hw1]; decide)
      have core5 := core4.ext q5 c5 (good_pev1 A 7068) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
      obtain ⟨w, sgw, dnw⟩ := g_write_n size_facts he A hw hn hstep hwk cur core5 j5.pc
        (by rw [j5.mem, r4.mem, j3.mem, m2])
      have sg5 := sg4.trans q5
      refine ⟨w, ?_, ?_⟩
      · have := sg5.trans sgw
        rw [usp] at this
        simpa only [g288Ev, hn, hw, decide_true, if_true, List.append_assoc, List.cons_append,
          List.nil_append] using this
      · simpa only [g288Ev, g288St, hn, hw, decide_true, if_true, List.append_assoc, List.cons_append,
          List.nil_append, usp] using dnw
    · have hw0 : ctxWrite m a.ctx = 0 := by
        rcases h01 with h | h
        · exact h
        · exact absurd ((g_wr_iff he).mpr h) hw
      obtain ⟨u5, q5, c5, j5⟩ := step_cbz_taken (ret := ret e) (d := 7088) c4 r4.pc (by decide) i7068 (by decide)
        (by rw [x10, hw0])
      have core5 := core4.ext q5 c5 (good_pev1 A 7068) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
      rw [if_pos hn] at hwk
      have dn := g_done_n core5 j5.pc hwk
        ⟨by rw [j5.mem, r4.mem, j3.mem, m2]; exact cur.pos, by rw [j5.mem, r4.mem, j3.mem, m2]; exact cur.next,
          fun h => absurd h hw⟩
      have sg5 := sg4.trans q5
      rw [usp] at dn sg5
      refine ⟨u5, ?_, ?_⟩
      · have hh : ¬ writes m a = true := hw
        simpa only [sp_T0, Bool.false_eq_true, if_false, g288Ev, hn, hh, decide_true, if_true, Bool.not_eq_true, List.append_assoc, List.cons_append,
          List.nil_append] using sg5
      · have hh : ¬ writes m a = true := hw
        simpa only [sp_T0, Bool.false_eq_true, if_false, g288Ev, g288St, hn, hh, decide_true, if_true, Bool.not_eq_true, List.append_assoc,
          List.cons_append, List.nil_append] using dn
  · obtain ⟨u3, q3, c3, j3⟩ := step_bcond_taken (ret := ret e) (d := 7088) c2 f2.pc (by decide) i7060 (by decide)
      (by rw [f2.pstate, ne_iff', f9]
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro h
          exact hn ((ofNat_eq_iff flt (by decide)).mp h))
    have core3 := core2.ext q3 c3 (good_pev1 A 7060) (fun j _ => j3.regs j) (fun p _ => by rw [j3.mem])
    rw [if_neg hn] at hwk
    have dn := g_done_n core3 j3.pc hwk (g_cur cur (by rw [j3.mem, m2]))
    have sg3 := sg2.trans q3
    rw [usp] at dn sg3
    refine ⟨u3, ?_, ?_⟩
    · simpa only [sp_T0, Bool.false_eq_true, if_false, g288Ev, hn, decide_false, if_false, List.append_assoc, List.cons_append, List.nil_append] using sg3
    · simpa only [sp_T0, Bool.false_eq_true, if_false, g288Ev, g288St, hn, decide_false, if_false, List.append_assoc, List.cons_append,
        List.nil_append] using dn

end

end Ssz.ARM64.ssz_decode_value.Pub
