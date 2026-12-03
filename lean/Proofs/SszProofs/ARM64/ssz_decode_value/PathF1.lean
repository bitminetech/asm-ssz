import SszProofs.ARM64.ssz_decode_value.PathF0

/-!
Group (f), label 40 head (2320 to 2356) and the state of pass 1 (label 41, 2360).

- `Cb m a = 2 ^ (72 × rank)`: the bound of a child's events (`stB_child`).
- `StoreOut e st`: no stored byte of `st` is on the stack; with it the stores survive the
  frame stores of the body (`cur_frame`).
- `fv m a k`: the record address of the first variable field among the first `k`, or 0
  (the word at `S0 + 176`).
- `J41`: the state at 2360 after `k` fields of pass 1.
- `head40 : J41 → J40`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At TypeField)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The bound of a child's events. -/
abbrev Cb (m : Bytes) (a : Args) : Nat := 2 ^ (72 * rank m a)

/-- No stored byte of `st` is on the stack or in the cursor. -/
def StoreOut (e : Env) (a : Args) (st : DState) : Prop :=
  ∀ p x, lastStore st.writes p = some x →
    ¬Contract.stack e (BitVec.ofNat 64 p) ∧ ¬Ssz.Layout.Within a.cursor 16 (BitVec.ofNat 64 p)

/-- The record address of the first variable field among the first `k`, or 0. -/
def fv (m : Bytes) (a : Args) : Nat → Nat
  | 0 => 0
  | k + 1 => if fv m a k = 0 ∧ fieldVariable ((fsl m a).getD k default) = true then fa m a k else fv m a k

/-- 2360 (label 41), after `k` fields of pass 1 from `stf`, in state `st`. -/
def J41 (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ u evs v stf k st, Core e m a u evs → evs.length ≤ 128 + k * (Cb m a + 64) →
    u.pc = e.base + BitVec.ofNat 64 2360 →
    FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf → k ≤ (nd m a).length →
    decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take k) stf = .ok st →
    st.pos = stf.pos + (((fsl m a).take k).map (Ssz.Proofs.Reference.EncodeComposes.fw (D m a))).sum →
    st.pos ≤ endAddr m a →
    u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v →
    u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) →
    u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a k) →
    u.mem.read64 (S0 e.state + 184#64) = BitVec.ofNat 64 (fa m a (nd m a).length) →
    u.mem.read64 (S0 e.state + 168#64) = BitVec.ofNat 64 stf.pos →
    u.mem.read64 (S0 e.state + 176#64) = BitVec.ofNat 64 (fv m a k) →
    CurAt m a u st → StoreOut e a st → Done e m a stB

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

/-- A store to the frame leaves every byte off the stack. -/
theorem frame_out (A : Adm e m a) {t u : State} {c : Nat} {x : BitVec 64} (hc : c + 8 ≤ 192)
    (hm : u.mem = t.mem.write64 (S0 e.state + BitVec.ofNat 64 c) x) :
    ∀ p, ¬Contract.stack e p → u.mem.read8 p = t.mem.read8 p := fun p hp => by
  rw [hm, read8_write64_out _ _ _ _ (fun hw => hp (within_frame A hc hw))]

/-- `CurAt` over a stretch that keeps every byte off the stack. -/
theorem cur_frame (he : entry m a) (A : Adm e m a) {t u : State} {st : DState}
    (hm : ∀ p, ¬Contract.stack e p → u.mem.read8 p = t.mem.read8 p) (so : StoreOut e a st) (cur : CurAt m a t st) :
    CurAt m a u st := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have cb : ∀ i, i < 16 → u.mem.read8 (Ssz.Layout.addr (a.cursor + i)) = t.mem.read8 (Ssz.Layout.addr (a.cursor + i)) :=
    fun i hi => hm _ (cur_not_stack A (by
      unfold Ssz.Layout.Within Ssz.Layout.addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  refine ⟨?_, ?_, fun hw => ?_⟩
  · rw [← cur.pos]; exact u64At_congr fun i hi => cb i (by omega)
  · rw [← cur.next]; exact u64At_congr fun i hi => by rw [Nat.add_assoc]; exact cb (8 + i) (by omega)
  · intro p x hl
    rw [← cur.stores hw p x hl]
    simp only [Ssz.Layout.byteAt, Ssz.Layout.addr]
    rw [hm _ (so p x hl).1]

theorem fa_shift (k j : Nat) : BitVec.ofNat 64 (fa m a k) + (BitVec.ofNat 64 j <<< 5) = BitVec.ofNat 64 (fa m a (k + j)) := by
  unfold fa Ssz.Layout.Descriptor.fieldAddr
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul, Ssz.Layout.fieldStride]
  omega

theorem fa_base : BitVec.ofNat 64 (a.desc + (D m a).fieldsOffset) + (BitVec.ofNat 64 (nd m a).element <<< 5) =
    BitVec.ofNat 64 (fa m a 0) := by
  unfold fa Ssz.Layout.Descriptor.fieldAddr
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  apply BitVec.eq_of_toNat_eq
  have hb : (D m a).base = a.desc := rfl
  simp [BitVec.toNat_add, BitVec.toNat_mul, Ssz.Layout.fieldStride, hb]
  omega

theorem nd_eq (he : entry m a) : nd m a = Ssz.Layout.nodeAt m a.node := by
  rw [nd, (node_of he).2.2]

theorem nil_out (st : DState) (h : st.writes = []) : StoreOut e a st := by
  intro p x hl; rw [h] at hl; cases hl

/-- Label 40 head: 2320 to 2356. -/
theorem head40 (he : entry m a) (A : Adm e m a) (j41 : J41 stB e m a) : J40 stB e m a := by
  intro u evs v stf core hl pc hF r22 r24 r25 cur
  have nst : stf.writes = [] := by
    obtain ⟨_, _, h⟩ := hF
    rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have so : StoreOut e a stf := nil_out stf nst
  have al : (T0 e).sp.toNat % 16 = 0 := al_T0 A
  obtain ⟨okE, vE, gE⟩ := node_word he A (c := 16) (by omega) 2320
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret e) core.ctx pc (by decide) i2320 rfl (by decide) core.x20 okE
  obtain ⟨okF, vF, gF⟩ := fields_T0 he A 2324
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret e) c1 r1.pc (by decide) i2324 rfl (by decide)
    (by rw [r1.other _ (by decide)]; exact core.x19) okF
  obtain ⟨u3, s3, c3, r3⟩ := step_addl (ret := ret e) c2 r2.pc (by decide) i2328 (by decide) rfl (by decide)
  have v26 : u3.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (fa m a 0) := by
    rw [r3.val, r2.val, vF, r2.other _ (by decide), r1.val, vE, ← fa_base, nd_eq he]; rfl
  obtain ⟨okL, vL, gL⟩ := node_word he A (c := 8) (by omega) 2332
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret e) c3 r3.pc (by decide) i2332 rfl (by decide)
    (by rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide)]; exact core.x20) okL
  obtain ⟨u5, s5, c5, r5⟩ := step_addl (ret := ret e) c4 r4.pc (by decide) i2336 (by decide) rfl (by decide)
  have v10 : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (fa m a (nd m a).length) := by
    rw [r5.val, r4.other _ (by decide), v26, r4.val, vL, nd_eq he, fa_shift, Nat.zero_add]; rfl
  have sp5 : u5.sp = S0 e.state := by rw [c5.sp, sp_T0]
  obtain ⟨u6, s6, c6, pc6, m6, g6, sp6⟩ := step_str_sp (ret := ret e) c5 r5.pc (by decide) i2340
    (by rw [c5.sp]; exact al) (by rw [sp5]; exact loc_wr A c5 (c := 184) (by omega))
    (by rw [sp5]; exact loc_ws A (by omega) (by omega))
  rw [sp5, v10] at m6
  rw [sp5] at s6
  have x21 : u6.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := by
    rw [g6, r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), r2.other _ (by decide),
      r1.other _ (by decide)]; exact core.x21
  have ho6 : ∀ p, ¬Contract.stack e p → u6.mem.read8 p = u.mem.read8 p := fun p hp => by
    rw [frame_out A (c := 184) (by omega) m6 p hp, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  have cur6 := cur_frame he A ho6 so cur
  obtain ⟨u7, s7, c7, r7⟩ := step_ldr (ret := ret e) c6 pc6 (by decide) i2344 rfl (by decide)
    (by rw [x21]; exact cur_rd he A c6)
  rw [x21] at s7 r7
  have v12 : u7.readReg64 (.gpr 12#5) = BitVec.ofNat 64 stf.pos := by rw [r7.val]; exact cur_pos_val cur6
  have sp7 : u7.sp = S0 e.state := by rw [c7.sp, sp_T0]
  obtain ⟨u8, s8, c8, pc8, m8, g8, sp8⟩ := step_str_sp (ret := ret e) c7 r7.pc (by decide) i2348
    (by rw [c7.sp]; exact al) (by rw [sp7]; exact loc_wr A c7 (c := 168) (by omega))
    (by rw [sp7]; exact loc_ws A (by omega) (by omega))
  rw [sp7, v12] at m8
  rw [sp7] at s8
  have sp8' : u8.sp = S0 e.state := by rw [c8.sp, sp_T0]
  obtain ⟨u9, s9, c9, pc9, m9, g9, sp9⟩ := step_str_sp (ret := ret e) c8 pc8 (by decide) i2352
    (by rw [c8.sp]; exact al) (by rw [sp8']; exact loc_wr A c8 (c := 176) (by omega))
    (by rw [sp8']; exact loc_ws A (by omega) (by omega))
  rw [sp8'] at m9 s9
  obtain ⟨u10, s10, c10, r10⟩ := step_mov (ret := ret e) c9 pc9 (by decide) i2356 rfl (by decide)
  have k10 : ∀ j, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 26#5 → j ≠ 27#5 → j ≠ 28#5 →
      u10.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h10 h11 h12 h26 h27 h28 => by
    rw [r10.other _ h28, g9, g8, r7.other _ h12, g6, r5.other _ h10, r4.other _ h27, r3.other _ h26,
      r2.other _ h11, r1.other _ h10]
  have m10 : u10.mem = (((u5.mem.write64 (S0 e.state + 184#64) (BitVec.ofNat 64 (fa m a (nd m a).length))).write64
      (S0 e.state + 168#64) (BitVec.ofNat 64 stf.pos)).write64 (S0 e.state + 176#64) (u8.readReg64 .xzr)) := by
    rw [r10.mem, m9, m8, r7.mem, m6]
  have ho10 : ∀ p, ¬Contract.stack e p → u10.mem.read8 p = u.mem.read8 p := fun p hp => by
    rw [r10.mem, frame_out A (c := 176) (by omega) m9 p hp, frame_out A (c := 168) (by omega) m8 p hp, r7.mem, ho6 p hp]
  have fr : ∀ p, Within (S0 e.state + 128#64) 32 p → u10.mem.read8 p = u.mem.read8 p := by
    intro p hp
    have hs : ¬Within (S0 e.state + BitVec.ofNat 64 160) 32 p := by unfold Within at hp ⊢; bv_omega
    have n : ∀ c, 160 ≤ c → c + 8 ≤ 192 → ¬Within (S0 e.state + BitVec.ofNat 64 c) 8 p := fun c h1 h2 hw =>
      hs (by unfold Within at hw ⊢; bv_omega)
    rw [m10, read8_write64_out _ _ _ _ (n 176 (by omega) (by omega)), read8_write64_out _ _ _ _ (n 168 (by omega) (by omega)),
      read8_write64_out _ _ _ _ (n 184 (by omega) (by omega)), r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  have g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      ([aev e.base 2320 (T0 e).sp false (BitVec.ofNat 64 a.node + BitVec.ofNat 64 16)] ++
       ([aev e.base 2324 (T0 e).sp false (BitVec.ofNat 64 a.ctx + 8#64)] ++ ([pev e.base 2328 (T0 e).sp] ++
       ([aev e.base 2332 (T0 e).sp false (BitVec.ofNat 64 a.node + BitVec.ofNat 64 8)] ++ ([pev e.base 2336 (T0 e).sp] ++
       ([aev e.base 2340 (T0 e).sp true (S0 e.state + 184#64)] ++
       ([aev e.base 2344 (T0 e).sp false (BitVec.ofNat 64 a.cursor + 0#64)] ++
       ([aev e.base 2348 (T0 e).sp true (S0 e.state + 168#64)] ++
       ([aev e.base 2352 (T0 e).sp true (S0 e.state + 176#64)] ++ [pev e.base 2356 (T0 e).sp]))))))))) :=
    gE.append (gF.append ((good_pev1 A 2328).append (gL.append ((good_pev1 A 2336).append
      ((good_loc A (c := 184) (by omega) 2340 true).append ((good_cur he A (c := 0) (by omega) 2344 false).append
      ((good_loc A (c := 168) (by omega) 2348 true).append ((good_loc A (c := 176) (by omega) 2352 true).append
      (good_pev1 A 2356)))))))))
  have core10 := core.ext (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans
    (s9.trans s10))))))))) c10 g
    (fun j hj => k10 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)) fr
  have n176_184 : Sep8 (S0 e.state + 176#64) (S0 e.state + 184#64) := by unfold Sep8; constructor <;> bv_omega
  have n168_184 : Sep8 (S0 e.state + 168#64) (S0 e.state + 184#64) := by unfold Sep8; constructor <;> bv_omega
  have n176_168 : Sep8 (S0 e.state + 176#64) (S0 e.state + 168#64) := by unfold Sep8; constructor <;> bv_omega
  have x22' : u10.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v := by
    rw [k10 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r22
  have x25' : u10.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a) := by
    rw [k10 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r25
  have p0 : decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take 0) stf = .ok stf := by
    simp [decFixedPass]; try rfl
  refine j41 u10 _ v stf 0 stf core10 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    r10.pc hF (Nat.zero_le _) p0 (by simp) ?_ x22' x25'
    (by rw [r10.val, g9, g8, r7.other _ (by decide), g6, r5.other _ (by decide), r4.other _ (by decide), v26]) ?_ ?_ ?_ (cur_frame he A ho10 so cur) so
  · obtain ⟨_, _, h⟩ := hF
    rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact he.2.2.2.2.2.2.1
  · rw [m10, read64_write64_sep _ _ _ _ n176_184, read64_write64_sep _ _ _ _ n168_184, read64_write64_same]
  · rw [m10, read64_write64_sep _ _ _ _ n176_168, read64_write64_same]
  · rw [m10, read64_write64_same]; rfl

end

end Ssz.ARM64.ssz_decode_value
