import SszProofs.ARM64.ssz_decode_value.PubGF0

/-!
Public trace, group F, one run: label 40 head (7276 to 7312) with its events written out, and the
pair statements of the pass 1 loop (`P41`, `J41P`).

- `ev40`: the events of 7276 to 6064.
- `head40S`: from `Core` at 7276 to the state at 7316 with `k = 0` (`PS`), a segment with the events `ev40`.
- `P41`: the facts of both runs at 7316 after `k` fields; `J41P`: the label statement for two runs.
- `head40P : J41P → J40P`.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub.PF

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At TypeField)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass decStep decFinish)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The events of 7276 to 6064. -/
def ev40 (base sp S : BitVec 64) (node ctx cursor : Nat) : List Event :=
  [aev base 7276 sp false (BitVec.ofNat 64 node + BitVec.ofNat 64 16)] ++
   ([aev base 7280 sp false (BitVec.ofNat 64 ctx + 8#64)] ++ ([pev base 7284 sp] ++
   ([aev base 7288 sp false (BitVec.ofNat 64 node + BitVec.ofNat 64 8)] ++ ([pev base 7292 sp] ++
   ([aev base 7296 sp true (S + 184#64)] ++
   ([aev base 7300 sp false (BitVec.ofNat 64 cursor + 0#64)] ++
   ([aev base 7304 sp true (S + 168#64)] ++
   ([aev base 7308 sp true (S + 176#64)] ++ [pev base 7312 sp]))))))))

section
variable {e : Env} {m : Bytes} {a : Args}

/-- Label 40 head: 7276 to 6064. -/
theorem head40S (he : entry m a) (A : Adm e m a) {u : State} {evs : List Event} {v : Nat} {stf : DState}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 7276)
    (hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf)
    (r22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v)
    (r24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind)
    (r25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a))
    (cur : CurAt m a u stf) :
    ∃ w, Acc e m a u evs w (ev40 e.base (T0 e).sp (S0 e.state) a.node a.ctx a.cursor) ∧
      w.pc = e.base + BitVec.ofNat 64 7316 ∧ PS e m a v stf 0 stf w := by
  have nst : stf.writes = [] := by
    obtain ⟨_, _, h⟩ := hF
    rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have so : StoresIn m a stf := nil_in stf nst
  have al : (T0 e).sp.toNat % 16 = 0 := al_T0 A
  obtain ⟨okE, vE, gE⟩ := node_word he A (c := 16) (by omega) 7276
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret e) core.ctx pc (by decide) i7276 rfl (by decide) core.x20 okE
  obtain ⟨okF, vF, gF⟩ := fields_T0 he A 7280
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret e) c1 r1.pc (by decide) i7280 rfl (by decide)
    (by rw [r1.other _ (by decide)]; exact core.x19) okF
  obtain ⟨u3, s3, c3, r3⟩ := step_addl (ret := ret e) c2 r2.pc (by decide) i7284 (by decide) rfl (by decide)
  have v26 : u3.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (fa m a 0) := by
    rw [r3.val, r2.val, vF, r2.other _ (by decide), r1.val, vE, ← fa_base, nd_eq he]; rfl
  obtain ⟨okL, vL, gL⟩ := node_word he A (c := 8) (by omega) 7288
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret e) c3 r3.pc (by decide) i7288 rfl (by decide)
    (by rw [r3.other _ (by decide), r2.other _ (by decide), r1.other _ (by decide)]; exact core.x20) okL
  obtain ⟨u5, s5, c5, r5⟩ := step_addl (ret := ret e) c4 r4.pc (by decide) i7292 (by decide) rfl (by decide)
  have v10 : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (fa m a (nd m a).length) := by
    rw [r5.val, r4.other _ (by decide), v26, r4.val, vL, nd_eq he, fa_shift, Nat.zero_add]; rfl
  have sp5 : u5.sp = S0 e.state := by rw [c5.sp, sp_T0]
  obtain ⟨u6, s6, c6, pc6, m6, g6, sp6⟩ := step_str_sp (ret := ret e) c5 r5.pc (by decide) i7296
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
  obtain ⟨u7, s7, c7, r7⟩ := step_ldr (ret := ret e) c6 pc6 (by decide) i7300 rfl (by decide)
    (by rw [x21]; exact cur_rd he A c6)
  rw [x21] at s7 r7
  have v12 : u7.readReg64 (.gpr 12#5) = BitVec.ofNat 64 stf.pos := by rw [r7.val]; exact cur_pos_val cur6
  have sp7 : u7.sp = S0 e.state := by rw [c7.sp, sp_T0]
  obtain ⟨u8, s8, c8, pc8, m8, g8, sp8⟩ := step_str_sp (ret := ret e) c7 r7.pc (by decide) i7304
    (by rw [c7.sp]; exact al) (by rw [sp7]; exact loc_wr A c7 (c := 168) (by omega))
    (by rw [sp7]; exact loc_ws A (by omega) (by omega))
  rw [sp7, v12] at m8
  rw [sp7] at s8
  have sp8' : u8.sp = S0 e.state := by rw [c8.sp, sp_T0]
  obtain ⟨u9, s9, c9, pc9, m9, g9, sp9⟩ := step_str_sp (ret := ret e) c8 pc8 (by decide) i7308
    (by rw [c8.sp]; exact al) (by rw [sp8']; exact loc_wr A c8 (c := 176) (by omega))
    (by rw [sp8']; exact loc_ws A (by omega) (by omega))
  rw [sp8'] at m9 s9
  obtain ⟨u10, s10, c10, r10⟩ := step_mov (ret := ret e) c9 pc9 (by decide) i7312 rfl (by decide)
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
      (ev40 e.base (T0 e).sp (S0 e.state) a.node a.ctx a.cursor) := by
    unfold ev40
    exact gE.append (gF.append ((good_pev1 A 7284).append (gL.append ((good_pev1 A 7292).append
      ((good_loc A (c := 184) (by omega) 7296 true).append ((good_cur he A (c := 0) (by omega) 7300 false).append
      ((good_loc A (c := 168) (by omega) 7304 true).append ((good_loc A (c := 176) (by omega) 7308 true).append
      (good_pev1 A 7312)))))))))
  have core10 := (Acc.start core).ext (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans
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
  refine ⟨u10, Acc.of_eq (by simp [ev40]) core10, r10.pc, hF, Nat.zero_le _, p0, by simp, ?_, x22', x25',
    (by rw [r10.val, g9, g8, r7.other _ (by decide), g6, r5.other _ (by decide), r4.other _ (by decide), v26]),
    ?_, ?_, ?_, cur_frame he A ho10 so cur, so⟩
  · obtain ⟨_, _, h⟩ := hF
    rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact he.2.2.2.2.2.2.1
  · rw [m10, read64_write64_sep _ _ _ _ n176_184, read64_write64_sep _ _ _ _ n168_184, read64_write64_same]
  · rw [m10, read64_write64_sep _ _ _ _ n176_168, read64_write64_same]
  · rw [m10, read64_write64_same]; rfl


end

/-! ## Two runs -/

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The facts of both runs at 7316 after `k` fields, the walk state `st` (shared). -/
structure P41 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (v : Nat) (stf : DState) (k : Nat) (st : DState)
    (u₁ : State) (evs₁ : List Event) (u₂ : State) (evs₂ : List Event) : Prop where
  c₁ : Core e₁ m₁ a u₁ evs₁
  c₂ : Core e₂ m₂ a u₂ evs₂
  pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 7316
  pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 7316
  p₁ : PS e₁ m₁ a v stf k st u₁
  p₂ : PS e₂ m₂ a v stf k st u₂

/-- 7316 (label 41) for two runs, after `k` fields. -/
def J41P (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop :=
  ∀ u₁ evs₁ u₂ evs₂ v stf k st, P41 e₁ e₂ m₁ m₂ a v stf k st u₁ evs₁ u₂ evs₂ → RestTwo e₁ e₂ u₁ u₂

theorem head40P (p : Pr e₁ e₂ m₁ m₂ a) (j41 : J41P e₁ e₂ m₁ m₂ a) : J40P e₁ e₂ m₁ m₂ a := by
  intro u₁ evs₁ u₂ evs₂ v stf hF₁ hF₂ h₁ h₂
  obtain ⟨w₁, ac₁, pc₁, ps₁⟩ := head40S p.he₁ p.A₁ h₁.core h₁.pc hF₁ h₁.x22 h₁.x24 h₁.x25 h₁.cur
  obtain ⟨w₂, ac₂, pc₂, ps₂⟩ := head40S p.he₂ p.A₂ h₂.core h₂.pc hF₂ h₂.x22 h₂.x24 h₂.x25 h₂.cur
  have hL : ev40 e₂.base (T0 e₂).sp (S0 e₂.state) a.node a.ctx a.cursor =
      ev40 e₁.base (T0 e₁).sp (S0 e₁.state) a.node a.ctx a.cursor := by
    rw [p.base, T0sp_eq p, S0_eq' p]
  rw [hL] at ac₂
  exact (Two.of_eq ac₁.seg ac₂.seg).rest (j41 w₁ _ w₂ _ v stf 0 stf ⟨ac₁.core, ac₂.core, pc₁, pc₂, ps₁, ps₂⟩)

end

end Ssz.ARM64.ssz_decode_value.Pub.PF
