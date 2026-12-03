import SszProofs.ARM64.ssz_decode_value.PathE3

/-!
Group (e), label 60 for a `List` (3064 to 3148) and the split at 3004.

- `pe_and3`, `pe_ne_tst`, `pe_lsr2`: `tst x14, #3` and `lsr x27, x14, #2` on naturals.
- `pe_list`: from 3064: scope 0 goes to label 55; `SCOPE_TOO_SMALL` (3072), `TRUNCATED`
  (3092), `OFFSET_BELOW_TABLE` (3104), `OFFSET_UNALIGNED` (3112), `OFFSET_PAST_SCOPE` (3120),
  `LIMIT` (3136), `TRUNCATED` (3148), else `PE3152` with `count = offset / 4`.
- `pe_var : PEVar` from `PE55` and `PE3152`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags RegOut FlagOut JumpOut)
open Ssz.Layout (u64At)
open Ssz.Reference (DState DecChild decStep decFinish decPart decElems nodeRec partRefWrite u32At)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem pe_and3 {x : Nat} (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x &&& 3#64) = BitVec.ofNat 64 (x % 4) := by
  apply BitVec.eq_of_toNat_eq
  have h3 : (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 := rfl
  have hx' : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have hr : (BitVec.ofNat 64 (x % 4)).toNat = x % 4 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x % 4 < 2 ^ 64 by omega)]
  rw [BitVec.toNat_and, hx', h3, hr, Nat.and_two_pow_sub_one_eq_mod]

theorem pe_ne_tst {x : Nat} (hx : x < 2 ^ 64) :
    ConditionHolds .NE (tstFlags (BitVec.ofNat 64 x &&& 3#64)) = decide (x % 4 ≠ 0) := by
  rw [ne_tst, pe_and3 hx]
  by_cases h : x % 4 = 0
  · rw [h]; simp
  · have h' : BitVec.ofNat 64 (x % 4) ≠ 0#64 := fun e => h ((ofNat_eq_iff (by omega) (by decide)).mp e)
    simp [h, h']

theorem pe_lsr2 {x : Nat} (hx : x < 2 ^ 64) : BitVec.ofNat 64 x >>> 2 = BitVec.ofNat 64 (x / 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (show x / 4 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem pe_list (hB : ∀ m a, 2 ^ 72 ≤ stB m a) (he : entry m a) (A : Adm e m a) (j55 : PE55 stB e m a)
    (j3152 : PE3152 stB e m a) {u : State} {evs : List Event} {r b : Nat} {stp : DState} (core : Core e m a u evs)
    (hl : evs.length ≤ 100) (pc : u.pc = e.base + BitVec.ofNat 64 3064) (pe : PEAt m a u r b stp)
    (hes : (en m a).sszSize = 0) (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector) : Done e m a stB := by
  have hB := hB m a
  have scl := pe_scope_lt he pe.part
  have e63 := pe_e63 he
  have ppe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have s64 : scope m a < 2 ^ 64 := by omega
  have e64 : endAddr m a < 2 ^ 64 := by omega
  -- 3064: label 55 when the scope is 0
  by_cases hsc0 : scope m a = 0
  · obtain ⟨u1, s1, c1, j1⟩ := step_cbz_taken (ret := ret e) (d := 2976) core.ctx pc (by decide) i3064
      (by decide) (by rw [pe.regs.x25, hsc0])
    have core1 := core.jump s1 c1 (good_pev1 A 3064) j1
    refine j55 u1 _ r b stp core1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      j1.pc (pe.keep (fun j _ => j1.regs j) j1.mem) ?_
    unfold decElems; dsimp only
    rw [if_neg (show ¬((nodeRec (D m a) (nd m a).element).sszSize ≠ 0) from fun h => h hes),
      if_pos ⟨hk7, hsc0⟩]
  have hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0) := fun h => hsc0 h.2
  obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := ret e) core.ctx pc (by decide) i3064
    (by rw [pe.regs.x25]; intro h; exact hsc0 ((ofNat_eq_iff s64 (by decide)).mp h))
  have core1 := core.jump s1 c1 (good_pev1 A 3064) j1
  have pe1 := pe.keep (fun j _ => j1.regs j) j1.mem
  -- 3068, 3072: SCOPE_TOO_SMALL
  obtain ⟨u2, s2, c2, f2⟩ := step_cmpi (ret := ret e) c1 j1.pc (by decide) i3068
  have core2 := core1.flag s2 c2 (good_pev1 A 3068) f2
  have pe2 := pe1.keep (fun j _ => f2.regs j) f2.mem
  have cc2 : ConditionHolds .CC u2.pstate = decide (scope m a < 4) := by
    rw [f2.pstate, cc_iff', pe1.regs.x25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt s64]; rfl
  by_cases hs4 : scope m a < 4
  · obtain ⟨u3, s3, c3, j3⟩ := step_bcond_taken (ret := ret e) (d := 3460) c2 f2.pc (by decide) i3072
      (by decide) (by rw [cc2]; simp [hs4])
    have core3 := core2.jump s3 c3 (good_pev1 A 3072) j3
    exact done_err A core3 j3.pc (c := 3) (by simp [refusals]) (pe_var_err pe hes hne
      (by unfold varTable; dsimp only; rw [if_neg hk7, if_pos hs4]; try rfl))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨u3, s3, c3, j3⟩ := step_bcond_next (ret := ret e) c2 f2.pc (by decide) i3072 (by rw [cc2]; simp [hs4])
  have core3 := core2.jump s3 c3 (good_pev1 A 3072) j3
  have pe3 := pe2.keep (fun j _ => j3.regs j) j3.mem
  -- 3076: X11 = pos; 3080: X12 = pos + 4
  obtain ⟨u4, s4, c4, r4, g4⟩ := pe_cur he A core3 pe3 j3.pc (by decide) i3076 rfl (by decide)
  have core4 := core3.reg s4 c4 g4 r4
  have pe4 := pe3.keep (fun j hj => r4.other _ (pe_free hj (by decide))) r4.mem
  obtain ⟨u5, s5, c5, r5⟩ := step_addi (ret := ret e) c4 r4.pc (by decide) i3080 rfl (by decide)
  have core5 := core4.reg s5 c5 (good_pev1 A 3080) r5
  have pe5 := pe4.keep (fun j hj => r5.other _ (pe_free hj (by decide))) r5.mem
  have v12 : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + 4) := by
    rw [r5.val, r4.val, show ((4#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ofNat_add]
  -- 3084: X13 = end
  obtain ⟨u6, s6, c6, r6, g6⟩ := pe_end he A core5 r5.pc (by decide) i3084 rfl (by decide)
  have core6 := core5.reg s6 c6 g6 r6
  have pe6 := pe5.keep (fun j hj => r6.other _ (pe_free hj (by decide))) r6.mem
  -- 3088, 3092: TRUNCATED
  obtain ⟨u7, s7, c7, f7⟩ := step_cmp (ret := ret e) c6 r6.pc (by decide) i3088
  have core7 := core6.flag s7 c7 (good_pev1 A 3088) f7
  have pe7 := pe6.keep (fun j _ => f7.regs j) f7.mem
  have p4 : pos m a + 4 < 2 ^ 64 := by omega
  have hi7 : ConditionHolds .HI u7.pstate = decide (endAddr m a < pos m a + 4) := by
    rw [f7.pstate, hi_iff', r6.other 12#5 (by decide), v12, r6.val, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt p4, Nat.mod_eq_of_lt e64]
  by_cases htr : endAddr m a < pos m a + 4
  · obtain ⟨u8, s8, c8, j8⟩ := step_bcond_taken (ret := ret e) (d := 3396) c7 f7.pc (by decide) i3092
      (by decide) (by rw [hi7]; simp [htr])
    have core8 := core7.jump s8 c8 (good_pev1 A 3092) j8
    exact done_err A core8 j8.pc (c := 5) (by simp [refusals]) (pe_var_err pe hes hne
      (by unfold varTable; dsimp only; rw [if_neg hk7, if_neg hs4, if_pos htr]; try rfl))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨u8, s8, c8, j8⟩ := step_bcond_next (ret := ret e) c7 f7.pc (by decide) i3092 (by rw [hi7]; simp [htr])
  have core8 := core7.jump s8 c8 (good_pev1 A 3092) j8
  have pe8 := pe7.keep (fun j _ => j8.regs j) j8.mem
  have x11 : u8.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by
    rw [j8.regs, f7.regs, r6.other 11#5 (by decide), r5.other 11#5 (by decide), r4.val]
  have x13 : u8.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (endAddr m a) := by rw [j8.regs, f7.regs, r6.val]
  -- 3096: X14 = the first offset `o`
  obtain ⟨rd9, vw9, g9⟩ := pe_word he A c8 (x := pos m a) (le_refl _) (by omega) 3096
  obtain ⟨u9, s9, c9, r9⟩ := step_ldrw_off (ret := ret e) c8 j8.pc (by decide) i3096 rfl (by decide)
    (by rw [x11, BitVec.add_zero]; exact rd9)
  rw [x11, BitVec.add_zero] at s9 r9
  have core9 := core8.reg s9 c9 g9 r9
  have pe9 := pe8.keep (fun j hj => r9.other _ (pe_free hj (by decide))) r9.mem
  have v14 : u9.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (u32At m (pos m a)) := by rw [r9.val]; exact vw9
  have ul := Ssz.Proofs.Reference.DecodeEntry2.u32_lt m (pos m a)
  have ul64 : u32At m (pos m a) < 2 ^ 64 := by omega
  -- 3100, 3104: OFFSET_BELOW_TABLE
  obtain ⟨u10, s10, c10, f10⟩ := step_cmpi (ret := ret e) c9 r9.pc (by decide) i3100
  have core10 := core9.flag s10 c10 (good_pev1 A 3100) f10
  have pe10 := pe9.keep (fun j _ => f10.regs j) f10.mem
  have cc10 : ConditionHolds .CC u10.pstate = decide (u32At m (pos m a) < 4) := by
    rw [f10.pstate, cc_iff', v14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ul64]; rfl
  by_cases ho4 : u32At m (pos m a) < 4
  · obtain ⟨u11, s11, c11, j11⟩ := step_bcond_taken (ret := ret e) (d := 3476) c10 f10.pc (by decide) i3104
      (by decide) (by rw [cc10]; simp [ho4])
    have core11 := core10.jump s11 c11 (good_pev1 A 3104) j11
    exact done_err A core11 j11.pc (c := 11) (by simp [refusals]) (pe_var_err pe hes hne
      (by unfold varTable; dsimp only; rw [if_neg hk7, if_neg hs4, if_neg htr, if_pos ho4]; try rfl))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨u11, s11, c11, j11⟩ := step_bcond_next (ret := ret e) c10 f10.pc (by decide) i3104
    (by rw [cc10]; simp [ho4])
  have core11 := core10.jump s11 c11 (good_pev1 A 3104) j11
  have pe11 := pe10.keep (fun j _ => j11.regs j) j11.mem
  have x14 : u11.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (u32At m (pos m a)) := by rw [j11.regs, f10.regs, v14]
  -- 3108, 3112: OFFSET_UNALIGNED
  obtain ⟨u12, s12, c12, f12⟩ := step_tst (ret := ret e) c11 j11.pc (by decide) i3108
  have core12 := core11.flag s12 c12 (good_pev1 A 3108) f12
  have pe12 := pe11.keep (fun j _ => f12.regs j) f12.mem
  have ne12 : ConditionHolds .NE u12.pstate = decide (u32At m (pos m a) % 4 ≠ 0) := by
    rw [f12.pstate, x14]; exact pe_ne_tst ul64
  by_cases hal : u32At m (pos m a) % 4 ≠ 0
  · obtain ⟨u13, s13, c13, j13⟩ := step_bcond_taken (ret := ret e) (d := 3484) c12 f12.pc (by decide) i3112
      (by decide) (by rw [ne12]; simp [hal])
    have core13 := core12.jump s13 c13 (good_pev1 A 3112) j13
    exact done_err A core13 j13.pc (c := 10) (by simp [refusals]) (pe_var_err pe hes hne
      (by unfold varTable; dsimp only; rw [if_neg hk7, if_neg hs4, if_neg htr, if_neg ho4, if_pos hal]; try rfl))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨u13, s13, c13, j13⟩ := step_bcond_next (ret := ret e) c12 f12.pc (by decide) i3112
    (by rw [ne12]; simp only [ne_eq, Decidable.not_not] at hal; simp [hal])
  have core13 := core12.jump s13 c13 (good_pev1 A 3112) j13
  have pe13 := pe12.keep (fun j _ => j13.regs j) j13.mem
  -- 3116, 3120: OFFSET_PAST_SCOPE
  obtain ⟨u14, s14, c14, f14⟩ := step_cmp (ret := ret e) c13 j13.pc (by decide) i3116
  have core14 := core13.flag s14 c14 (good_pev1 A 3116) f14
  have pe14 := pe13.keep (fun j _ => f14.regs j) f14.mem
  have hi14 : ConditionHolds .HI u14.pstate = decide (scope m a < u32At m (pos m a)) := by
    have x14b : u13.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (u32At m (pos m a)) := by rw [j13.regs, f12.regs, x14]
    rw [f14.pstate, hi_iff', x14b, pe13.regs.x25, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ul64, Nat.mod_eq_of_lt s64]
  by_cases hps : scope m a < u32At m (pos m a)
  · obtain ⟨u15, s15, c15, j15⟩ := step_bcond_taken (ret := ret e) (d := 3492) c14 f14.pc (by decide) i3120
      (by decide) (by rw [hi14]; simp [hps])
    have core15 := core14.jump s15 c15 (good_pev1 A 3120) j15
    exact done_err A core15 j15.pc (c := 9) (by simp [refusals]) (pe_var_err pe hes hne
      (by unfold varTable; dsimp only
          rw [if_neg hk7, if_neg hs4, if_neg htr, if_neg ho4, if_neg hal, if_pos hps]; try rfl))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨u15, s15, c15, j15⟩ := step_bcond_next (ret := ret e) c14 f14.pc (by decide) i3120
    (by rw [hi14]; simp [hps])
  have core15 := core14.jump s15 c15 (good_pev1 A 3120) j15
  have pe15 := pe14.keep (fun j _ => j15.regs j) j15.mem
  have x14' : u15.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (u32At m (pos m a)) := by
    rw [j15.regs, f14.regs, j13.regs, f12.regs, x14]
  -- 3124: X27 = count = o / 4
  obtain ⟨u16, s16, c16, r16⟩ := step_lsr (ret := ret e) (k := 2) c15 j15.pc (by decide) i3124 (by decide) rfl
    (by decide)
  have core16 := core15.reg s16 c16 (good_pev1 A 3124) r16
  have pe16 := pe15.keep (fun j hj => r16.other _ (pe_free hj (by decide))) r16.mem
  have v27 : u16.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (u32At m (pos m a) / 4) := by
    rw [r16.val, x14']; exact pe_lsr2 ul64
  -- 3128: X10 = length
  obtain ⟨ok17, val17, g17⟩ := node_word he A (c := 8) (by omega) 3128
  obtain ⟨u17, s17, c17, r17⟩ := step_ld (ret := ret e) c16 r16.pc (by decide) i3128 rfl (by decide)
    core16.x20 ok17
  have core17 := core16.reg s17 c17 g17 r17
  have pe17 := pe16.keep (fun j hj => r17.other _ (pe_free hj (by decide))) r17.mem
  have v10 : u17.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).length := by
    rw [r17.val, val17, nd, (node_of he).2.2]; rfl
  -- 3132, 3136: LIMIT
  obtain ⟨u18, s18, c18, f18⟩ := step_cmp (ret := ret e) c17 r17.pc (by decide) i3132
  have core18 := core17.flag s18 c18 (good_pev1 A 3132) f18
  have pe18 := pe17.keep (fun j _ => f18.regs j) f18.mem
  have q64 : u32At m (pos m a) / 4 < 2 ^ 64 := by omega
  have hi18 : ConditionHolds .HI u18.pstate = decide ((nd m a).length < u32At m (pos m a) / 4) := by
    rw [f18.pstate, hi_iff', r17.other 27#5 (by decide), v27, v10, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt q64, Nat.mod_eq_of_lt (len_lt he)]
  by_cases hlim : (nd m a).length < u32At m (pos m a) / 4
  · obtain ⟨u19, s19, c19, j19⟩ := step_bcond_taken (ret := ret e) (d := 3420) c18 f18.pc (by decide) i3136
      (by decide) (by rw [hi18]; simp [hlim])
    have core19 := core18.jump s19 c19 (good_pev1 A 3136) j19
    exact done_err A core19 j19.pc (c := 17) (by simp [refusals]) (pe_var_err pe hes hne
      (by unfold varTable; dsimp only
          rw [if_neg hk7, if_neg hs4, if_neg htr, if_neg ho4, if_neg hal, if_neg hps, if_pos hlim]; try rfl))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨u19, s19, c19, j19⟩ := step_bcond_next (ret := ret e) c18 f18.pc (by decide) i3136
    (by rw [hi18]; simp [hlim])
  have core19 := core18.jump s19 c19 (good_pev1 A 3136) j19
  have pe19 := pe18.keep (fun j _ => j19.regs j) j19.mem
  -- 3140: X12 = pos + o
  obtain ⟨u20, s20, c20, r20⟩ := step_addr (ret := ret e) c19 j19.pc (by decide) i3140 rfl (by decide)
  have core20 := core19.reg s20 c20 (good_pev1 A 3140) r20
  have pe20 := pe19.keep (fun j hj => r20.other _ (pe_free hj (by decide))) r20.mem
  have x11' : u19.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by
    rw [j19.regs, f18.regs, r17.other 11#5 (by decide), r16.other 11#5 (by decide), j15.regs, f14.regs, j13.regs,
      f12.regs, j11.regs, f10.regs, r9.other 11#5 (by decide), x11]
  have v12' : u20.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + u32At m (pos m a)) := by
    rw [r20.val, x11', j19.regs, f18.regs, r17.other 14#5 (by decide), r16.other 14#5 (by decide), x14', ofNat_add]
  -- 3144, 3148: TRUNCATED
  obtain ⟨u21, s21, c21, f21⟩ := step_cmp (ret := ret e) c20 r20.pc (by decide) i3144
  have core21 := core20.flag s21 c21 (good_pev1 A 3144) f21
  have pe21 := pe20.keep (fun j _ => f21.regs j) f21.mem
  have po : pos m a + u32At m (pos m a) < 2 ^ 64 := by omega
  have hi21 : ConditionHolds .HI u21.pstate = decide (endAddr m a < pos m a + u32At m (pos m a)) := by
    rw [f21.pstate, hi_iff', v12', r20.other 13#5 (by decide), j19.regs, f18.regs, r17.other 13#5 (by decide),
      r16.other 13#5 (by decide), j15.regs, f14.regs, j13.regs, f12.regs, j11.regs, f10.regs,
      r9.other 13#5 (by decide), x13, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt po,
      Nat.mod_eq_of_lt e64]
  by_cases htr2 : endAddr m a < pos m a + u32At m (pos m a)
  · obtain ⟨u22, s22, c22, j22⟩ := step_bcond_taken (ret := ret e) (d := 3396) c21 f21.pc (by decide) i3148
      (by decide) (by rw [hi21]; simp [htr2])
    have core22 := core21.jump s22 c22 (good_pev1 A 3148) j22
    exact done_err A core22 j22.pc (c := 5) (by simp [refusals]) (pe_var_err pe hes hne
      (by unfold varTable; dsimp only
          rw [if_neg hk7, if_neg hs4, if_neg htr, if_neg ho4, if_neg hal, if_neg hps, if_neg hlim, if_pos htr2]
          try rfl))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨u22, s22, c22, j22⟩ := step_bcond_next (ret := ret e) c21 f21.pc (by decide) i3148
    (by rw [hi21]; simp [htr2])
  have core22 := core21.jump s22 c22 (good_pev1 A 3148) j22
  exact j3152 u22 _ r b stp (u32At m (pos m a) / 4) core22
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j22.pc
    (pe21.keep (fun j _ => j22.regs j) j22.mem) hes hne
    (by unfold varTable; dsimp only
        rw [if_neg hk7, if_neg hs4, if_neg htr, if_neg ho4, if_neg hal, if_neg hps, if_neg hlim, if_neg htr2])
    (by rw [j22.regs, f21.regs, r20.other 27#5 (by decide), j19.regs, f18.regs, r17.other 27#5 (by decide), v27])
    (by rw [j22.regs, f21.regs, r20.other 11#5 (by decide), x11'])

/-- 3004: `Vector` to 3012, `List` to 3064. -/
theorem pe_var (hB : ∀ m a, 2 ^ 72 ≤ stB m a) (he : entry m a) (A : Adm e m a) (j55 : PE55 stB e m a)
    (j3152 : PE3152 stB e m a) : PEVar stB e m a := by
  intro u evs r b stp core hl pc pe hes
  have klt := kind_lt he
  obtain ⟨u1, s1, c1, f1⟩ := step_cmpi (ret := ret e) core.ctx pc (by decide) i3004
  have core1 := core.flag s1 c1 (good_pev1 A 3004) f1
  have pe1 := pe.keep (fun j _ => f1.regs j) f1.mem
  have ne1 : ConditionHolds .NE u1.pstate = !decide ((nd m a).kind = Ssz.Layout.kindVector) := by
    rw [f1.pstate, ne_iff', pe.regs.x24, show ((7#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 7 from rfl]
    congr 1
    exact decide_eq_decide.mpr (ofNat_eq_iff (n := 7) klt (by decide))
  by_cases hk7 : (nd m a).kind = Ssz.Layout.kindVector
  · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i3008 (by rw [ne1]; simp [hk7])
    have core2 := core1.jump s2 c2 (good_pev1 A 3008) j2
    exact pe_vec hB he A j3152 core2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      j2.pc (pe1.keep (fun j _ => j2.regs j) j2.mem) hes hk7
  · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 3064) c1 f1.pc (by decide) i3008 (by decide)
      (by rw [ne1]; simp [hk7])
    have core2 := core1.jump s2 c2 (good_pev1 A 3008) j2
    exact pe_list hB he A j55 j3152 core2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      j2.pc (pe1.keep (fun j _ => j2.regs j) j2.mem) hes hk7

end

end Ssz.ARM64.ssz_decode_value
