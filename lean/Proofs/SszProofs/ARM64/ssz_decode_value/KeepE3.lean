import SszProofs.ARM64.ssz_decode_value.PathE3
import SszProofs.ARM64.ssz_decode_value.KeepEDefs

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags RegOut FlagOut JumpOut flags_c flags_z)
open Ssz.Layout (u64At)
open Ssz.Reference (DState DecChild decStep decFinish decPart decElems nodeRec partRefWrite u32At)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem pe_vec_keeping (hB : ∀ m a, 2 ^ 72 ≤ stB m a) (he : entry m a) (A : Adm e m a) (j6860 : PE6860K stB e m a)
    {u : State} {evs : List Event} {r b : Nat} {stp : DState} (core : Core e m a u evs) (hl : evs.length ≤ 100)
    (pc : u.pc = e.base + BitVec.ofNat 64 6720) (pe : PEAtK m a u r b stp) (hes : (en m a).sszSize = 0)
    (hk7 : (nd m a).kind = Ssz.Layout.kindVector) : DoneKeeping e m a stB := by
  have hB := hB m a
  have hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0) := fun h => h.1 hk7
  have scl := pe_scope_lt he pe.part
  obtain ⟨lnl, ln0⟩ := pe_vlen he hk7
  have e63 := pe_e63 he
  have ppe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  -- 6720: X27 = length
  obtain ⟨ok1, val1, g1⟩ := node_word he A (c := 8) (by omega) 6720
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret e) core.ctx pc (by decide) i6720 rfl (by decide) core.x20 ok1
  have core1 := core.reg s1 c1 g1 r1
  have v27 : u1.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (nd m a).length := by
    rw [r1.val, val1, nd, (node_of he).2.2]; rfl
  have pe1 := pe.keep (fun j hj => r1.other _ (pe_free hj (by decide))) r1.mem
  -- 6724, 6728: SCOPE_TOO_SMALL (scope / 4 against length)
  obtain ⟨u2, s2, c2, f2⟩ := step_cmp_lsr (ret := ret e) (k := 2) c1 r1.pc (by decide) i6724 (by decide)
  have core2 := core1.flag s2 c2 (good_pev1 A 6724) f2
  have pe2 := pe1.keep (fun j _ => f2.regs j) f2.mem
  have hi2 : ConditionHolds .HI u2.pstate = decide (scope m a / 4 < (nd m a).length) := by
    rw [f2.pstate, hi_iff', v27, pe1.regs.x25, pe_lsr2 scl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt lnl, Nat.mod_eq_of_lt (show scope m a / 4 < 2 ^ 64 by omega)]
  by_cases hsm : scope m a < 4 * (nd m a).length
  · obtain ⟨u3, s3, c3, j3⟩ := step_bcond_taken (ret := ret e) (d := 7168) c2 f2.pc (by decide) i6728
      (by decide) (by rw [hi2]; simp [(Ssz.Proofs.Reference.DecodeBounds2.table4_cmp _ _).mp hsm])
    have core3 := core2.jump s3 c3 (good_pev1 A 6728) j3
    exact done_err_keeping A core3 j3.pc (c := 3) (by simp [refusals]) (pe_var_err pe.toPEAt hes hne
      (by unfold varTable; dsimp only; rw [if_pos hk7, if_pos hsm]; try rfl))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨u3, s3, c3, j3⟩ := step_bcond_next (ret := ret e) c2 f2.pc (by decide) i6728
    (by rw [hi2]; simp [(Ssz.Proofs.Reference.DecodeBounds2.table4_cmp _ _).not.mp hsm])
  have core3 := core2.jump s3 c3 (good_pev1 A 6728) j3
  have pe3 := pe2.keep (fun j _ => j3.regs j) j3.mem
  have hfits := Ssz.Proofs.Reference.DecodeBounds2.table4_fits (pos m a) (endAddr m a) (scope m a)
    (nd m a).length e63 scl hsm
  -- 6732: X10 = 4 length
  obtain ⟨u4, s4, c4, r4⟩ := step_lslb (ret := ret e) (k := 2) c3 j3.pc (by decide) i6732 (by decide) (by decide)
    rfl (by decide)
  have core4 := core3.reg s4 c4 (good_pev1 A 6732) r4
  have v10 : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (4 * (nd m a).length) := by
    rw [r4.val, j3.regs, f2.regs, v27]; exact pe_shl2 hfits.1
  have pe4 := pe3.keep (fun j hj => r4.other _ (pe_free hj (by decide))) r4.mem
  -- 6736: X11 = pos
  obtain ⟨u5, s5, c5, r5, g5⟩ := pe_cur he A core4 pe4.toPEAt r4.pc (by decide) i6736 rfl (by decide)
  have core5 := core4.reg s5 c5 g5 r5
  have pe5 := pe4.keep (fun j hj => r5.other _ (pe_free hj (by decide))) r5.mem
  -- 6740: X13 = end
  obtain ⟨u6, s6, c6, r6, g6⟩ := pe_end he A core5 r5.pc (by decide) i6740 rfl (by decide)
  have core6 := core5.reg s6 c6 g6 r6
  have pe6 := pe5.keep (fun j hj => r6.other _ (pe_free hj (by decide))) r6.mem
  -- 6744: X12 = bytes left
  obtain ⟨u7, s7, c7, r7⟩ := step_subr (ret := ret e) c6 r6.pc (by decide) i6744 rfl (by decide)
  have core7 := core6.reg s7 c7 (good_pev1 A 6744) r7
  have v12 : u7.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (endAddr m a - pos m a) := by
    rw [r7.val, r6.val, r6.other 11#5 (by decide), r5.val, ofNat_sub64 ppe (by omega)]
  have pe7 := pe6.keep (fun j hj => r7.other _ (pe_free hj (by decide))) r7.mem
  -- 6748, 6752: TRUNCATED
  obtain ⟨u8, s8, c8, f8⟩ := step_cmp (ret := ret e) c7 r7.pc (by decide) i6748
  have core8 := core7.flag s8 c8 (good_pev1 A 6748) f8
  have pe8 := pe7.keep (fun j _ => f8.regs j) f8.mem
  have x10_7 : u7.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (4 * (nd m a).length) := by
    rw [r7.other 10#5 (by decide), r6.other 10#5 (by decide), r5.other 10#5 (by decide)]; exact v10
  have lo8 : ConditionHolds .CC u8.pstate = decide (endAddr m a - pos m a < 4 * (nd m a).length) := by
    rw [f8.pstate, cc_iff', v12, x10_7, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show endAddr m a - pos m a < 2 ^ 64 by omega), Nat.mod_eq_of_lt hfits.1]
  by_cases htr : endAddr m a - pos m a < 4 * (nd m a).length
  · obtain ⟨u9, s9, c9, j9⟩ := step_bcond_taken (ret := ret e) (d := 7104) c8 f8.pc (by decide) i6752
      (by decide) (by rw [lo8]; simp [htr])
    have core9 := core8.jump s9 c9 (good_pev1 A 6752) j9
    exact done_err_keeping A core9 j9.pc (c := 5) (by simp [refusals]) (pe_var_err pe.toPEAt hes hne
      (by unfold varTable; dsimp only; rw [if_pos hk7, if_neg hsm,
        if_pos ((Ssz.Proofs.Reference.DecodeBounds2.cmp_left _ _ _ ppe).mpr htr)]; try rfl))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  have htr' : ¬ endAddr m a < pos m a + 4 * (nd m a).length :=
    (Ssz.Proofs.Reference.DecodeBounds2.cmp_left _ _ _ ppe).not.mpr htr
  have nw : pos m a + 4 * (nd m a).length < 2 ^ 64 := hfits.2 htr'
  obtain ⟨u9, s9, c9, j9⟩ := step_bcond_next (ret := ret e) c8 f8.pc (by decide) i6752 (by rw [lo8]; simp [htr])
  have core9 := core8.jump s9 c9 (good_pev1 A 6752) j9
  have pe9 := pe8.keep (fun j _ => j9.regs j) j9.mem
  -- 6756: X14 = the first offset
  have x11 : u9.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by
    rw [j9.regs, f8.regs, r7.other 11#5 (by decide), r6.other 11#5 (by decide), r5.val]
  obtain ⟨rd10, vw10, g10⟩ := pe_word he A c9 (x := pos m a) (le_refl _) (by omega) 6756
  obtain ⟨u10, s10, c10, r10⟩ := step_ldrw_off (ret := ret e) c9 j9.pc (by decide) i6756 rfl (by decide)
    (by rw [x11, BitVec.add_zero]; exact rd10)
  rw [x11, BitVec.add_zero] at s10 r10
  have core10 := core9.reg s10 c10 g10 r10
  have pe10 := pe9.keep (fun j hj => r10.other _ (pe_free hj (by decide))) r10.mem
  have v14 : u10.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (u32At m (pos m a)) := by
    rw [r10.val]; exact vw10
  have ul := Ssz.Proofs.Reference.DecodeEntry2.u32_lt m (pos m a)
  -- 6760, 6764: FIRST_OFFSET
  obtain ⟨u11, s11, c11, f11⟩ := step_cmp (ret := ret e) c10 r10.pc (by decide) i6760
  have core11 := core10.flag s11 c11 (good_pev1 A 6760) f11
  have pe11 := pe10.keep (fun j _ => f11.regs j) f11.mem
  have x10' : u10.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (4 * (nd m a).length) := by
    rw [r10.other 10#5 (by decide), j9.regs, f8.regs]; exact x10_7
  have ne11 : ConditionHolds .NE u11.pstate = !decide (u32At m (pos m a) = 4 * (nd m a).length) := by
    rw [f11.pstate, ne_iff', v14, x10']
    congr 1
    exact decide_eq_decide.mpr (ofNat_eq_iff (by omega) (by omega))
  by_cases hfo : u32At m (pos m a) ≠ 4 * (nd m a).length
  · obtain ⟨u12, s12, c12, j12⟩ := step_bcond_taken (ret := ret e) (d := 7176) c11 f11.pc (by decide) i6764
      (by decide) (by rw [ne11]; simp [hfo])
    have core12 := core11.jump s12 c12 (good_pev1 A 6764) j12
    exact done_err_keeping A core12 j12.pc (c := 7) (by simp [refusals]) (pe_var_err pe.toPEAt hes hne
      (by unfold varTable; dsimp only; rw [if_pos hk7, if_neg hsm, if_neg htr', if_pos hfo]; try rfl))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨u12, s12, c12, j12⟩ := step_bcond_next (ret := ret e) c11 f11.pc (by decide) i6764
    (by rw [ne11]; simp only [Classical.not_not] at hfo; simp [hfo])
  have core12 := core11.jump s12 c12 (good_pev1 A 6764) j12
  have pe12 := pe11.keep (fun j _ => j12.regs j) j12.mem
  -- 6768: to label 64
  obtain ⟨u13, s13, c13, j13⟩ := step_b (ret := ret e) (d := 6860) c12 j12.pc (by decide) i6768 (by decide)
  have core13 := core12.jump s13 c13 (good_pev1 A 6768) j13
  exact j6860 u13 _ r b stp (nd m a).length core13
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j13.pc
    (pe12.keep (fun j _ => j13.regs j) j13.mem) hes hne
    (by unfold varTable; dsimp only; rw [if_pos hk7, if_neg hsm, if_neg htr', if_neg hfo])
    (by rw [j13.regs, j12.regs, f11.regs, r10.other 27#5 (by decide), j9.regs, f8.regs, r7.other 27#5 (by decide),
      r6.other 27#5 (by decide), r5.other 27#5 (by decide), r4.other 27#5 (by decide), j3.regs, f2.regs, v27])
    (by rw [j13.regs, j12.regs, f11.regs, r10.other 11#5 (by decide), x11])

end
end Ssz.ARM64.ssz_decode_value
