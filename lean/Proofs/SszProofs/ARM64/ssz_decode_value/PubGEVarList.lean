import SszProofs.ARM64.ssz_decode_value.PubGEVarVec

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (pev aev)
open Ssz.Reference (DState u32At decElems partRefWrite nodeRec)
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def listA (base sp : BitVec 64) : List Event :=
  [pev base 6772 sp, pev base 6776 sp, pev base 6780 sp]

def listB (base sp : BitVec 64) (ctx cursor : Nat) : List Event :=
  [aev base 6784 sp false (BitVec.ofNat 64 cursor + 0#64), pev base 6788 sp,
    aev base 6792 sp false (BitVec.ofNat 64 ctx + 24#64), pev base 6796 sp, pev base 6800 sp]

def listC (base sp : BitVec 64) (pos : Nat) : List Event :=
  [bev base 6804 sp false (BitVec.ofNat 64 pos) 4, pev base 6808 sp, pev base 6812 sp]

def listD (base sp : BitVec 64) : List Event := [pev base 6816 sp, pev base 6820 sp]
def listE (base sp : BitVec 64) : List Event := [pev base 6824 sp, pev base 6828 sp]

def listF (base sp : BitVec 64) (node : Nat) : List Event :=
  [pev base 6832 sp, aev base 6836 sp false (BitVec.ofNat 64 node + 8#64), pev base 6840 sp, pev base 6844 sp]

def listG (base sp : BitVec 64) : List Event := [pev base 6848 sp, pev base 6852 sp, pev base 6856 sp]

theorem e_list_trace {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    {u : State} {evs : List Event} {r b : Nat} {stp : DState} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 6772) (pe : PEAt m a u r b stp)
    (hes : (en m a).sszSize = 0) (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector) :
    let sp := (T0 e).sp
    let table := varTable m (nd m a) (scope m a) (endAddr m a) (pos m a)
    let L₀ := listA e.base sp
    let L₁ := L₀ ++ listB e.base sp a.ctx a.cursor
    let L₂ := L₁ ++ listC e.base sp (pos m a)
    let L₃ := L₂ ++ listD e.base sp
    let L₄ := L₃ ++ listE e.base sp
    let L₅ := L₄ ++ listF e.base sp a.node
    let L₆ := L₅ ++ listG e.base sp
    (scope m a = 0 ∧ ∃ v, EHeadAt e m a u v evs [pev e.base 6772 sp] 6684 r b stp ∧
      decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp =
        .ok (stp.store (partRefWrite r stp.next b 0))) ∨
    (scope m a ≠ 0 ∧ (
    (table = .error 3 ∧ ErrOut e m a u evs (L₀ ++ [pev e.base 7168 sp, pev e.base 7172 sp]) 3) ∨
    (endAddr m a < pos m a + 4 ∧ table = .error 5 ∧ ErrOut e m a u evs (L₁ ++ [pev e.base 7104 sp, pev e.base 7108 sp]) 5) ∨
    (table = .error 11 ∧ ErrOut e m a u evs (L₂ ++ [pev e.base 7184 sp, pev e.base 7188 sp]) 11) ∨
    (table = .error 10 ∧ ErrOut e m a u evs (L₃ ++ [pev e.base 7192 sp, pev e.base 7196 sp]) 10) ∨
    (table = .error 9 ∧ ErrOut e m a u evs (L₄ ++ [pev e.base 7200 sp, pev e.base 7204 sp]) 9) ∨
    (table = .error 17 ∧ ErrOut e m a u evs (L₅ ++ [pev e.base 7128 sp, pev e.base 7132 sp]) 17) ∨
    (¬ endAddr m a < pos m a + 4 ∧ table = .error 5 ∧ ErrOut e m a u evs (L₆ ++ [pev e.base 7104 sp, pev e.base 7108 sp]) 5) ∨
    (table = .ok (u32At m (pos m a) / 4) ∧ ∃ v, EHeadAt e m a u v evs L₆ 6860 r b stp ∧
      v.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (u32At m (pos m a) / 4) ∧
      v.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a)))) := by
  have acc := Acc.start core
  have scl := pe_scope_lt he pe.part
  have e63 := pe_e63 he
  have ppe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have s64 : scope m a < 2 ^ 64 := by omega
  have e64 : endAddr m a < 2 ^ 64 := by omega
  -- 6772: label 55 when the scope is 0
  by_cases hsc0 : scope m a = 0
  · obtain ⟨u1, s1, c1, j1⟩ := step_cbz_taken (ret := ret e) (d := 6684) core.ctx pc (by decide) i6772
      (by decide) (by rw [pe.regs.x25, hsc0])
    have core1 := acc.jumpE s1 c1 (good_pev1 A 6772) j1
    refine Or.inl ⟨hsc0, u1, ⟨core1, j1.pc, pe.keep (fun j _ => j1.regs j) j1.mem⟩, ?_⟩
    unfold decElems; dsimp only
    rw [if_neg (show ¬((nodeRec (D m a) (nd m a).element).sszSize ≠ 0) from fun h => h hes),
      if_pos ⟨hk7, hsc0⟩]
  have hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0) := fun h => hsc0 h.2
  obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := ret e) core.ctx pc (by decide) i6772
    (by rw [pe.regs.x25]; intro h; exact hsc0 ((ofNat_eq_iff s64 (by decide)).mp h))
  have core1 := acc.jumpE s1 c1 (good_pev1 A 6772) j1
  have pe1 := pe.keep (fun j _ => j1.regs j) j1.mem
  -- 6776, 6780: SCOPE_TOO_SMALL
  obtain ⟨u2, s2, c2, f2⟩ := step_cmpi (ret := ret e) c1 j1.pc (by decide) i6776
  have core2 := core1.flagE s2 c2 (good_pev1 A 6776) f2
  have pe2 := pe1.keep (fun j _ => f2.regs j) f2.mem
  have cc2 : ConditionHolds .CC u2.pstate = decide (scope m a < 4) := by
    rw [f2.pstate, cc_iff', pe1.regs.x25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt s64]; rfl
  by_cases hs4 : scope m a < 4
  · obtain ⟨u3, s3, c3, j3⟩ := step_bcond_taken (ret := ret e) (d := 7168) c2 f2.pc (by decide) i6780
      (by decide) (by rw [cc2]; simp [hs4])
    have core3 := core2.jumpE s3 c3 (good_pev1 A 6780) j3
    have ht : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .error 3 := by
      unfold varTable
      dsimp only
      rw [if_neg hk7, if_pos hs4]
      try rfl
    exact Or.inr ⟨hsc0, Or.inl ⟨ht, (done_err_ev A core3 j3.pc (c := 3) (by simp [refusals])
      (pe_var_err pe hes hne ht)).of_eq (by simp [listA, listB, listC, listD, listE, listF, listG, sp_T0])⟩⟩
  obtain ⟨u3, s3, c3, j3⟩ := step_bcond_next (ret := ret e) c2 f2.pc (by decide) i6780 (by rw [cc2]; simp [hs4])
  have core3 := core2.jumpE s3 c3 (good_pev1 A 6780) j3
  have pe3 := pe2.keep (fun j _ => j3.regs j) j3.mem
  -- 6784: X11 = pos; 6788: X12 = pos + 4
  obtain ⟨u4, s4, c4, r4, g4⟩ := pe_cur he A core3.core pe3 j3.pc (by decide) i6784 rfl (by decide)
  have core4 := core3.regE s4 c4 g4 r4
  have pe4 := pe3.keep (fun j hj => r4.other _ (pe_free hj (by decide))) r4.mem
  obtain ⟨u5, s5, c5, r5⟩ := step_addi (ret := ret e) c4 r4.pc (by decide) i6788 rfl (by decide)
  have core5 := core4.regE s5 c5 (good_pev1 A 6788) r5
  have pe5 := pe4.keep (fun j hj => r5.other _ (pe_free hj (by decide))) r5.mem
  have v12 : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + 4) := by
    rw [r5.val, r4.val, show ((4#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ofNat_add]
  -- 6792: X13 = end
  obtain ⟨u6, s6, c6, r6, g6⟩ := pe_end he A core5.core r5.pc (by decide) i6792 rfl (by decide)
  have core6 := core5.regE s6 c6 g6 r6
  have pe6 := pe5.keep (fun j hj => r6.other _ (pe_free hj (by decide))) r6.mem
  -- 6796, 6800: TRUNCATED
  obtain ⟨u7, s7, c7, f7⟩ := step_cmp (ret := ret e) c6 r6.pc (by decide) i6796
  have core7 := core6.flagE s7 c7 (good_pev1 A 6796) f7
  have pe7 := pe6.keep (fun j _ => f7.regs j) f7.mem
  have p4 : pos m a + 4 < 2 ^ 64 := by omega
  have hi7 : ConditionHolds .HI u7.pstate = decide (endAddr m a < pos m a + 4) := by
    rw [f7.pstate, hi_iff', r6.other 12#5 (by decide), v12, r6.val, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt p4, Nat.mod_eq_of_lt e64]
  by_cases htr : endAddr m a < pos m a + 4
  · obtain ⟨u8, s8, c8, j8⟩ := step_bcond_taken (ret := ret e) (d := 7104) c7 f7.pc (by decide) i6800
      (by decide) (by rw [hi7]; simp [htr])
    have core8 := core7.jumpE s8 c8 (good_pev1 A 6800) j8
    have ht : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .error 5 := by
      unfold varTable
      dsimp only
      rw [if_neg hk7, if_neg hs4, if_pos htr]
      try rfl
    exact Or.inr ⟨hsc0, Or.inr (Or.inl ⟨htr, ht, (done_err_ev A core8 j8.pc (c := 5) (by simp [refusals])
      (pe_var_err pe hes hne ht)).of_eq (by simp [listA, listB, listC, listD, listE, listF, listG, sp_T0])⟩)⟩
  obtain ⟨u8, s8, c8, j8⟩ := step_bcond_next (ret := ret e) c7 f7.pc (by decide) i6800 (by rw [hi7]; simp [htr])
  have core8 := core7.jumpE s8 c8 (good_pev1 A 6800) j8
  have pe8 := pe7.keep (fun j _ => j8.regs j) j8.mem
  have x11 : u8.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by
    rw [j8.regs, f7.regs, r6.other 11#5 (by decide), r5.other 11#5 (by decide), r4.val]
  have x13 : u8.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (endAddr m a) := by rw [j8.regs, f7.regs, r6.val]
  -- 6804: X14 = the first offset `o`
  obtain ⟨rd9, vw9, g9⟩ := pe_word he A c8 (x := pos m a) (le_refl _) (by omega) 6804
  obtain ⟨u9, s9, c9, r9⟩ := step_ldrw_off (ret := ret e) c8 j8.pc (by decide) i6804 rfl (by decide)
    (by rw [x11, BitVec.add_zero]; exact rd9)
  rw [x11, BitVec.add_zero] at s9 r9
  have core9 := core8.regE s9 c9 g9 r9
  have pe9 := pe8.keep (fun j hj => r9.other _ (pe_free hj (by decide))) r9.mem
  have v14 : u9.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (u32At m (pos m a)) := by rw [r9.val]; exact vw9
  have ul := Ssz.Proofs.Reference.DecodeEntry2.u32_lt m (pos m a)
  have ul64 : u32At m (pos m a) < 2 ^ 64 := by omega
  -- 6808, 6812: OFFSET_BELOW_TABLE
  obtain ⟨u10, s10, c10, f10⟩ := step_cmpi (ret := ret e) c9 r9.pc (by decide) i6808
  have core10 := core9.flagE s10 c10 (good_pev1 A 6808) f10
  have pe10 := pe9.keep (fun j _ => f10.regs j) f10.mem
  have cc10 : ConditionHolds .CC u10.pstate = decide (u32At m (pos m a) < 4) := by
    rw [f10.pstate, cc_iff', v14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ul64]; rfl
  by_cases ho4 : u32At m (pos m a) < 4
  · obtain ⟨u11, s11, c11, j11⟩ := step_bcond_taken (ret := ret e) (d := 7184) c10 f10.pc (by decide) i6812
      (by decide) (by rw [cc10]; simp [ho4])
    have core11 := core10.jumpE s11 c11 (good_pev1 A 6812) j11
    have ht : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .error 11 := by
      unfold varTable
      dsimp only
      rw [if_neg hk7, if_neg hs4, if_neg htr, if_pos ho4]
      try rfl
    exact Or.inr ⟨hsc0, Or.inr (Or.inr (Or.inl ⟨ht, (done_err_ev A core11 j11.pc (c := 11) (by simp [refusals])
      (pe_var_err pe hes hne ht)).of_eq (by simp [listA, listB, listC, listD, listE, listF, listG, sp_T0])⟩))⟩
  obtain ⟨u11, s11, c11, j11⟩ := step_bcond_next (ret := ret e) c10 f10.pc (by decide) i6812
    (by rw [cc10]; simp [ho4])
  have core11 := core10.jumpE s11 c11 (good_pev1 A 6812) j11
  have pe11 := pe10.keep (fun j _ => j11.regs j) j11.mem
  have x14 : u11.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (u32At m (pos m a)) := by rw [j11.regs, f10.regs, v14]
  -- 6816, 6820: OFFSET_UNALIGNED
  obtain ⟨u12, s12, c12, f12⟩ := step_tst (ret := ret e) c11 j11.pc (by decide) i6816
  have core12 := core11.flagE s12 c12 (good_pev1 A 6816) f12
  have pe12 := pe11.keep (fun j _ => f12.regs j) f12.mem
  have ne12 : ConditionHolds .NE u12.pstate = decide (u32At m (pos m a) % 4 ≠ 0) := by
    rw [f12.pstate, x14]; exact pe_ne_tst ul64
  by_cases hal : u32At m (pos m a) % 4 ≠ 0
  · obtain ⟨u13, s13, c13, j13⟩ := step_bcond_taken (ret := ret e) (d := 7192) c12 f12.pc (by decide) i6820
      (by decide) (by rw [ne12]; simp [hal])
    have core13 := core12.jumpE s13 c13 (good_pev1 A 6820) j13
    have ht : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .error 10 := by
      unfold varTable
      dsimp only
      rw [if_neg hk7, if_neg hs4, if_neg htr, if_neg ho4, if_pos hal]
      try rfl
    exact Or.inr ⟨hsc0, Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, (done_err_ev A core13 j13.pc (c := 10) (by simp [refusals])
      (pe_var_err pe hes hne ht)).of_eq (by simp [listA, listB, listC, listD, listE, listF, listG, sp_T0])⟩)))⟩
  obtain ⟨u13, s13, c13, j13⟩ := step_bcond_next (ret := ret e) c12 f12.pc (by decide) i6820
    (by rw [ne12]; simp only [ne_eq, Decidable.not_not] at hal; simp [hal])
  have core13 := core12.jumpE s13 c13 (good_pev1 A 6820) j13
  have pe13 := pe12.keep (fun j _ => j13.regs j) j13.mem
  -- 6824, 6828: OFFSET_PAST_SCOPE
  obtain ⟨u14, s14, c14, f14⟩ := step_cmp (ret := ret e) c13 j13.pc (by decide) i6824
  have core14 := core13.flagE s14 c14 (good_pev1 A 6824) f14
  have pe14 := pe13.keep (fun j _ => f14.regs j) f14.mem
  have hi14 : ConditionHolds .HI u14.pstate = decide (scope m a < u32At m (pos m a)) := by
    have x14b : u13.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (u32At m (pos m a)) := by rw [j13.regs, f12.regs, x14]
    rw [f14.pstate, hi_iff', x14b, pe13.regs.x25, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ul64, Nat.mod_eq_of_lt s64]
  by_cases hps : scope m a < u32At m (pos m a)
  · obtain ⟨u15, s15, c15, j15⟩ := step_bcond_taken (ret := ret e) (d := 7200) c14 f14.pc (by decide) i6828
      (by decide) (by rw [hi14]; simp [hps])
    have core15 := core14.jumpE s15 c15 (good_pev1 A 6828) j15
    have ht : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .error 9 := by
      unfold varTable
      dsimp only
      rw [if_neg hk7, if_neg hs4, if_neg htr, if_neg ho4, if_neg hal, if_pos hps]
      try rfl
    exact Or.inr ⟨hsc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, (done_err_ev A core15 j15.pc (c := 9) (by simp [refusals])
      (pe_var_err pe hes hne ht)).of_eq (by simp [listA, listB, listC, listD, listE, listF, listG, sp_T0])⟩))))⟩
  obtain ⟨u15, s15, c15, j15⟩ := step_bcond_next (ret := ret e) c14 f14.pc (by decide) i6828
    (by rw [hi14]; simp [hps])
  have core15 := core14.jumpE s15 c15 (good_pev1 A 6828) j15
  have pe15 := pe14.keep (fun j _ => j15.regs j) j15.mem
  have x14' : u15.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (u32At m (pos m a)) := by
    rw [j15.regs, f14.regs, j13.regs, f12.regs, x14]
  -- 6832: X27 = count = o / 4
  obtain ⟨u16, s16, c16, r16⟩ := step_lsr (ret := ret e) (k := 2) c15 j15.pc (by decide) i6832 (by decide) rfl
    (by decide)
  have core16 := core15.regE s16 c16 (good_pev1 A 6832) r16
  have pe16 := pe15.keep (fun j hj => r16.other _ (pe_free hj (by decide))) r16.mem
  have v27 : u16.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (u32At m (pos m a) / 4) := by
    rw [r16.val, x14']; exact pe_lsr2 ul64
  -- 6836: X10 = length
  obtain ⟨ok17, val17, g17⟩ := node_word he A (c := 8) (by omega) 6836
  obtain ⟨u17, s17, c17, r17⟩ := step_ld (ret := ret e) c16 r16.pc (by decide) i6836 rfl (by decide)
    (by exact core16.core.x20) ok17
  have core17 := core16.regE s17 c17 g17 r17
  have pe17 := pe16.keep (fun j hj => r17.other _ (pe_free hj (by decide))) r17.mem
  have v10 : u17.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).length := by
    rw [r17.val, val17, nd, (node_of he).2.2]; rfl
  -- 6840, 6844: LIMIT
  obtain ⟨u18, s18, c18, f18⟩ := step_cmp (ret := ret e) c17 r17.pc (by decide) i6840
  have core18 := core17.flagE s18 c18 (good_pev1 A 6840) f18
  have pe18 := pe17.keep (fun j _ => f18.regs j) f18.mem
  have q64 : u32At m (pos m a) / 4 < 2 ^ 64 := by omega
  have hi18 : ConditionHolds .HI u18.pstate = decide ((nd m a).length < u32At m (pos m a) / 4) := by
    rw [f18.pstate, hi_iff', r17.other 27#5 (by decide), v27, v10, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt q64, Nat.mod_eq_of_lt (len_lt he)]
  by_cases hlim : (nd m a).length < u32At m (pos m a) / 4
  · obtain ⟨u19, s19, c19, j19⟩ := step_bcond_taken (ret := ret e) (d := 7128) c18 f18.pc (by decide) i6844
      (by decide) (by rw [hi18]; simp [hlim])
    have core19 := core18.jumpE s19 c19 (good_pev1 A 6844) j19
    have ht : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .error 17 := by
      unfold varTable
      dsimp only
      rw [if_neg hk7, if_neg hs4, if_neg htr, if_neg ho4, if_neg hal, if_neg hps, if_pos hlim]
      try rfl
    exact Or.inr ⟨hsc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, (done_err_ev A core19 j19.pc (c := 17) (by simp [refusals])
      (pe_var_err pe hes hne ht)).of_eq (by simp [listA, listB, listC, listD, listE, listF, listG, sp_T0])⟩)))))⟩
  obtain ⟨u19, s19, c19, j19⟩ := step_bcond_next (ret := ret e) c18 f18.pc (by decide) i6844
    (by rw [hi18]; simp [hlim])
  have core19 := core18.jumpE s19 c19 (good_pev1 A 6844) j19
  have pe19 := pe18.keep (fun j _ => j19.regs j) j19.mem
  -- 6848: X12 = pos + o
  obtain ⟨u20, s20, c20, r20⟩ := step_addr (ret := ret e) c19 j19.pc (by decide) i6848 rfl (by decide)
  have core20 := core19.regE s20 c20 (good_pev1 A 6848) r20
  have pe20 := pe19.keep (fun j hj => r20.other _ (pe_free hj (by decide))) r20.mem
  have x11' : u19.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by
    rw [j19.regs, f18.regs, r17.other 11#5 (by decide), r16.other 11#5 (by decide), j15.regs, f14.regs, j13.regs,
      f12.regs, j11.regs, f10.regs, r9.other 11#5 (by decide), x11]
  have v12' : u20.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + u32At m (pos m a)) := by
    rw [r20.val, x11', j19.regs, f18.regs, r17.other 14#5 (by decide), r16.other 14#5 (by decide), x14', ofNat_add]
  -- 6852, 6856: TRUNCATED
  obtain ⟨u21, s21, c21, f21⟩ := step_cmp (ret := ret e) c20 r20.pc (by decide) i6852
  have core21 := core20.flagE s21 c21 (good_pev1 A 6852) f21
  have pe21 := pe20.keep (fun j _ => f21.regs j) f21.mem
  have po : pos m a + u32At m (pos m a) < 2 ^ 64 := by omega
  have hi21 : ConditionHolds .HI u21.pstate = decide (endAddr m a < pos m a + u32At m (pos m a)) := by
    rw [f21.pstate, hi_iff', v12', r20.other 13#5 (by decide), j19.regs, f18.regs, r17.other 13#5 (by decide),
      r16.other 13#5 (by decide), j15.regs, f14.regs, j13.regs, f12.regs, j11.regs, f10.regs,
      r9.other 13#5 (by decide), x13, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt po,
      Nat.mod_eq_of_lt e64]
  by_cases htr2 : endAddr m a < pos m a + u32At m (pos m a)
  · obtain ⟨u22, s22, c22, j22⟩ := step_bcond_taken (ret := ret e) (d := 7104) c21 f21.pc (by decide) i6856
      (by decide) (by rw [hi21]; simp [htr2])
    have core22 := core21.jumpE s22 c22 (good_pev1 A 6856) j22
    have ht : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .error 5 := by
      unfold varTable
      dsimp only
      rw [if_neg hk7, if_neg hs4, if_neg htr, if_neg ho4, if_neg hal, if_neg hps, if_neg hlim, if_pos htr2]
      try rfl
    exact Or.inr ⟨hsc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨htr, ht, (done_err_ev A core22 j22.pc (c := 5) (by simp [refusals])
      (pe_var_err pe hes hne ht)).of_eq (by simp [listA, listB, listC, listD, listE, listF, listG, sp_T0])⟩))))))⟩
  obtain ⟨u22, s22, c22, j22⟩ := step_bcond_next (ret := ret e) c21 f21.pc (by decide) i6856
    (by rw [hi21]; simp [htr2])
  have core22 := core21.jumpE s22 c22 (good_pev1 A 6856) j22
  have ht : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok (u32At m (pos m a) / 4) := by
    unfold varTable
    dsimp only
    rw [if_neg hk7, if_neg hs4, if_neg htr, if_neg ho4, if_neg hal, if_neg hps, if_neg hlim, if_neg htr2]
  refine Or.inr ⟨hsc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, u22,
    ⟨Acc.of_eq (by simp [listA, listB, listC, listD, listE, listF, listG, sp_T0]) core22,
      j22.pc, pe21.keep (fun j _ => j22.regs j) j22.mem⟩, ?_, ?_⟩))))))⟩
  · rw [j22.regs, f21.regs, r20.other 27#5 (by decide), j19.regs, f18.regs, r17.other 27#5 (by decide), v27]
  · rw [j22.regs, f21.regs, r20.other 11#5 (by decide), x11']

end Ssz.ARM64.ssz_decode_value.Pub
