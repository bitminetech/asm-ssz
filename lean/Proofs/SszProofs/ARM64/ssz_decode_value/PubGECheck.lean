import SszProofs.ARM64.ssz_decode_value.PubGEHead
import SszProofs.ARM64.ssz_decode_value.PubGE5

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (pev)
open Ssz.Reference (DState u32At checkOffsets)
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def chkFrontEv (base sp : BitVec 64) (pos k : Nat) : List Event :=
  [pev base 6864 sp, pev base 6868 sp, bev base 6872 sp false (BitVec.ofNat 64 (pos + 4 * k)) 4,
    pev base 6876 sp, pev base 6880 sp, pev base 6884 sp]

def chkLastEv (base sp : BitVec 64) : List Event := [pev base 6908 sp, pev base 6912 sp]

def chkNextEv (base sp : BitVec 64) (pos k : Nat) : List Event :=
  [bev base 6888 sp false (BitVec.ofNat 64 (pos + 4 * (k + 1))) 4, pev base 6892 sp, pev base 6896 sp]

/-- One offset-table check, with both its exact events and the next loop invariant. -/
theorem chk_turn_trace {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    {r b : Nat} {stp : DState} {count k : Nat} (hes : (en m a).sszSize = 0)
    (hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0))
    (htab : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count) (hk : k < count)
    {u : State} {evs : List Event} (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 6864)
    (pe : PEAt m a u r b stp) (x10 : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 k)
    (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count) (x11 : u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a))
    (hpre : (List.range k).foldlM (chkF m (pos m a) (scope m a) count) () = .ok ()) :
    let sp := (T0 e).sp
    let L := chkFrontEv e.base sp (pos m a) k
    let turn := chkF m (pos m a) (scope m a) count () k
    (count ≤ k + 1 ∧ turn = .error 9 ∧ ErrOut e m a u evs (L ++ chkLastEv e.base sp ++ [pev e.base 7200 sp, pev e.base 7204 sp]) 9) ∨
    (count ≤ k + 1 ∧ turn = .ok () ∧ ∃ v, EHeadAt e m a u v evs (L ++ chkLastEv e.base sp) 6916 r b stp ∧
      checkOffsets m (pos m a) (scope m a) count = .ok () ∧
      v.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count ∧ v.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a)) ∨
    (¬ count ≤ k + 1 ∧ turn = .error 8 ∧ ErrOut e m a u evs (L ++ chkNextEv e.base sp (pos m a) k ++ [pev e.base 7208 sp]) 8) ∨
    (¬ count ≤ k + 1 ∧ turn = .ok () ∧ ∃ v, EHeadAt e m a u v evs (L ++ chkNextEv e.base sp (pos m a) k ++
      [pev e.base 6900 sp, pev e.base 6904 sp]) 6864 r b stp ∧
      v.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (k + 1) ∧ v.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count ∧
      v.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) ∧
      (List.range (k + 1)).foldlM (chkF m (pos m a) (scope m a) count) () = .ok ()) := by
  have acc := Acc.start core
  obtain ⟨fit, fsc⟩ := pe_tab_fit htab
  have scl := pe_scope_lt he pe.part
  have e63 := pe_e63 he
  have ppe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have k64 : k + 1 < 2 ^ 64 := by omega
  have c64 : count < 2 ^ 64 := by omega
  have s64 : scope m a < 2 ^ 64 := by omega
  -- 6864, 6868
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (by decide) i6864
  have core1 := acc.flagE s1 c1 (good_pev1 A 6864) f1
  have cs1 : ConditionHolds .CS u1.pstate = false := by
    rw [f1.pstate, cs_iff', x10, x27, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt c64]
    exact decide_eq_false (by omega)
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i6868 cs1
  have core2 := core1.jumpE s2 c2 (good_pev1 A 6868) j2
  have pe2 := (pe.keep (fun j _ => f1.regs j) f1.mem).keep (fun j _ => j2.regs j) j2.mem
  have x10b : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 k := by rw [j2.regs, f1.regs, x10]
  have x11b : u2.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by rw [j2.regs, f1.regs, x11]
  have x27b : u2.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count := by rw [j2.regs, f1.regs, x27]
  -- 6872: X12 = the offset of entry k
  obtain ⟨rd3, vw3, g3⟩ := pe_word he A c2 (x := pos m a + 4 * k) (by omega) (by omega) 6872
  have ad3 : u2.readReg64 (.gpr 11#5) + u2.readReg64 (.gpr 10#5) <<< 2 = BitVec.ofNat 64 (pos m a + 4 * k) := by
    rw [x11b, x10b]; exact pe_reg4 (by omega)
  obtain ⟨u3, s3, c3, r3⟩ := step_ldrw_reg (ret := ret e) c2 j2.pc (by decide) i6872 rfl (by decide)
    (by rw [ad3]; exact rd3)
  rw [ad3] at s3 r3
  have core3 := core2.regE s3 c3 g3 r3
  have pe3 := pe2.keep (fun j hj => r3.other _ (pe_free hj (by decide))) r3.mem
  have v12 : u3.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (u32At m (pos m a + 4 * k)) := by rw [r3.val]; exact vw3
  have ul := Ssz.Proofs.Reference.DecodeEntry2.u32_lt m (pos m a + 4 * k)
  have ul64 : u32At m (pos m a + 4 * k) < 2 ^ 64 := by omega
  -- 6876: X13 = k + 1
  obtain ⟨u4, s4, c4, r4⟩ := step_addi (ret := ret e) c3 r3.pc (by decide) i6876 rfl (by decide)
  have core4 := core3.regE s4 c4 (good_pev1 A 6876) r4
  have pe4 := pe3.keep (fun j hj => r4.other _ (pe_free hj (by decide))) r4.mem
  have v13 : u4.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (k + 1) := by
    rw [r4.val, r3.other 10#5 (by decide), x10b, show ((1#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ofNat_add]
  -- 6880, 6884
  obtain ⟨u5, s5, c5, f5⟩ := step_cmp (ret := ret e) c4 r4.pc (by decide) i6880
  have core5 := core4.flagE s5 c5 (good_pev1 A 6880) f5
  have pe5 := pe4.keep (fun j _ => f5.regs j) f5.mem
  have cs5 : ConditionHolds .CS u5.pstate = decide (count ≤ k + 1) := by
    rw [f5.pstate, cs_iff', v13, r4.other 27#5 (by decide), r3.other 27#5 (by decide), x27b, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt k64, Nat.mod_eq_of_lt c64]
  have x12c : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (u32At m (pos m a + 4 * k)) := by
    rw [f5.regs, r4.other 12#5 (by decide), v12]
  by_cases hlast : count ≤ k + 1
  · -- 6908, 6912: the last offset against the scope
    obtain ⟨u6, s6, c6, j6⟩ := step_bcond_taken (ret := ret e) (d := 6908) c5 f5.pc (by decide) i6884 (by decide)
      (by rw [cs5]; exact decide_eq_true hlast)
    have core6 := core5.jumpE s6 c6 (good_pev1 A 6884) j6
    have pe6 := pe5.keep (fun j _ => j6.regs j) j6.mem
    obtain ⟨u7, s7, c7, f7⟩ := step_cmp (ret := ret e) c6 j6.pc (by decide) i6908
    have core7 := core6.flagE s7 c7 (good_pev1 A 6908) f7
    have cc7 : ConditionHolds .CC u7.pstate = decide (scope m a < u32At m (pos m a + 4 * k)) := by
      rw [f7.pstate, cc_iff', pe6.regs.x25, j6.regs, x12c, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt s64, Nat.mod_eq_of_lt ul64]
    have hf : chkF m (pos m a) (scope m a) count () k =
        if scope m a < u32At m (pos m a + 4 * k) then .error 9 else .ok () := by
      unfold chkF; rw [if_neg (by omega)]; rfl
    by_cases hps : scope m a < u32At m (pos m a + 4 * k)
    · obtain ⟨u8, s8, c8, j8⟩ := step_bcond_taken (ret := ret e) (d := 7200) c7 f7.pc (by decide) i6912
        (by decide) (by rw [cc7]; exact decide_eq_true hps)
      have core8 := core7.jumpE s8 c8 (good_pev1 A 6912) j8
      refine Or.inl ⟨hlast, by rw [hf, if_pos hps], (done_err_ev A core8 j8.pc (c := 9) (by simp [refusals]) (pe_chk_err pe hes hne htab ?_)).of_eq
        (by simp [chkFrontEv, chkLastEv, sp_T0])⟩
      rw [chk_eq]; exact chk_err hk hpre (by rw [hf, if_pos hps])
    · obtain ⟨u8, s8, c8, j8⟩ := step_bcond_next (ret := ret e) c7 f7.pc (by decide) i6912
        (by rw [cc7]; exact decide_eq_false hps)
      have core8 := core7.jumpE s8 c8 (good_pev1 A 6912) j8
      have hcnt : count = k + 1 := by omega
      refine Or.inr (Or.inl ⟨hlast, by rw [hf, if_neg hps], u8, ⟨Acc.of_eq (by simp [chkFrontEv, chkLastEv, sp_T0]) core8, j8.pc,
        (pe6.keep (fun j _ => f7.regs j) f7.mem).keep (fun j _ => j8.regs j) j8.mem⟩, ?_, ?_, ?_⟩)
      · have hr : List.range count = List.range (k + 1) := by rw [hcnt]
        rw [chk_eq, hr, chk_succ hpre, hf, if_neg hps]
      · rw [j8.regs, f7.regs, j6.regs, f5.regs, r4.other 27#5 (by decide), r3.other 27#5 (by decide), x27b]
      · rw [j8.regs, f7.regs, j6.regs, f5.regs, r4.other 11#5 (by decide), r3.other 11#5 (by decide), x11b]
  -- 6888: X14 = the offset of entry k + 1
  obtain ⟨u6, s6, c6, j6⟩ := step_bcond_next (ret := ret e) c5 f5.pc (by decide) i6884
    (by rw [cs5]; exact decide_eq_false hlast)
  have core6 := core5.jumpE s6 c6 (good_pev1 A 6884) j6
  have pe6 := pe5.keep (fun j _ => j6.regs j) j6.mem
  obtain ⟨rd7, vw7, g7⟩ := pe_word he A c6 (x := pos m a + 4 * (k + 1)) (by omega) (by omega) 6888
  have ad7 : u6.readReg64 (.gpr 11#5) + u6.readReg64 (.gpr 13#5) <<< 2 =
      BitVec.ofNat 64 (pos m a + 4 * (k + 1)) := by
    have x11c : u6.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by
      rw [j6.regs, f5.regs, r4.other 11#5 (by decide), r3.other 11#5 (by decide), x11b]
    have x13c : u6.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (k + 1) := by rw [j6.regs, f5.regs, v13]
    rw [x11c, x13c]
    exact pe_reg4 (by omega)
  obtain ⟨u7, s7, c7, r7⟩ := step_ldrw_reg (ret := ret e) c6 j6.pc (by decide) i6888 rfl (by decide)
    (by rw [ad7]; exact rd7)
  rw [ad7] at s7 r7
  have core7 := core6.regE s7 c7 g7 r7
  have pe7 := pe6.keep (fun j hj => r7.other _ (pe_free hj (by decide))) r7.mem
  have ul' := Ssz.Proofs.Reference.DecodeEntry2.u32_lt m (pos m a + 4 * (k + 1))
  -- 6892, 6896: OFFSET_UNORDERED
  obtain ⟨u8, s8, c8, f8⟩ := step_cmp (ret := ret e) c7 r7.pc (by decide) i6892
  have core8 := core7.flagE s8 c8 (good_pev1 A 6892) f8
  have cc8 : ConditionHolds .CC u8.pstate =
      decide (u32At m (pos m a + 4 * (k + 1)) < u32At m (pos m a + 4 * k)) := by
    rw [f8.pstate, cc_iff', r7.val, vw7, r7.other 12#5 (by decide), j6.regs, x12c, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : u32At m (pos m a + 4 * (k + 1)) < 2 ^ 64),
      Nat.mod_eq_of_lt ul64]
  have hf : chkF m (pos m a) (scope m a) count () k =
      if u32At m (pos m a + 4 * (k + 1)) < u32At m (pos m a + 4 * k) then .error 8 else .ok () := by
    unfold chkF; rw [if_pos (by omega)]; rfl
  by_cases hun : u32At m (pos m a + 4 * (k + 1)) < u32At m (pos m a + 4 * k)
  · obtain ⟨u9, s9, c9, j9⟩ := step_bcond_taken (ret := ret e) (d := 7208) c8 f8.pc (by decide) i6896
      (by decide) (by rw [cc8]; exact decide_eq_true hun)
    have core9 := core8.jumpE s9 c9 (good_pev1 A 6896) j9
    refine Or.inr (Or.inr (Or.inl ⟨hlast, by rw [hf, if_pos hun], (done_unordered_ev A core9 j9.pc (pe_chk_err pe hes hne htab ?_)).of_eq
      (by simp [chkFrontEv, chkNextEv, sp_T0])⟩))
    rw [chk_eq]; exact chk_err hk hpre (by rw [hf, if_pos hun])
  obtain ⟨u9, s9, c9, j9⟩ := step_bcond_next (ret := ret e) c8 f8.pc (by decide) i6896
    (by rw [cc8]; exact decide_eq_false hun)
  have core9 := core8.jumpE s9 c9 (good_pev1 A 6896) j9
  -- 6900: X10 = k + 1; 6904: back to 6864
  obtain ⟨u10, s10, c10, r10⟩ := step_mov (ret := ret e) c9 j9.pc (by decide) i6900 rfl (by decide)
  have core10 := core9.regE s10 c10 (good_pev1 A 6900) r10
  obtain ⟨u11, s11, c11, j11⟩ := step_b (ret := ret e) (d := 6864) c10 r10.pc (by decide) i6904 (by decide)
  have core11 := core10.jumpE s11 c11 (good_pev1 A 6904) j11
  refine Or.inr (Or.inr (Or.inr ⟨hlast, by rw [hf, if_neg hun], u11, ⟨Acc.of_eq (by simp [chkFrontEv, chkNextEv, sp_T0]) core11, j11.pc,
    ((pe7.keep (fun j _ => f8.regs j) f8.mem).keep (fun j _ => j9.regs j) j9.mem).keep
      (fun j hj => r10.other _ (pe_free hj (by decide))) r10.mem |>.keep (fun j _ => j11.regs j) j11.mem⟩,
    ?_, ?_, ?_, ?_⟩))
  · rw [j11.regs, r10.val, j9.regs, f8.regs, r7.other 13#5 (by decide), j6.regs, f5.regs, v13]
  · rw [j11.regs, r10.other 27#5 (by decide), j9.regs, f8.regs, r7.other 27#5 (by decide), j6.regs, f5.regs,
      r4.other 27#5 (by decide), r3.other 27#5 (by decide), x27b]
  · rw [j11.regs, r10.other 11#5 (by decide), j9.regs, f8.regs, r7.other 11#5 (by decide), j6.regs, f5.regs,
      r4.other 11#5 (by decide), r3.other 11#5 (by decide), x11b]
  · rw [chk_succ hpre, hf, if_neg hun]

/-- Both runs check the same offsets and either refuse alike or start the child loop. -/
theorem chk_loop_pair {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a) (J : J288P e₁ e₂ m₁ m₂ a)
    {r b count : Nat} {stp : DState} (hes₁ : (en m₁ a).sszSize = 0) (hes₂ : (en m₂ a).sszSize = 0)
    (hne₁ : ¬((nd m₁ a).kind ≠ Ssz.Layout.kindVector ∧ scope m₁ a = 0))
    (hne₂ : ¬((nd m₂ a).kind ≠ Ssz.Layout.kindVector ∧ scope m₂ a = 0))
    (tab₁ : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) (pos m₁ a) = .ok count)
    (tab₂ : varTable m₂ (nd m₂ a) (scope m₂ a) (endAddr m₂ a) (pos m₂ a) = .ok count) :
    ∀ remaining k u₁ evs₁ u₂ evs₂, count - k = remaining → k ≤ count →
      Core e₁ m₁ a u₁ evs₁ → Core e₂ m₂ a u₂ evs₂ →
      u₁.pc = e₁.base + BitVec.ofNat 64 6864 → u₂.pc = e₂.base + BitVec.ofNat 64 6864 →
      PEAt m₁ a u₁ r b stp → PEAt m₂ a u₂ r b stp →
      u₁.readReg64 (.gpr 10#5) = BitVec.ofNat 64 k → u₂.readReg64 (.gpr 10#5) = BitVec.ofNat 64 k →
      u₁.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count → u₂.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count →
      u₁.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m₁ a) →
      u₂.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m₂ a) →
      (List.range k).foldlM (chkF m₁ (pos m₁ a) (scope m₁ a) count) () = .ok () →
      (List.range k).foldlM (chkF m₂ (pos m₂ a) (scope m₂ a) count) () = .ok () →
      RestTwo e₁ e₂ u₁ u₂ := by
  have ra := refAgree_of_pr pr
  have hsp := pge_T0 pr
  intro remaining
  induction remaining with
  | zero =>
    intro k u₁ evs₁ u₂ evs₂ hn hle c₁ c₂ pc₁ pc₂ pe₁ pe₂ q₁ q₂ k₁ k₂ p₁ p₂ h₁ h₂
    have hk : k = count := by omega
    subst hk
    obtain ⟨v₁, sg₁, cx₁, f₁⟩ := step_cmp (ret := ret e₁) c₁.ctx pc₁ (by decide) i6864
    obtain ⟨v₂, sg₂, cx₂, f₂⟩ := step_cmp (ret := ret e₂) c₂.ctx pc₂ (by decide) i6864
    have a₁ := (Acc.start c₁).flagE sg₁ cx₁ (good_pev1 pr.A₁ 6864) f₁
    have a₂ := (Acc.start c₂).flagE sg₂ cx₂ (good_pev1 pr.A₂ 6864) f₂
    have z₁ : ConditionHolds .CS v₁.pstate = true := by rw [f₁.pstate, cs_iff', q₁, k₁]; exact decide_eq_true (le_refl _)
    have z₂ : ConditionHolds .CS v₂.pstate = true := by rw [f₂.pstate, cs_iff', q₂, k₂]; exact decide_eq_true (le_refl _)
    obtain ⟨w₁, sw₁, cw₁, j₁⟩ := step_bcond_taken (ret := ret e₁) (d := 6916) cx₁ f₁.pc (by decide) i6868 (by decide) z₁
    obtain ⟨w₂, sw₂, cw₂, j₂⟩ := step_bcond_taken (ret := ret e₂) (d := 6916) cx₂ f₂.pc (by decide) i6868 (by decide) z₂
    have b₁ := a₁.jumpE sw₁ cw₁ (good_pev1 pr.A₁ 6868) j₁
    have b₂ := a₂.jumpE sw₂ cw₂ (good_pev1 pr.A₂ 6868) j₂
    refine (two_of_pr b₁.seg b₂.seg (by rw [pr.base, hsp])).rest ?_
    exact pe6916_pair pr ihp J b₁.core b₂.core j₁.pc j₂.pc
      ((pe₁.keep (fun j _ => f₁.regs j) f₁.mem).keep (fun j _ => j₁.regs j) j₁.mem)
      ((pe₂.keep (fun j _ => f₂.regs j) f₂.mem).keep (fun j _ => j₂.regs j) j₂.mem)
      hes₁ hne₁ tab₁ tab₂ (by rw [chk_eq]; exact h₁) (by rw [chk_eq]; exact h₂)
      (by rw [j₁.regs, f₁.regs, k₁]) (by rw [j₂.regs, f₂.regs, k₂])
      (by rw [j₁.regs, f₁.regs, p₁]) (by rw [j₂.regs, f₂.regs, p₂])
  | succ n ih =>
    intro k u₁ evs₁ u₂ evs₂ hn hle c₁ c₂ pc₁ pc₂ pe₁ pe₂ q₁ q₂ k₁ k₂ p₁ p₂ h₁ h₂
    have hk : k < count := by omega
    have offEq (j : Nat) (hj : j < count) :
        u32At m₂ (pos m₂ a + 4 * j) = u32At m₁ (pos m₁ a + 4 * j) := by
      rw [ra.pos]
      exact e_offset_agree pr (by omega) (by have := (pe_tab_fit tab₁).1; omega)
    have stepEq : chkF m₂ (pos m₂ a) (scope m₂ a) count () k = chkF m₁ (pos m₁ a) (scope m₁ a) count () k := by
      unfold chkF
      by_cases h : k + 1 < count
      · rw [if_pos h, if_pos h, offEq (k + 1) h, offEq k hk]
      · rw [if_neg h, if_neg h, ra.scope, offEq k hk]
    have o₁ := chk_turn_trace pr.he₁ pr.A₁ hes₁ hne₁ tab₁ hk c₁ pc₁ pe₁ q₁ k₁ p₁ h₁
    have o₂ := chk_turn_trace pr.he₂ pr.A₂ hes₂ hne₂ tab₂ hk c₂ pc₂ pe₂ q₂ k₂ p₂ h₂
    dsimp only at o₁ o₂
    rcases o₁ with ⟨h, z, d₁⟩ | ⟨h, z, w₁, a₁, chk₁, t₁, p₁'⟩ | ⟨h, z, d₁⟩ |
      ⟨h, z, w₁, a₁, q₁', t₁, p₁', pre₁⟩
    · rcases o₂ with ⟨_, _, d₂⟩ | ⟨_, z₂, _⟩ | ⟨h₂, _⟩ | ⟨h₂, _⟩
      · exact pair_err tail_err_n pr d₁ d₂ (by rw [pr.base, hsp, ra.pos])
      · rw [stepEq, z] at z₂; cases z₂
      all_goals exact (h₂ h).elim
    · rcases o₂ with ⟨_, z₂, _⟩ | ⟨_, _, w₂, a₂, chk₂, t₂, p₂'⟩ | ⟨h₂, _⟩ | ⟨h₂, _⟩
      · rw [stepEq, z] at z₂; cases z₂
      · exact (two_of_pr a₁.trace.seg a₂.trace.seg (by rw [pr.base, hsp, ra.pos])).rest
          (pe6916_pair pr ihp J a₁.trace.core a₂.trace.core a₁.pc a₂.pc a₁.facts a₂.facts
            hes₁ hne₁ tab₁ tab₂ chk₁ chk₂ t₁ t₂ p₁' p₂')
      all_goals exact (h₂ h).elim
    · rcases o₂ with ⟨h₂, _⟩ | ⟨h₂, _⟩ | ⟨_, _, d₂⟩ | ⟨_, z₂, _⟩
      · exact (h h₂).elim
      · exact (h h₂).elim
      · exact pair_err tail_err_n pr d₁ d₂ (by rw [pr.base, hsp, ra.pos])
      · rw [stepEq, z] at z₂; cases z₂
    · rcases o₂ with ⟨h₂, _⟩ | ⟨h₂, _⟩ | ⟨_, z₂, _⟩ | ⟨_, _, w₂, a₂, q₂', t₂, p₂', pre₂⟩
      · exact (h h₂).elim
      · exact (h h₂).elim
      · rw [stepEq, z] at z₂; cases z₂
      · exact (two_of_pr a₁.trace.seg a₂.trace.seg (by rw [pr.base, hsp, ra.pos])).rest
          (ih (k + 1) w₁ _ w₂ _ (by omega) (by omega) a₁.trace.core a₂.trace.core a₁.pc a₂.pc
            a₁.facts a₂.facts q₁' q₂' t₁ t₂ p₁' p₂' pre₁ pre₂)

end Ssz.ARM64.ssz_decode_value.Pub
