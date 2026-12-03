import SszProofs.ARM64.ssz_decode_value.PathE1

/-!
Group (e), label 50: `pe_head : J50` from `PE55`, `PE2860` and `PEVar`.

2808 to 2824 load the element node (X26) and its `ssz_size` (X10); 2828 goes to label 60
when it is 0. For fixed size elements: 2832 goes to label 55 when the scope is 0; 2836 and
2840 compute `count = scope / ssz_size` and the remainder, 2844 refuses a remainder
(`SCOPE_UNDIVIDED`), 2848 to 2856 refuse `count > length` (`LIMIT`); then 2860.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags RegOut FlagOut JumpOut)
open Ssz.Layout (u64At)
open Ssz.Reference (DState DecChild decStep decFinish decPart decElems nodeRec partRefWrite)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem pe_rr (t : State) (r : Reg) : t.readReg .W64 r = t.readReg64 r := rfl

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem len_lt (he : entry m a) : (nd m a).length < 2 ^ 64 := by
  rw [nd, (node_of he).2.2]; exact u64_lt m _

theorem pe_head (hB : ∀ m a, 2 ^ 72 ≤ stB m a) (he : entry m a) (A : Adm e m a) (j55 : PE55 stB e m a) (j60 : PE2860 stB e m a)
    (jv : PEVar stB e m a) : J50 stB e m a := by
  intro u evs r b stp core hl pc hP hk1 hk2 hk3 pr cur
  have hseq := pe_seq he hP hk1 hk2 hk3
  have hwk := pe_walk hP hk1 hk2 hk3
  have hEl := pe_elem he hseq
  have hB := hB m a
  -- 2808: X11 = the element number
  obtain ⟨ok1, val1, g1⟩ := node_word he A (c := 16) (by omega) 2808
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret e) core.ctx pc (by decide) i2808 rfl (by decide) core.x20 ok1
  have core1 := core.reg s1 c1 g1 r1
  have v11 : u1.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (nd m a).element := by
    rw [r1.val, val1, nd, (node_of he).2.2]; rfl
  -- 2812: X16 = the nodes table
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have rc : ∀ q, Ssz.Layout.Within (a.ctx + 0) 8 q → RdV m a q := fun q hq =>
    Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  have ok2 := rdok he A (x := a.ctx + 0) (by omega) rc
  have v2 := rd_val0 A (x := a.ctx + 0) (by omega) rc
  have g2 := good_rd A (x := a.ctx + 0) (by omega) rc 2812
  rw [← ofNat_add] at ok2 v2 g2
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret e) c1 r1.pc (by decide) i2812 rfl (by decide)
    (by rw [r1.other 19#5 (by decide)]; exact core.x19) ok2
  have core2 := core1.reg s2 c2 g2 r2
  have v16 : u2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 ((D m a).base + (D m a).nodesOffset) := by
    rw [r2.val, v2]
    have h2 : Ssz.Layout.ctxNodes m a.ctx = a.desc + (Ssz.Layout.descriptorAt m a.desc).nodesOffset := he.1.2.2.2.1
    unfold Ssz.Layout.ctxNodes at h2
    rw [Nat.add_zero, h2]; rfl
  -- 2816, 2820: X26 = the element node
  obtain ⟨u3, s3, c3, r3⟩ := step_movz (ret := ret e) c2 r2.pc (by decide) i2816 rfl (by decide)
  have core3 := core2.reg s3 c3 (good_pev1 A 2816) r3
  obtain ⟨u4, s4, c4, r4⟩ := step_madd (ret := ret e) c3 r3.pc (by decide) i2820 rfl (by decide)
  have core4 := core3.reg s4 c4 (good_pev1 A 2820) r4
  have v26 : u4.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element) := by
    rw [r4.val, r3.other 16#5 (by decide), v16, r3.other 11#5 (by decide), r2.other 11#5 (by decide), v11, r3.val]
    exact pe_naddr _
  -- 2824: X10 = the element's `ssz_size`
  obtain ⟨nf, nr⟩ := node_bytes he _ hEl 24 (by omega)
  have ok5 := rdok he A nf nr
  have v5 := rd_val0 A nf nr
  have g5 := good_rd A nf nr 2824
  rw [← ofNat_add] at ok5 v5 g5
  obtain ⟨u5, s5, c5, r5⟩ := step_ld (ret := ret e) c4 r4.pc (by decide) i2824 rfl (by decide) v26 ok5
  have core5 := core4.reg s5 c5 g5 r5
  have v10 : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (en m a).sszSize := by rw [r5.val, v5]; rfl
  have m5 : u5.mem = u.mem := by rw [r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
  have k5 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 16#5 → j ≠ 17#5 → j ≠ 26#5 →
      u5.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j a1 a2 a3 a4 a5 => by
    rw [r5.other _ a1, r4.other _ a5, r3.other _ a4, r2.other _ a3, r1.other _ a2]
  have pe5 : PEAt m a u5 r b stp :=
    ⟨hP, hwk, hseq,
      ⟨by rw [k5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact pr.x22,
        by rw [k5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact pr.x23,
        by rw [k5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact pr.x24,
        by rw [k5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact pr.x25⟩,
      by rw [r5.other 26#5 (by decide)]; exact v26, cur.mem_eq m5⟩
  have esl := pe_ess_lt he hseq
  -- 2828: label 60 when the element has variable size
  by_cases hes : (en m a).sszSize = 0
  · obtain ⟨u6, s6, c6, j6⟩ := step_cbz_taken (ret := ret e) (d := 3004) c5 r5.pc (by decide) i2828 (by decide)
      (by rw [v10, hes])
    have core6 := core5.jump s6 c6 (good_pev1 A 2828) j6
    exact jv u6 _ r b stp core6 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j6.pc
      (pe5.keep (fun j _ => j6.regs j) j6.mem) hes
  obtain ⟨u6, s6, c6, j6⟩ := step_cbz_next (ret := ret e) c5 r5.pc (by decide) i2828
    (by rw [v10]; intro h; exact hes ((ofNat_eq_iff (by omega) (by decide)).mp h))
  have core6 := core5.jump s6 c6 (good_pev1 A 2828) j6
  have pe6 := pe5.keep (fun j _ => j6.regs j) j6.mem
  have scl := pe_scope_lt he hP
  -- 2832: label 55 when the scope is 0
  by_cases hsc0 : scope m a = 0
  · obtain ⟨u7, s7, c7, j7⟩ := step_cbz_taken (ret := ret e) (d := 2976) c6 j6.pc (by decide) i2832 (by decide)
      (by rw [pe6.regs.x25, hsc0])
    have core7 := core6.jump s7 c7 (good_pev1 A 2832) j7
    refine j55 u7 _ r b stp core7 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j7.pc
      (pe6.keep (fun j _ => j7.regs j) j7.mem) ?_
    unfold decElems
    simp only [hes, hsc0, ne_eq, not_false_eq_true, ↓reduceIte]
  obtain ⟨u7, s7, c7, j7⟩ := step_cbz_next (ret := ret e) c6 j6.pc (by decide) i2832
    (by rw [pe6.regs.x25]; intro h; exact hsc0 ((ofNat_eq_iff (by omega) (by decide)).mp h))
  have core7 := core6.jump s7 c7 (good_pev1 A 2832) j7
  have pe7 := pe6.keep (fun j _ => j7.regs j) j7.mem
  have x10' : u7.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (en m a).sszSize := by rw [j7.regs, j6.regs, v10]
  -- 2836: X27 = count
  obtain ⟨u8, s8, c8, r8⟩ := step_udiv (ret := ret e) c7 j7.pc (by decide) i2836 rfl (by decide)
  have core8 := core7.reg s8 c8 (good_pev1 A 2836) r8
  have v27 : u8.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (scope m a / (en m a).sszSize) := by
    rw [r8.val, x10', pe7.regs.x25]; exact pe_udiv (by omega) (by omega) hes
  have pe8 := pe7.keep (fun j hj => r8.other _ (pe_free hj (by decide))) r8.mem
  -- 2840: X11 = the remainder
  obtain ⟨u9, s9, c9, r9⟩ := step_msub (ret := ret e) c8 r8.pc (by decide) i2840 rfl (by decide)
  have core9 := core8.reg s9 c9 (good_pev1 A 2840) r9
  have v11' : u9.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (scope m a % (en m a).sszSize) := by
    rw [r9.val, v27, r8.other 10#5 (by decide), x10', pe8.regs.x25]; exact pe_msub (by omega) (by omega)
  have pe9 := pe8.keep (fun j hj => r9.other _ (pe_free hj (by decide))) r9.mem
  have rml : scope m a % (en m a).sszSize < 2 ^ 64 := lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  -- 2844: SCOPE_UNDIVIDED
  by_cases hdiv : scope m a % (en m a).sszSize = 0
  rotate_left
  · obtain ⟨u10, s10, c10, j10⟩ := step_cbnz_taken (ret := ret e) (d := 3452) c9 r9.pc (by decide) i2844
      (by decide) (by rw [pe_rr, v11']; intro h; exact hdiv ((ofNat_eq_iff rml (by decide)).mp h))
    have core10 := core9.jump s10 c10 (good_pev1 A 2844) j10
    refine done_err A core10 j10.pc (c := 4) (by simp [refusals]) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [wv_eq, hwk]; unfold decElems
    simp only [hes, hsc0, hdiv, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
  obtain ⟨u10, s10, c10, j10⟩ := step_cbnz_next (ret := ret e) c9 r9.pc (by decide) i2844
    (by rw [pe_rr, v11', hdiv])
  have core10 := core9.jump s10 c10 (good_pev1 A 2844) j10
  have pe10 := pe9.keep (fun j _ => j10.regs j) j10.mem
  -- 2848: X12 = length
  obtain ⟨ok11, val11, g11⟩ := node_word he A (c := 8) (by omega) 2848
  obtain ⟨u11, s11, c11, r11⟩ := step_ld (ret := ret e) c10 j10.pc (by decide) i2848 rfl (by decide)
    core10.x20 ok11
  have core11 := core10.reg s11 c11 g11 r11
  have v12 : u11.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (nd m a).length := by
    rw [r11.val, val11, nd, (node_of he).2.2]; rfl
  have pe11 := pe10.keep (fun j hj => r11.other _ (pe_free hj (by decide))) r11.mem
  -- 2852, 2856: LIMIT
  obtain ⟨u12, s12, c12, f12⟩ := step_cmp (ret := ret e) c11 r11.pc (by decide) i2852
  have core12 := core11.flag s12 c12 (good_pev1 A 2852) f12
  have pe12 := pe11.keep (fun j _ => f12.regs j) f12.mem
  have cnl : scope m a / (en m a).sszSize < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have x27' : u11.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (scope m a / (en m a).sszSize) := by
    rw [r11.other 27#5 (by decide), j10.regs, r9.other 27#5 (by decide), v27]
  have hi : ConditionHolds .HI u12.pstate = decide ((nd m a).length < scope m a / (en m a).sszSize) := by
    rw [f12.pstate, hi_iff', x27', v12, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cnl,
      Nat.mod_eq_of_lt (len_lt he)]
  by_cases hlim : (nd m a).length < scope m a / (en m a).sszSize
  · obtain ⟨u13, s13, c13, j13⟩ := step_bcond_taken (ret := ret e) (d := 3420) c12 f12.pc (by decide) i2856
      (by decide) (by rw [hi]; simp [hlim])
    have core13 := core12.jump s13 c13 (good_pev1 A 2856) j13
    refine done_err A core13 j13.pc (c := 17) (by simp [refusals]) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [wv_eq, hwk]; unfold decElems
    simp only [hes, hsc0, hdiv, hlim, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
  · obtain ⟨u13, s13, c13, j13⟩ := step_bcond_next (ret := ret e) c12 f12.pc (by decide) i2856
      (by rw [hi]; simp [hlim])
    have core13 := core12.jump s13 c13 (good_pev1 A 2856) j13
    exact j60 u13 _ r b stp core13 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j13.pc
      (pe12.keep (fun j _ => j13.regs j) j13.mem) hes hsc0 hdiv (by omega)
      (by rw [j13.regs, f12.regs]; exact x27')

end

end Ssz.ARM64.ssz_decode_value
