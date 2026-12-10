import SszProofs.ARM64.ssz_decode_value.PubGE4
import SszProofs.ARM64.ssz_decode_value.PubGB9

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (pev aev)
open Ssz.Reference (DState decElems partRefWrite)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def eHeadEv (base sp : BitVec 64) (node ctx elem : Nat) : List Event :=
  [aev base 7764 sp false (BitVec.ofNat 64 node + 16#64), aev base 7768 sp false (BitVec.ofNat 64 ctx + 0#64),
    pev base 7772 sp, pev base 7776 sp, aev base 7780 sp false (BitVec.ofNat 64 elem + 24#64),
    pev base 7784 sp]

def eFixedEv (base sp : BitVec 64) : List Event :=
  [pev base 7788 sp, pev base 7792 sp, pev base 7796 sp, pev base 7800 sp]

def eLimitEv (base sp : BitVec 64) (node : Nat) : List Event :=
  [aev base 7804 sp false (BitVec.ofNat 64 node + 8#64), pev base 7808 sp, pev base 7812 sp]

structure EHeadAt (e : Env) (m : Bytes) (a : Args) (u v : State) (evs L : List Event)
    (o r b : Nat) (stp : DState) : Prop where
  trace : Acc e m a u evs v L
  pc : v.pc = e.base + BitVec.ofNat 64 o
  facts : PEAt m a v r b stp

/-- Select the fixed, variable, empty or refused sequence path at label 50. -/
theorem e_head_trace {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    {u : State} {evs : List Event} {r b : Nat} {stp : DState}
    (hP : Ssz.Proofs.Reference.CallSite.DecodeRel.PartAt (D m a) (nodeIndex m a)
      (slotRef m a) (st0 m a) r b stp)
    (hk1 : (nd m a).kind ≠ Ssz.Layout.kindContainer)
    (hk2 : (nd m a).kind ≠ Ssz.Layout.kindByteList)
    (hk3 : (nd m a).kind ≠ Ssz.Layout.kindBitList)
    (arg : AtPart e m a u evs 7764 r b stp) :
    let sp := (T0 e).sp
    let L := eHeadEv e.base sp a.node a.ctx ((D m a).nodeAddr (nd m a).element)
    ((en m a).sszSize = 0 ∧ ∃ v, EHeadAt e m a u v evs L 7960 r b stp) ∨
    ((en m a).sszSize ≠ 0 ∧ scope m a = 0 ∧ ∃ v,
      EHeadAt e m a u v evs (L ++ [pev e.base 7788 sp]) 7932 r b stp ∧
      decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp =
        .ok (stp.store (partRefWrite r stp.next b 0))) ∨
    ((en m a).sszSize ≠ 0 ∧ scope m a ≠ 0 ∧ scope m a % (en m a).sszSize ≠ 0 ∧
      ErrOut e m a u evs (L ++ eFixedEv e.base sp ++ [pev e.base 8408 sp, pev e.base 8412 sp]) 4) ∨
    ((en m a).sszSize ≠ 0 ∧ scope m a ≠ 0 ∧ scope m a % (en m a).sszSize = 0 ∧ (nd m a).length < cnt m a ∧
      ErrOut e m a u evs (L ++ eFixedEv e.base sp ++ eLimitEv e.base sp a.node ++
        [pev e.base 8376 sp, pev e.base 8380 sp]) 17) ∨
    ((en m a).sszSize ≠ 0 ∧ scope m a ≠ 0 ∧ scope m a % (en m a).sszSize = 0 ∧ cnt m a ≤ (nd m a).length ∧
      ∃ v, EHeadAt e m a u v evs (L ++ eFixedEv e.base sp ++ eLimitEv e.base sp a.node) 7816 r b stp ∧
      v.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (cnt m a)) := by
  obtain ⟨core, pc, pr, cur⟩ := arg
  have hseq := pe_seq he hP hk1 hk2 hk3
  have hwk := pe_walk hP hk1 hk2 hk3
  have hEl := pe_elem he hseq
  have acc := Acc.start core
  -- 7764: X11 = the element number
  obtain ⟨ok1, val1, g1⟩ := node_word he A (c := 16) (by omega) 7764
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret e) core.ctx pc (by decide) i7764 rfl (by decide) core.x20 ok1
  have core1 := acc.regE s1 c1 g1 r1
  have v11 : u1.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (nd m a).element := by
    rw [r1.val, val1, nd, (node_of he).2.2]; rfl
  -- 7768: X16 = the nodes table
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have rc : ∀ q, Ssz.Layout.Within (a.ctx + 0) 8 q → RdV m a q := fun q hq =>
    Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  have ok2 := rdok he A (x := a.ctx + 0) (by omega) rc
  have v2 := rd_val0 A (x := a.ctx + 0) (by omega) rc
  have g2 := good_rd A (x := a.ctx + 0) (by omega) rc 7768
  rw [← ofNat_add] at ok2 v2 g2
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret e) c1 r1.pc (by decide) i7768 rfl (by decide)
    (by rw [r1.other 19#5 (by decide)]; exact core.x19) ok2
  have core2 := core1.regE s2 c2 g2 r2
  have v16 : u2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 ((D m a).base + (D m a).nodesOffset) := by
    rw [r2.val, v2]
    have h2 : Ssz.Layout.ctxNodes m a.ctx = a.desc + (Ssz.Layout.descriptorAt m a.desc).nodesOffset := he.1.2.2.2.1
    unfold Ssz.Layout.ctxNodes at h2
    rw [Nat.add_zero, h2]; rfl
  -- 7772, 7776: X26 = the element node
  obtain ⟨u3, s3, c3, r3⟩ := step_movz (ret := ret e) c2 r2.pc (by decide) i7772 rfl (by decide)
  have core3 := core2.regE s3 c3 (good_pev1 A 7772) r3
  obtain ⟨u4, s4, c4, r4⟩ := step_madd (ret := ret e) c3 r3.pc (by decide) i7776 rfl (by decide)
  have core4 := core3.regE s4 c4 (good_pev1 A 7776) r4
  have v26 : u4.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element) := by
    rw [r4.val, r3.other 16#5 (by decide), v16, r3.other 11#5 (by decide), r2.other 11#5 (by decide), v11, r3.val]
    exact pe_naddr _
  -- 7780: X10 = the element's `ssz_size`
  obtain ⟨nf, nr⟩ := node_bytes he _ hEl 24 (by omega)
  have ok5 := rdok he A nf nr
  have v5 := rd_val0 A nf nr
  have g5 := good_rd A nf nr 7780
  rw [← ofNat_add] at ok5 v5 g5
  obtain ⟨u5, s5, c5, r5⟩ := step_ld (ret := ret e) c4 r4.pc (by decide) i7780 rfl (by decide) v26 ok5
  have core5 := core4.regE s5 c5 g5 r5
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
  -- 7784: label 60 when the element has variable size
  by_cases hes : (en m a).sszSize = 0
  · obtain ⟨u6, s6, c6, j6⟩ := step_cbz_taken (ret := ret e) (d := 7960) c5 r5.pc (by decide) i7784 (by decide)
      (by rw [v10, hes])
    have core6 := core5.jumpE s6 c6 (good_pev1 A 7784) j6
    exact Or.inl ⟨hes, u6, ⟨Acc.of_eq (by simp [eHeadEv, sp_T0]) core6, j6.pc,
      pe5.keep (fun j _ => j6.regs j) j6.mem⟩⟩
  obtain ⟨u6, s6, c6, j6⟩ := step_cbz_next (ret := ret e) c5 r5.pc (by decide) i7784
    (by rw [v10]; intro h; exact hes ((ofNat_eq_iff (by omega) (by decide)).mp h))
  have core6 := core5.jumpE s6 c6 (good_pev1 A 7784) j6
  have pe6 := pe5.keep (fun j _ => j6.regs j) j6.mem
  have scl := pe_scope_lt he hP
  -- 7788: label 55 when the scope is 0
  by_cases hsc0 : scope m a = 0
  · obtain ⟨u7, s7, c7, j7⟩ := step_cbz_taken (ret := ret e) (d := 7932) c6 j6.pc (by decide) i7788 (by decide)
      (by rw [pe6.regs.x25, hsc0])
    have core7 := core6.jumpE s7 c7 (good_pev1 A 7788) j7
    refine Or.inr (Or.inl ⟨hes, hsc0, u7, ⟨Acc.of_eq (by simp [eHeadEv, sp_T0]) core7, j7.pc,
      pe6.keep (fun j _ => j7.regs j) j7.mem⟩, ?_⟩)
    unfold decElems
    simp only [hes, hsc0, ne_eq, not_false_eq_true, ↓reduceIte]
  obtain ⟨u7, s7, c7, j7⟩ := step_cbz_next (ret := ret e) c6 j6.pc (by decide) i7788
    (by rw [pe6.regs.x25]; intro h; exact hsc0 ((ofNat_eq_iff (by omega) (by decide)).mp h))
  have core7 := core6.jumpE s7 c7 (good_pev1 A 7788) j7
  have pe7 := pe6.keep (fun j _ => j7.regs j) j7.mem
  have x10' : u7.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (en m a).sszSize := by rw [j7.regs, j6.regs, v10]
  -- 7792: X27 = count
  obtain ⟨u8, s8, c8, r8⟩ := step_udiv (ret := ret e) c7 j7.pc (by decide) i7792 rfl (by decide)
  have core8 := core7.regE s8 c8 (good_pev1 A 7792) r8
  have v27 : u8.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (scope m a / (en m a).sszSize) := by
    rw [r8.val, x10', pe7.regs.x25]; exact pe_udiv (by omega) (by omega) hes
  have pe8 := pe7.keep (fun j hj => r8.other _ (pe_free hj (by decide))) r8.mem
  -- 7796: X11 = the remainder
  obtain ⟨u9, s9, c9, r9⟩ := step_msub (ret := ret e) c8 r8.pc (by decide) i7796 rfl (by decide)
  have core9 := core8.regE s9 c9 (good_pev1 A 7796) r9
  have v11' : u9.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (scope m a % (en m a).sszSize) := by
    rw [r9.val, v27, r8.other 10#5 (by decide), x10', pe8.regs.x25]; exact pe_msub (by omega) (by omega)
  have pe9 := pe8.keep (fun j hj => r9.other _ (pe_free hj (by decide))) r9.mem
  have rml : scope m a % (en m a).sszSize < 2 ^ 64 := lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  -- 7800: SCOPE_UNDIVIDED
  by_cases hdiv : scope m a % (en m a).sszSize = 0
  rotate_left
  · obtain ⟨u10, s10, c10, j10⟩ := step_cbnz_taken (ret := ret e) (d := 8408) c9 r9.pc (by decide) i7800
      (by decide) (by rw [pe_rr, v11']; intro h; exact hdiv ((ofNat_eq_iff rml (by decide)).mp h))
    have core10 := core9.jumpE s10 c10 (good_pev1 A 7800) j10
    refine Or.inr (Or.inr (Or.inl ⟨hes, hsc0, hdiv, (done_err_ev A core10 j10.pc (c := 4)
      (by simp [refusals]) ?_).of_eq (by simp [eHeadEv, eFixedEv, sp_T0])⟩))
    rw [wv_eq, hwk]; unfold decElems
    simp only [hes, hsc0, hdiv, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
  obtain ⟨u10, s10, c10, j10⟩ := step_cbnz_next (ret := ret e) c9 r9.pc (by decide) i7800
    (by rw [pe_rr, v11', hdiv])
  have core10 := core9.jumpE s10 c10 (good_pev1 A 7800) j10
  have pe10 := pe9.keep (fun j _ => j10.regs j) j10.mem
  -- 7804: X12 = length
  obtain ⟨ok11, val11, g11⟩ := node_word he A (c := 8) (by omega) 7804
  obtain ⟨u11, s11, c11, r11⟩ := step_ld (ret := ret e) c10 j10.pc (by decide) i7804 rfl (by decide)
    (by rw [j10.regs, r9.other _ (by decide), r8.other _ (by decide), j7.regs, j6.regs,
      k5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact core.x20) ok11
  have core11 := core10.regE s11 c11 g11 r11
  have v12 : u11.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (nd m a).length := by
    rw [r11.val, val11, nd, (node_of he).2.2]; rfl
  have pe11 := pe10.keep (fun j hj => r11.other _ (pe_free hj (by decide))) r11.mem
  -- 7808, 7812: LIMIT
  obtain ⟨u12, s12, c12, f12⟩ := step_cmp (ret := ret e) c11 r11.pc (by decide) i7808
  have core12 := core11.flagE s12 c12 (good_pev1 A 7808) f12
  have pe12 := pe11.keep (fun j _ => f12.regs j) f12.mem
  have cnl : scope m a / (en m a).sszSize < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have x27' : u11.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (scope m a / (en m a).sszSize) := by
    rw [r11.other 27#5 (by decide), j10.regs, r9.other 27#5 (by decide), v27]
  have hi : ConditionHolds .HI u12.pstate = decide ((nd m a).length < scope m a / (en m a).sszSize) := by
    rw [f12.pstate, hi_iff', x27', v12, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cnl,
      Nat.mod_eq_of_lt (len_lt he)]
  by_cases hlim : (nd m a).length < scope m a / (en m a).sszSize
  · obtain ⟨u13, s13, c13, j13⟩ := step_bcond_taken (ret := ret e) (d := 8376) c12 f12.pc (by decide) i7812
      (by decide) (by rw [hi]; simp [hlim])
    have core13 := core12.jumpE s13 c13 (good_pev1 A 7812) j13
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hes, hsc0, hdiv, hlim,
      (done_err_ev A core13 j13.pc (c := 17) (by simp [refusals]) ?_).of_eq
        (by simp [eHeadEv, eFixedEv, eLimitEv, sp_T0])⟩)))
    rw [wv_eq, hwk]; unfold decElems
    simp only [hes, hsc0, hdiv, hlim, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
  · obtain ⟨u13, s13, c13, j13⟩ := step_bcond_next (ret := ret e) c12 f12.pc (by decide) i7812
      (by rw [hi]; simp [hlim])
    have core13 := core12.jumpE s13 c13 (good_pev1 A 7812) j13
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hes, hsc0, hdiv, Nat.le_of_not_gt hlim, u13,
      ⟨Acc.of_eq (by simp [eHeadEv, eFixedEv, eLimitEv, sp_T0]) core13, j13.pc,
        pe12.keep (fun j _ => j13.regs j) j13.mem⟩,
      by rw [j13.regs, f12.regs]; exact x27'⟩)))

/-- Pair selection at label 50, abstracting the empty and variable-width continuations. -/
theorem e_head_pair {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (pr : Pr e₁ e₂ m₁ m₂ a) (ih : IHypP m₁ a) (J : J288P e₁ e₂ m₁ m₂ a)
    (empty : ∀ v₁ evs₁ v₂ evs₂ r b stp, Core e₁ m₁ a v₁ evs₁ → Core e₂ m₂ a v₂ evs₂ →
      v₁.pc = e₁.base + BitVec.ofNat 64 7932 → v₂.pc = e₂.base + BitVec.ofNat 64 7932 →
      PEAt m₁ a v₁ r b stp → PEAt m₂ a v₂ r b stp →
      decElems (D m₁ a) m₁ (kid m₁ a) (nd m₁ a) r b (scope m₁ a) (endAddr m₁ a) stp =
        .ok (stp.store (partRefWrite r stp.next b 0)) →
      decElems (D m₂ a) m₂ (kid m₂ a) (nd m₂ a) r b (scope m₂ a) (endAddr m₂ a) stp =
        .ok (stp.store (partRefWrite r stp.next b 0)) → RestTwo e₁ e₂ v₁ v₂)
    (varCase : ∀ v₁ evs₁ v₂ evs₂ r b stp, Core e₁ m₁ a v₁ evs₁ → Core e₂ m₂ a v₂ evs₂ →
      v₁.pc = e₁.base + BitVec.ofNat 64 7960 → v₂.pc = e₂.base + BitVec.ofNat 64 7960 →
      PEAt m₁ a v₁ r b stp → PEAt m₂ a v₂ r b stp → (en m₁ a).sszSize = 0 → RestTwo e₁ e₂ v₁ v₂) :
    J50P e₁ e₂ m₁ m₂ a := by
  intro u₁ evs₁ u₂ evs₂ r b stp hp₁ hp₂ hc hb hi A₁ A₂
  have ra := refAgree_of_pr pr
  have hc₂ := show (nd m₂ a).kind ≠ Ssz.Layout.kindContainer from by rw [ra.nd]; exact hc
  have hb₂ := show (nd m₂ a).kind ≠ Ssz.Layout.kindByteList from by rw [ra.nd]; exact hb
  have hi₂ := show (nd m₂ a).kind ≠ Ssz.Layout.kindBitList from by rw [ra.nd]; exact hi
  have hs := pe_seq pr.he₁ hp₁ hc hb hi
  obtain ⟨ndEq, enEq, addrEq, scEq, cntEq⟩ := sameE_of_pr pr hs
  have spEq := pge_T0 pr
  have h₁ := e_head_trace pr.he₁ pr.A₁ hp₁ hc hb hi A₁
  have h₂ := e_head_trace pr.he₂ pr.A₂ hp₂ hc₂ hb₂ hi₂ A₂
  dsimp only at h₁ h₂
  simp only [ndEq, enEq, scEq, cntEq, ra.endA] at h₂
  rcases h₁ with ⟨hes, v₁, a₁⟩ | ⟨hes, hn, v₁, a₁, ok₁⟩ | ⟨hes, hn, hd, err₁⟩ |
    ⟨hes, hn, hd, hl, err₁⟩ | ⟨hes, hn, hd, hl, v₁, a₁, x₁⟩
  · rcases h₂ with ⟨_, v₂, a₂⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact (two_of_pr a₁.trace.seg a₂.trace.seg (by rw [pr.base, spEq, addrEq])).rest
        (varCase v₁ _ v₂ _ r b stp a₁.trace.core a₂.trace.core a₁.pc a₂.pc a₁.facts a₂.facts hes)
    all_goals exact (h hes).elim
  · rcases h₂ with ⟨h, _⟩ | ⟨_, _, v₂, a₂, ok₂⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact (hes h).elim
    · exact (two_of_pr a₁.trace.seg a₂.trace.seg (by rw [pr.base, spEq, addrEq])).rest
        (empty v₁ _ v₂ _ r b stp a₁.trace.core a₂.trace.core a₁.pc a₂.pc a₁.facts a₂.facts ok₁
          (by rw [ndEq, scEq, ra.endA]; exact ok₂))
    all_goals exact (h hn).elim
  · rcases h₂ with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, err₂⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
    · exact (hes h).elim
    · exact (hn h).elim
    · exact pair_err tail_err_n pr err₁ err₂ (by rw [pr.base, spEq, addrEq])
    all_goals exact (hd h).elim
  · rcases h₂ with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, err₂⟩ | ⟨_, _, _, h, _⟩
    · exact (hes h).elim
    · exact (hn h).elim
    · exact (h hd).elim
    · exact pair_err tail_err_n pr err₁ err₂ (by rw [pr.base, spEq, addrEq])
    · omega
  · rcases h₂ with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, v₂, a₂, x₂⟩
    · exact (hes h).elim
    · exact (hn h).elim
    · exact (h hd).elim
    · omega
    · exact (two_of_pr a₁.trace.seg a₂.trace.seg (by rw [pr.base, spEq, addrEq])).rest
        (pe6568_pair pr ih J a₁.trace.core a₂.trace.core a₁.pc a₂.pc a₁.facts a₂.facts hes hn hd hl x₁
          (by rw [cntEq]; exact x₂))

end Ssz.ARM64.ssz_decode_value.Pub
