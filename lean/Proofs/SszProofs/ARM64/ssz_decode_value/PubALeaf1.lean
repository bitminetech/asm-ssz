import SszProofs.ARM64.ssz_decode_value.PubADisp
import SszProofs.ARM64.ssz_decode_value.LeafA5

/-!
Piece `PathAP`, the head of the fixed size leaf (6584 to 6616) of one run, with the events named.

- `AtLf e m a u evs p`: `AtPl` with X11 = `pos`, X12 = `pos + ssz_size`.
- `lh_pre`: 6584 to 6608 (the `SCOPE` check passed): the flags of the `TRUNCATED` check.
- `lh_err2`: `SCOPE` fails: label 280 with code 2. `lh_err5`: `TRUNCATED`: code 5.
- `lh_ok`: both checks pass: 5368.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags)
open Ssz.Layout (u64At)
open Ssz.Reference (DState DecChild decStep decFinish decLeaf nodeRec)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A leaf state at `p`: `AtPl` with X11 = `pos`, X12 = `pos + ssz_size`. -/
structure AtLf (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event) (p : Nat) : Prop where
  pl : AtPl e m a u evs p
  x11 : u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a)
  x12 : u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + (nd m a).sszSize)

/-- The events of 6584 to 5356. -/
def lH6 (b S C X : BitVec 64) : List Event :=
  [pev b 6584 S, pev b 6588 S, aev b 6592 S false (C + 0#64), aev b 6596 S false (X + 24#64),
    pev b 6600 S, pev b 6604 S]

/-- The events of 6584 to 5368. -/
def lH8 (b S C X : BitVec 64) : List Event :=
  [pev b 6584 S, pev b 6588 S, aev b 6592 S false (C + 0#64), aev b 6596 S false (X + 24#64),
    pev b 6600 S, pev b 6604 S, pev b 6608 S, pev b 6612 S]

section
variable {e : Env} {m : Bytes} {a : Args} {u : State} {evs : List Event}

/-- `err_exit` with the events collected to the right. -/
theorem err_exit' {o c : Nat} {L₁ : List Event} (A : Adm e m a) (core : Core e m a u (evs ++ L₁))
    (pc : u.pc = e.base + BitVec.ofNat 64 o) (hr : (o, c) ∈ refusals) (hw : wv m a = .error c) :
    ∃ v, Seg e.base e.sha (ret e) u v [pev e.base o (T0 e).sp, pev e.base (o + 4) (T0 e).sp] ∧
      DoneErrA e m a v (evs ++ (L₁ ++ [pev e.base o (T0 e).sp, pev e.base (o + 4) (T0 e).sp])) c := by
  obtain ⟨v, sg, h⟩ := err_exit A core pc hr hw
  exact ⟨v, sg, (List.append_assoc evs L₁ _) ▸ h⟩

/-- The walk verdict of a leaf after the place and kind decisions. -/
theorem leaf_wv (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hz : (nd m a).sszSize ≠ 0)
    (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer) (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector) :
    wv m a = decFinish (slotRef m a)
      (decLeaf m (nd m a) (slotRef m a).p (scope m a) (endAddr m a) (st0 m a)) := by
  rw [wv_eq, step_leaf hpl hz hk9 hk7]

/-- 6584 to 6604: the `SCOPE` check passes; the flags of the `TRUNCATED` check hold. -/
theorem lh_pre (he : entry m a) (A : Adm e m a) (d : AtPl e m a u evs 6584)
    (hsc : scope m a = (nd m a).sszSize) :
    ∃ v, Seg e.base e.sha (ret e) u v
        (lH6 e.base (T0 e).sp (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 a.ctx)) ∧
      AtPl e m a v (evs ++ lH6 e.base (T0 e).sp (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 a.ctx)) 6608 ∧
      v.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) ∧
      ConditionHolds .CC v.pstate = decide (endAddr m a - pos m a < (nd m a).sszSize) := by
  have sslt := ssz_lt he
  have pe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have e63 : endAddr m a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) d.core.ctx d.pc (by decide) i6584
  have d1 := d.nil.step s1 c1 (good_pev1 A 6584) f1.regs f1.mem f1.pc
  obtain ⟨u2, s2, c2, j2'⟩ := step_bcond_next (ret := ret e) d1.core.ctx d1.pc (by decide) i6588
    (by rw [f1.pstate, ne_iff', d.regs.x25, d.x10, hsc]; simp)
  have d2 := d1.step s2 c2 (good_pev1 A 6588) j2'.regs j2'.mem j2'.pc
  have x21 : u2.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := d2.core.x21
  obtain ⟨u3, s3, c3, r3⟩ := step_ldr (ret := ret e) d2.core.ctx d2.pc (by decide) i6592 rfl (by decide)
    (by rw [x21]; exact cur_rd he A d2.core.ctx)
  rw [x21] at s3 r3
  have v11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by
    rw [r3.val]; exact cur_pos_val d2.cur
  have d3 := d2.step' s3 c3 (good_cur he A (c := 0) (by omega) 6592 false)
    (fun j h11 _ _ _ _ => r3.other j h11) r3.mem r3.pc
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have okE := rdok he A (x := a.ctx + 24) (by omega) (fun q hq => Or.inl (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hq ⊢; omega))))
  have vE := rd_val0 A (x := a.ctx + 24) (by omega) (fun q hq => Or.inl (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hq ⊢; omega))))
  have gE := good_rd A (x := a.ctx + 24) (by omega) (fun q hq => Or.inl (Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at hq ⊢; omega)))) 6596
  rw [← ofNat_add] at okE vE gE
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := ret e) d3.core.ctx d3.pc (by decide) i6596 rfl (by decide)
    d3.core.x19 okE
  have v13 : u4.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (endAddr m a) := by rw [r4.val, vE]; rfl
  have d4 := d3.step' s4 c4 gE (fun j _ _ h13 _ _ => r4.other j h13) r4.mem r4.pc
  obtain ⟨u5, s5, c5, r5⟩ := step_subr (ret := ret e) d4.core.ctx d4.pc (by decide) i6600 rfl (by decide)
  have v12' : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (endAddr m a - pos m a) := by
    rw [r5.val, v13, r4.other 11#5 (by decide), v11, ofNat_sub64 pe (by omega)]
  have d5 := d4.step' s5 c5 (good_pev1 A 6600) (fun j _ h12 _ _ _ => r5.other j h12) r5.mem r5.pc
  obtain ⟨u6, s6, c6, f6⟩ := step_cmp (ret := ret e) d5.core.ctx d5.pc (by decide) i6604
  have d6 := d5.step s6 c6 (good_pev1 A 6604) f6.regs f6.mem f6.pc
  have lo : ConditionHolds .CC u6.pstate = decide (endAddr m a - pos m a < (nd m a).sszSize) := by
    rw [f6.pstate, cc_iff', v12', d5.x10, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show endAddr m a - pos m a < 2 ^ 64 by omega), Nat.mod_eq_of_lt sslt]
  exact ⟨u6, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6)))), d6,
    by rw [f6.regs, r5.other 11#5 (by decide), r4.other 11#5 (by decide)]; exact v11, lo⟩

/-- `SCOPE` fails: label 280 with code 2. -/
theorem lh_err2 (he : entry m a) (A : Adm e m a) (d : AtPl e m a u evs 6584)
    (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hz : (nd m a).sszSize ≠ 0)
    (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer) (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector)
    (hsc : scope m a ≠ (nd m a).sszSize) :
    ∃ v, Seg e.base e.sha (ret e) u v [pev e.base 6584 (T0 e).sp, pev e.base 6588 (T0 e).sp,
        pev e.base 8344 (T0 e).sp, pev e.base 8348 (T0 e).sp] ∧
      DoneErrA e m a v (evs ++ [pev e.base 6584 (T0 e).sp, pev e.base 6588 (T0 e).sp,
        pev e.base 8344 (T0 e).sp, pev e.base 8348 (T0 e).sp]) 2 := by
  have sclt : scope m a < 2 ^ 64 := u64_lt m _
  have sslt := ssz_lt he
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) d.core.ctx d.pc (by decide) i6584
  have d1 := d.nil.step s1 c1 (good_pev1 A 6584) f1.regs f1.mem f1.pc
  obtain ⟨u2, s2, c2, j2'⟩ := step_bcond_taken (ret := ret e) (d := 8344) d1.core.ctx d1.pc (by decide) i6588
    (by decide) (by rw [f1.pstate, ne_iff', d.regs.x25, d.x10]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
                    intro h; exact hsc ((ofNat_eq_iff sclt (by omega)).mp h))
  have d2 := d1.step s2 c2 (good_pev1 A 6588) j2'.regs j2'.mem j2'.pc
  obtain ⟨v, sg, h⟩ := err_exit' (c := 2) A d2.core d2.pc (by simp [refusals]) (by
    rw [leaf_wv hpl hz hk9 hk7]; unfold decLeaf; rw [if_pos hsc]; rfl)
  exact ⟨v, s1.trans (s2.trans sg), h⟩

/-- `TRUNCATED`: label 280 with code 5. -/
theorem lh_err5 (he : entry m a) (A : Adm e m a) (d : AtPl e m a u evs 6584)
    (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hz : (nd m a).sszSize ≠ 0)
    (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer) (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector)
    (hsc : scope m a = (nd m a).sszSize) (htr : endAddr m a - pos m a < (nd m a).sszSize) :
    ∃ v, Seg e.base e.sha (ret e) u v
        (lH6 e.base (T0 e).sp (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 a.ctx) ++
          [pev e.base 6608 (T0 e).sp, pev e.base 8352 (T0 e).sp, pev e.base 8356 (T0 e).sp]) ∧
      DoneErrA e m a v (evs ++ (lH6 e.base (T0 e).sp (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 a.ctx) ++
          [pev e.base 6608 (T0 e).sp, pev e.base 8352 (T0 e).sp, pev e.base 8356 (T0 e).sp])) 5 := by
  have pe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  obtain ⟨u6, s6, d6, v11, lo⟩ := lh_pre he A d hsc
  obtain ⟨u7, s7, c7, j7⟩ := step_bcond_taken (ret := ret e) (d := 8352) d6.core.ctx d6.pc (by decide) i6608
    (by decide) (by rw [lo]; simp [htr])
  have d7 := d6.step s7 c7 (good_pev1 A 6608) j7.regs j7.mem j7.pc
  obtain ⟨v, sg, h⟩ := err_exit' (c := 5) A d7.core d7.pc (by simp [refusals]) (by
    rw [leaf_wv hpl hz hk9 hk7]; unfold decLeaf
    rw [if_neg (by rw [hsc]; exact fun h => h rfl),
      if_pos (by simpa [st0] using (Ssz.Proofs.Reference.DecodeBounds2.cmp_left _ _ _ pe).mpr htr)]; rfl)
  exact ⟨v, s6.trans (s7.trans sg), h⟩

/-- Both checks pass: 5368. -/
theorem lh_ok (he : entry m a) (A : Adm e m a) (d : AtPl e m a u evs 6584)
    (hsc : scope m a = (nd m a).sszSize) (htr : ¬(endAddr m a - pos m a < (nd m a).sszSize)) :
    ∃ v, Seg e.base e.sha (ret e) u v
        (lH6 e.base (T0 e).sp (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 a.ctx) ++
          [pev e.base 6608 (T0 e).sp, pev e.base 6612 (T0 e).sp]) ∧
      AtLf e m a v (evs ++ (lH6 e.base (T0 e).sp (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 a.ctx) ++
          [pev e.base 6608 (T0 e).sp, pev e.base 6612 (T0 e).sp])) 6616 := by
  obtain ⟨u6, s6, d6, v11, lo⟩ := lh_pre he A d hsc
  obtain ⟨u7, s7, c7, j7⟩ := step_bcond_next (ret := ret e) d6.core.ctx d6.pc (by decide) i6608
    (by rw [lo]; simp [htr])
  have d7 := d6.step s7 c7 (good_pev1 A 6608) j7.regs j7.mem j7.pc
  have x11_7 : u7.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by rw [j7.regs]; exact v11
  obtain ⟨u8, s8, c8, r8⟩ := step_addr (ret := ret e) d7.core.ctx d7.pc (by decide) i6612 rfl (by decide)
  have v12 : u8.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + (nd m a).sszSize) := by
    rw [r8.val, x11_7, d7.x10, ofNat_add]
  have d8 := d7.step' s8 c8 (good_pev1 A 6612) (fun j _ h12 _ _ _ => r8.other j h12) r8.mem r8.pc
  exact ⟨u8, s6.trans (s7.trans s8), ⟨d8, by rw [r8.other 11#5 (by decide), x11_7], v12⟩⟩

end

end Ssz.ARM64.ssz_decode_value.Pub
