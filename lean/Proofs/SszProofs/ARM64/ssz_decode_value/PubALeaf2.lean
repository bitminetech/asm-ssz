import SszProofs.ARM64.ssz_decode_value.PubALeaf1

/-!
Piece `PathAP`, the checks of the fixed size leaf (6616 to 6672) of one run, with the events named.
A `Boolean` byte above 1 is `NOT_A_BIT` (code 16); a `BitVector` whose length is not a multiple of 8
with a set bit above it in the last byte is `PADDING_BITS` (code 15); else 5424.

- `lr_bool`, `lr_bool_err`, `lr_bool_ok`: a `Boolean` (6616 to 6636).
- `lr_other`: another kind that is not a `BitVector` (6616 to 6644, then 6672).
- `lr_bits`, `lr_len`, `lr_len0`, `lr_last_err`, `lr_last_ok`: a `BitVector`.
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

section
variable {e : Env} {m : Bytes} {a : Args} {u : State} {evs : List Event}

theorem AtLf.nil {p : Nat} (d : AtLf e m a u evs p) : AtLf e m a u (evs ++ []) p :=
  ⟨d.pl.nil, d.x11, d.x12⟩

/-- A stretch that keeps the memory and every register but X13, X14, X15 keeps `AtLf`. -/
theorem AtLf.step' {p : Nat} {L₁ : List Event} (d : AtLf e m a u (evs ++ L₁) p) {v : State} {L : List Event}
    (sg : Seg e.base e.sha (ret e) u v L) (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) L)
    (hr : ∀ j, j ≠ 13#5 → j ≠ 14#5 → j ≠ 15#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (hm : v.mem = u.mem) {q : Nat} (hq : v.pc = e.base + BitVec.ofNat 64 q) :
    AtLf e m a v (evs ++ (L₁ ++ L)) q :=
  ⟨d.pl.step' sg c g (fun j _ _ h13 h14 h15 => hr j h13 h14 h15) hm hq,
    by rw [hr _ (by decide) (by decide) (by decide)]; exact d.x11,
    by rw [hr _ (by decide) (by decide) (by decide)]; exact d.x12⟩

theorem AtLf.step {p : Nat} {L₁ : List Event} (d : AtLf e m a u (evs ++ L₁) p) {v : State} {L : List Event}
    (sg : Seg e.base e.sha (ret e) u v L) (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) L)
    (hr : ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) (hm : v.mem = u.mem) {q : Nat}
    (hq : v.pc = e.base + BitVec.ofNat 64 q) : AtLf e m a v (evs ++ (L₁ ++ L)) q :=
  d.step' sg c g (fun j _ _ _ => hr j) hm hq

/-- The check bytes: the walk verdict of a leaf whose `SCOPE` and `TRUNCATED` checks pass. -/
theorem leaf_wv' (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hz : (nd m a).sszSize ≠ 0)
    (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer) (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector)
    (hsc : scope m a = (nd m a).sszSize) (hfit : pos m a + (nd m a).sszSize ≤ endAddr m a) :
    wv m a = decFinish (slotRef m a) (
        if (nd m a).kind = Ssz.Layout.kindBoolean ∧ 1 < (Ssz.Layout.byteAt m (pos m a)).toNat then
          .error Ssz.Status.NOT_A_BIT
        else if (nd m a).kind = Ssz.Layout.kindBitVector ∧ (nd m a).length % 8 ≠ 0 ∧
            (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≠ 0 then
          .error Ssz.Status.PADDING_BITS
        else .ok (leafSt m a)) := by
  rw [wv_eq]; exact leaf_walk hpl hz hk9 hk7 hsc hfit

/-- The events of a `Boolean` leaf: 6616 to 5380. -/
def lB4 (b S P : BitVec 64) : List Event :=
  [pev b 6616 S, pev b 6620 S, bev b 6624 S false P 1, pev b 6628 S]

/-- A `Boolean`: 6616 to 6632 (the flags of the byte test). -/
theorem lr_bool (he : entry m a) (A : Adm e m a) (d : AtLf e m a u evs 6616)
    (hb : (nd m a).kind = Ssz.Layout.kindBoolean) (hfit : pos m a + (nd m a).sszSize ≤ endAddr m a)
    (hz : (nd m a).sszSize ≠ 0) :
    ∃ v, Seg e.base e.sha (ret e) u v (lB4 e.base (T0 e).sp (BitVec.ofNat 64 (pos m a))) ∧
      AtLf e m a v (evs ++ lB4 e.base (T0 e).sp (BitVec.ofNat 64 (pos m a))) 6632 ∧
      ConditionHolds .HI v.pstate = decide (1 < (Ssz.Layout.byteAt m (pos m a)).toNat) := by
  have e63 : endAddr m a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  obtain ⟨u1, s1, c1, f1⟩ := step_cmpi (ret := ret e) d.pl.core.ctx d.pl.pc (by decide) i6616
  have d1 := d.nil.step s1 c1 (good_pev1 A 6616) f1.regs f1.mem f1.pc
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) d1.pl.core.ctx d1.pl.pc (by decide) i6620
    (by rw [f1.pstate, ne_iff', d.pl.regs.x24, hb]; rfl)
  have d2 := d1.step s2 c2 (good_pev1 A 6620) j2.regs j2.mem j2.pc
  have rq := enc_rdv (m := m) (a := a) (x := pos m a) (by omega) (Nat.le_refl _) (by omega)
  obtain ⟨vq, cq⟩ := enc_byte he A d2.pl.core.ctx rq
  obtain ⟨u3, s3, c3, r3⟩ := step_ldrb_off (ret := ret e) d2.pl.core.ctx d2.pl.pc (by decide) i6624 (by decide)
    (by decide) (by rw [d2.x11, BitVec.add_zero]; exact (d2.pl.core.ctx.keep _).1 cq)
  rw [d2.x11, BitVec.add_zero] at s3 r3
  have g3 : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [bev e.base 6624 (T0 e).sp false (BitVec.ofNat 64 (pos m a)) 1] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact own_bev (by rw [sp_T0]; exact low0 A) fun i hi => ⟨fun c => absurd c (by decide), fun _ => by
      have : i = 0 := by omega
      subst this; left; simpa using rdv_readable rq⟩
  have d3 := d2.step' s3 c3 g3 (fun j _ h14 _ => r3.other j h14) r3.mem r3.pc
  have v14 : (u3.readReg64 (.gpr 14#5)).toNat = (Ssz.Layout.byteAt m (pos m a)).toNat := by
    rw [r3.val, vq]
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := (m (BitVec.ofNat 64 (pos m a))).isLt; omega)
  have blt : (Ssz.Layout.byteAt m (pos m a)).toNat < 256 := (Ssz.Layout.byteAt m (pos m a)).toNat_lt
  obtain ⟨u4, s4, c4, f4⟩ := step_cmpi32 (ret := ret e) d3.pl.core.ctx d3.pl.pc (by decide) i6628
  have d4 := d3.step s4 c4 (good_pev1 A 6628) f4.regs f4.mem f4.pc
  refine ⟨u4, s1.trans (s2.trans (s3.trans s4)), d4, ?_⟩
  rw [f4.pstate, hi32_iff _ _ (by omega), v14]; rfl

/-- A `Boolean` byte above 1: label 280 with code 16. -/
theorem lr_bool_err (he : entry m a) (A : Adm e m a) (d : AtLf e m a u evs 6616)
    (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hz : (nd m a).sszSize ≠ 0)
    (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer) (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector)
    (hsc : scope m a = (nd m a).sszSize) (hfit : pos m a + (nd m a).sszSize ≤ endAddr m a)
    (hb : (nd m a).kind = Ssz.Layout.kindBoolean) (hnb : 1 < (Ssz.Layout.byteAt m (pos m a)).toNat) :
    ∃ v, Seg e.base e.sha (ret e) u v
        (lB4 e.base (T0 e).sp (BitVec.ofNat 64 (pos m a)) ++
          [pev e.base 6632 (T0 e).sp, pev e.base 8360 (T0 e).sp, pev e.base 8364 (T0 e).sp]) ∧
      DoneErrA e m a v (evs ++ (lB4 e.base (T0 e).sp (BitVec.ofNat 64 (pos m a)) ++
          [pev e.base 6632 (T0 e).sp, pev e.base 8360 (T0 e).sp, pev e.base 8364 (T0 e).sp])) 16 := by
  obtain ⟨u4, s4, d4, hi⟩ := lr_bool he A d hb hfit hz
  obtain ⟨u5, s5, c5, j5⟩ := step_bcond_taken (ret := ret e) (d := 8360) d4.pl.core.ctx d4.pl.pc (by decide) i6632
    (by decide) (by rw [hi]; simp [hnb])
  have d5 := d4.step s5 c5 (good_pev1 A 6632) j5.regs j5.mem j5.pc
  obtain ⟨v, sg, h⟩ := err_exit' (c := 16) A d5.pl.core d5.pl.pc (by simp [refusals]) (by
    rw [leaf_wv' hpl hz hk9 hk7 hsc hfit, if_pos ⟨hb, hnb⟩]; rfl)
  exact ⟨v, s4.trans (s5.trans sg), h⟩

/-- A `Boolean` byte of at most 1: 5424. -/
theorem lr_bool_ok (he : entry m a) (A : Adm e m a) (d : AtLf e m a u evs 6616)
    (hz : (nd m a).sszSize ≠ 0) (hfit : pos m a + (nd m a).sszSize ≤ endAddr m a)
    (hb : (nd m a).kind = Ssz.Layout.kindBoolean) (hnb : ¬(1 < (Ssz.Layout.byteAt m (pos m a)).toNat)) :
    ∃ v, Seg e.base e.sha (ret e) u v
        (lB4 e.base (T0 e).sp (BitVec.ofNat 64 (pos m a)) ++
          [pev e.base 6632 (T0 e).sp, pev e.base 6636 (T0 e).sp]) ∧
      AtLf e m a v (evs ++ (lB4 e.base (T0 e).sp (BitVec.ofNat 64 (pos m a)) ++
          [pev e.base 6632 (T0 e).sp, pev e.base 6636 (T0 e).sp])) 6672 := by
  obtain ⟨u4, s4, d4, hi⟩ := lr_bool he A d hb hfit hz
  obtain ⟨u5, s5, c5, j5⟩ := step_bcond_next (ret := ret e) d4.pl.core.ctx d4.pl.pc (by decide) i6632
    (by rw [hi]; simp [hnb])
  have d5 := d4.step s5 c5 (good_pev1 A 6632) j5.regs j5.mem j5.pc
  obtain ⟨u6, s6, c6, j6⟩ := step_b (ret := ret e) (d := 6672) d5.pl.core.ctx d5.pl.pc (by decide) i6636 (by decide)
  have d6 := d5.step s6 c6 (good_pev1 A 6636) j6.regs j6.mem j6.pc
  exact ⟨u6, s4.trans (s5.trans s6), d6⟩

/-- The events of the kind tests of a non `Boolean`: 6616 to 5396. -/
def lV4 (b S : BitVec 64) : List Event := [pev b 6616 S, pev b 6620 S, pev b 6640 S, pev b 6644 S]

/-- Not a `Boolean`: 6616 to 6640 compare; the flags of the `BitVector` test at 5396. -/
theorem lr_nb (he : entry m a) (A : Adm e m a) (d : AtLf e m a u evs 6616)
    (hb : (nd m a).kind ≠ Ssz.Layout.kindBoolean) :
    ∃ v, Seg e.base e.sha (ret e) u v [pev e.base 6616 (T0 e).sp, pev e.base 6620 (T0 e).sp,
        pev e.base 6640 (T0 e).sp] ∧
      AtLf e m a v (evs ++ [pev e.base 6616 (T0 e).sp, pev e.base 6620 (T0 e).sp,
        pev e.base 6640 (T0 e).sp]) 6644 ∧
      ConditionHolds .NE v.pstate = !decide (BitVec.ofNat 64 (nd m a).kind = (BitVec.ofNat 12 5).zeroExtend 64) := by
  have klt := kind_lt he
  obtain ⟨u1, s1, c1, f1⟩ := step_cmpi (ret := ret e) d.pl.core.ctx d.pl.pc (by decide) i6616
  have d1 := d.nil.step s1 c1 (good_pev1 A 6616) f1.regs f1.mem f1.pc
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 6640) d1.pl.core.ctx d1.pl.pc (by decide) i6620
    (by decide) (by rw [f1.pstate, ne_iff', d.pl.regs.x24]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
                    intro h; exact hb ((ofNat_eq_iff klt (by decide)).mp h))
  have d2 := d1.step s2 c2 (good_pev1 A 6620) j2.regs j2.mem j2.pc
  obtain ⟨u3, s3, c3, f3⟩ := step_cmpi (ret := ret e) d2.pl.core.ctx d2.pl.pc (by decide) i6640
  have d3 := d2.step s3 c3 (good_pev1 A 6640) f3.regs f3.mem f3.pc
  refine ⟨u3, s1.trans (s2.trans s3), d3, ?_⟩
  rw [f3.pstate, ne_iff', d2.pl.regs.x24]

/-- Not a `Boolean` and not a `BitVector`: 5424. -/
theorem lr_other (he : entry m a) (A : Adm e m a) (d : AtLf e m a u evs 6616)
    (hb : (nd m a).kind ≠ Ssz.Layout.kindBoolean) (hv : (nd m a).kind ≠ Ssz.Layout.kindBitVector) :
    ∃ v, Seg e.base e.sha (ret e) u v (lV4 e.base (T0 e).sp) ∧ AtLf e m a v (evs ++ lV4 e.base (T0 e).sp) 6672 := by
  have klt := kind_lt he
  obtain ⟨u3, s3, d3, hfl⟩ := lr_nb he A d hb
  obtain ⟨u4, s4, c4, j4⟩ := step_bcond_taken (ret := ret e) (d := 6672) d3.pl.core.ctx d3.pl.pc (by decide) i6644
    (by decide) (by rw [hfl]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
                    intro h; exact hv ((ofNat_eq_iff klt (by decide)).mp h))
  have d4 := d3.step s4 c4 (good_pev1 A 6644) j4.regs j4.mem j4.pc
  exact ⟨u4, s3.trans s4, d4⟩

/-- A `BitVector`: 5400. -/
theorem lr_bits (he : entry m a) (A : Adm e m a) (d : AtLf e m a u evs 6616)
    (hb : (nd m a).kind ≠ Ssz.Layout.kindBoolean) (hv : (nd m a).kind = Ssz.Layout.kindBitVector) :
    ∃ v, Seg e.base e.sha (ret e) u v (lV4 e.base (T0 e).sp) ∧ AtLf e m a v (evs ++ lV4 e.base (T0 e).sp) 6648 := by
  obtain ⟨u3, s3, d3, hfl⟩ := lr_nb he A d hb
  obtain ⟨u4, s4, c4, j4⟩ := step_bcond_next (ret := ret e) d3.pl.core.ctx d3.pl.pc (by decide) i6644
    (by rw [hfl, hv]; rfl)
  have d4 := d3.step s4 c4 (good_pev1 A 6644) j4.regs j4.mem j4.pc
  exact ⟨u4, s3.trans s4, d4⟩

/-- The events of a `BitVector` to 5408. -/
def lV7 (b S N : BitVec 64) : List Event :=
  [pev b 6616 S, pev b 6620 S, pev b 6640 S, pev b 6644 S, aev b 6648 S false (N + BitVec.ofNat 64 8),
    pev b 6652 S, pev b 6656 S]

theorem len_flags (L : Nat) (hL : L < 2 ^ 64) (z : Bool) (hz : z = ((BitVec.ofNat 64 L &&& 7#64) == 0#64)) :
    z = decide (L % 8 = 0) := by
  have hand : (BitVec.ofNat 64 L &&& 7#64).toNat = L % 8 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
    exact Nat.and_two_pow_sub_one_eq_mod _ 3
  rw [hz]
  by_cases h8 : L % 8 = 0
  · have : (BitVec.ofNat 64 L &&& 7#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hand, h8]; rfl
    simp [this, h8]
  · have : (BitVec.ofNat 64 L &&& 7#64) ≠ 0#64 := (toNat_ne0 hand).mpr h8
    simp [this, h8]

/-- A `BitVector` to 6656: the length test; X14 = `length & 7`, the zero flag. -/
theorem lr_len (he : entry m a) (A : Adm e m a) (d : AtLf e m a u evs 6648) :
    ∃ v, Seg e.base e.sha (ret e) u v
        [aev e.base 6648 (T0 e).sp false (BitVec.ofNat 64 a.node + BitVec.ofNat 64 8),
          pev e.base 6652 (T0 e).sp] ∧
      AtLf e m a v (evs ++ [aev e.base 6648 (T0 e).sp false (BitVec.ofNat 64 a.node + BitVec.ofNat 64 8),
          pev e.base 6652 (T0 e).sp]) 6656 ∧
      v.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (nd m a).length &&& 7#64 ∧
      v.pstate.z = decide ((nd m a).length % 8 = 0) := by
  have Llt : (nd m a).length < 2 ^ 64 := by rw [nd, (node_of he).2.2]; exact u64_lt m _
  obtain ⟨okL, valL, gL⟩ := node_word he A (c := 8) (by omega) 6648
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret e) d.pl.core.ctx d.pl.pc (by decide) i6648 rfl (by decide)
    d.pl.core.x20 okL
  have v1 : u1.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (nd m a).length := by
    rw [r1.val, valL, nd, (node_of he).2.2]; rfl
  have d1 := d.nil.step' s1 c1 gL (fun j _ h14 _ => r1.other j h14) r1.mem r1.pc
  obtain ⟨u2, s2, c2, pc2, m2, v2, o2, z2⟩ := step_ands (ret := ret e) d1.pl.core.ctx d1.pl.pc (by decide) i6652
    (by decide) (by decide)
  rw [v1] at v2 z2
  have d2 := d1.step' s2 c2 (good_pev1 A 6652) (fun j _ h14 _ => o2 j h14) m2 pc2
  exact ⟨u2, s1.trans s2, d2, v2, len_flags _ Llt _ z2⟩

/-- A `BitVector` whose length is a multiple of 8: 5424. -/
theorem lr_len0 (A : Adm e m a) (d : AtLf e m a u evs 6656) (hz : u.pstate.z = decide ((nd m a).length % 8 = 0))
    (h8 : (nd m a).length % 8 = 0) :
    ∃ v, Seg e.base e.sha (ret e) u v [pev e.base 6656 (T0 e).sp] ∧
      AtLf e m a v (evs ++ [pev e.base 6656 (T0 e).sp]) 6672 := by
  obtain ⟨u1, s1, c1, j1⟩ := step_bcond_taken (ret := ret e) (d := 6672) d.pl.core.ctx d.pl.pc (by decide) i6656
    (by decide) (by simp [ConditionHolds, hz, h8])
  exact ⟨u1, s1, d.nil.step s1 c1 (good_pev1 A 6656) j1.regs j1.mem j1.pc⟩

/-- A `BitVector` whose length is not a multiple of 8: 5412. -/
theorem lr_len1 (A : Adm e m a) (d : AtLf e m a u evs 6656) (hz : u.pstate.z = decide ((nd m a).length % 8 = 0))
    (h8 : (nd m a).length % 8 ≠ 0) :
    ∃ v, Seg e.base e.sha (ret e) u v [pev e.base 6656 (T0 e).sp] ∧
      AtLf e m a v (evs ++ [pev e.base 6656 (T0 e).sp]) 6660 ∧ v.readReg64 (.gpr 14#5) = u.readReg64 (.gpr 14#5) := by
  obtain ⟨u1, s1, c1, j1⟩ := step_bcond_next (ret := ret e) d.pl.core.ctx d.pl.pc (by decide) i6656
    (by simp [ConditionHolds, hz, h8])
  exact ⟨u1, s1, d.nil.step s1 c1 (good_pev1 A 6656) j1.regs j1.mem j1.pc, j1.regs 14#5⟩

/-- The events of the last byte test: 6660 to 5420. -/
def lL3 (b S P : BitVec 64) : List Event := [bev b 6660 S false P 1, pev b 6664 S, pev b 6668 S]

/-- The last byte of a `BitVector` shifted by `length % 8`, to 5420. -/
theorem lr_last_pre (he : entry m a) (A : Adm e m a) (d : AtLf e m a u evs 6660)
    (hz : (nd m a).sszSize ≠ 0) (hfit : pos m a + (nd m a).sszSize ≤ endAddr m a)
    (x14 : u.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (nd m a).length &&& 7#64) :
    ∃ v, Seg e.base e.sha (ret e) u v
        [bev e.base 6660 (T0 e).sp false (BitVec.ofNat 64 (pos m a + (nd m a).sszSize - 1)) 1,
          pev e.base 6664 (T0 e).sp] ∧
      AtLf e m a v (evs ++ [bev e.base 6660 (T0 e).sp false (BitVec.ofNat 64 (pos m a + (nd m a).sszSize - 1)) 1,
          pev e.base 6664 (T0 e).sp]) 6668 ∧
      (v.readReg .W32 (.gpr 15#5)).toNat =
        (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) := by
  have e63 : endAddr m a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h
  have eA : BitVec.ofNat 64 (pos m a + (nd m a).sszSize) + 0xffffffffffffffff#64 =
      BitVec.ofNat 64 (pos m a + (nd m a).sszSize - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
    omega
  have rq := enc_rdv (m := m) (a := a) (x := pos m a + (nd m a).sszSize - 1) (by omega) (by omega) (by omega)
  obtain ⟨vq, cq⟩ := enc_byte he A d.pl.core.ctx rq
  obtain ⟨u1, s1, c1, r1⟩ := step_ldurb (ret := ret e) d.pl.core.ctx d.pl.pc (by decide) i6660 (by decide) (by decide)
    (by rw [d.x12, eA]; exact (d.pl.core.ctx.keep _).1 cq)
  rw [d.x12, eA] at s1 r1
  have g4 : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [bev e.base 6660 (T0 e).sp false (BitVec.ofNat 64 (pos m a + (nd m a).sszSize - 1)) 1] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact own_bev (by rw [sp_T0]; exact low0 A) fun i hi => ⟨fun c => absurd c (by decide), fun _ => by
      have : i = 0 := by omega
      subst this; left; simpa using rdv_readable rq⟩
  have d1 := d.nil.step' s1 c1 g4 (fun j _ _ h15 => r1.other j h15) r1.mem r1.pc
  obtain ⟨u2, s2, c2, r2⟩ := step_lsrv32 (ret := ret e) d1.pl.core.ctx d1.pl.pc (by decide) i6664 (by decide)
    (by decide)
  have d2 := d1.step' s2 c2 (good_pev1 A 6664) (fun j _ _ h15 => r2.other j h15) r2.mem r2.pc
  have lv := lsr_val (m (BitVec.ofNat 64 (pos m a + (nd m a).sszSize - 1))) (nd m a).length u1
    (by rw [r1.val, vq]) (by rw [r1.other _ (by decide), x14])
  have bq : (m (BitVec.ofNat 64 (pos m a + (nd m a).sszSize - 1))).toNat =
      (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat := rfl
  rw [bq] at lv
  have blt : (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat < 256 :=
    (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat_lt
  have rlt : (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) < 2 ^ 32 := by
    have := Nat.shiftRight_le (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat ((nd m a).length % 8)
    omega
  exact ⟨u2, s1.trans s2, d2, w32_val u2 15#5 rlt r2.val lv⟩

/-- A set padding bit: label 280 with code 15. -/
theorem lr_last_err (he : entry m a) (A : Adm e m a) (d : AtLf e m a u evs 6660)
    (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hz : (nd m a).sszSize ≠ 0)
    (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer) (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector)
    (hsc : scope m a = (nd m a).sszSize) (hfit : pos m a + (nd m a).sszSize ≤ endAddr m a)
    (hb : (nd m a).kind ≠ Ssz.Layout.kindBoolean) (hv : (nd m a).kind = Ssz.Layout.kindBitVector)
    (h8 : (nd m a).length % 8 ≠ 0)
    (x14 : u.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (nd m a).length &&& 7#64)
    (hbit : (Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≠ 0) :
    ∃ v, Seg e.base e.sha (ret e) u v
        (lL3 e.base (T0 e).sp (BitVec.ofNat 64 (pos m a + (nd m a).sszSize - 1)) ++
          [pev e.base 8368 (T0 e).sp, pev e.base 8372 (T0 e).sp]) ∧
      DoneErrA e m a v (evs ++ (lL3 e.base (T0 e).sp (BitVec.ofNat 64 (pos m a + (nd m a).sszSize - 1)) ++
          [pev e.base 8368 (T0 e).sp, pev e.base 8372 (T0 e).sp])) 15 := by
  have nb : ¬((nd m a).kind = Ssz.Layout.kindBoolean ∧ 1 < (Ssz.Layout.byteAt m (pos m a)).toNat) :=
    fun h => hb h.1
  obtain ⟨u2, s2, d2, w15⟩ := lr_last_pre he A d hz hfit x14
  obtain ⟨u3, s3, c3, j3⟩ := step_cbnz_taken (ret := ret e) (d := 8368) d2.pl.core.ctx d2.pl.pc (by decide) i6668
    (by decide) ((toNat_ne0 w15).mpr hbit)
  have d3 := d2.step s3 c3 (good_pev1 A 6668) j3.regs j3.mem j3.pc
  obtain ⟨v, sg, h⟩ := err_exit' (c := 15) A d3.pl.core d3.pl.pc (by simp [refusals]) (by
    rw [leaf_wv' hpl hz hk9 hk7 hsc hfit, if_neg nb, if_pos ⟨hv, h8, hbit⟩]; rfl)
  exact ⟨v, s2.trans (s3.trans sg), h⟩

/-- No set padding bit: 5424. -/
theorem lr_last_ok (he : entry m a) (A : Adm e m a) (d : AtLf e m a u evs 6660)
    (hz : (nd m a).sszSize ≠ 0) (hfit : pos m a + (nd m a).sszSize ≤ endAddr m a)
    (x14 : u.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (nd m a).length &&& 7#64)
    (hbit : ¬((Ssz.Layout.byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≠ 0)) :
    ∃ v, Seg e.base e.sha (ret e) u v (lL3 e.base (T0 e).sp (BitVec.ofNat 64 (pos m a + (nd m a).sszSize - 1))) ∧
      AtLf e m a v (evs ++ lL3 e.base (T0 e).sp (BitVec.ofNat 64 (pos m a + (nd m a).sszSize - 1))) 6672 := by
  obtain ⟨u2, s2, d2, w15⟩ := lr_last_pre he A d hz hfit x14
  obtain ⟨u3, s3, c3, j3⟩ := step_cbnz_next (ret := ret e) d2.pl.core.ctx d2.pl.pc (by decide) i6668
    (by apply BitVec.eq_of_toNat_eq; rw [w15]; simpa using hbit)
  exact ⟨u3, s2.trans s3, d2.step s3 c3 (good_pev1 A 6668) j3.regs j3.mem j3.pc⟩

end

end Ssz.ARM64.ssz_decode_value.Pub
