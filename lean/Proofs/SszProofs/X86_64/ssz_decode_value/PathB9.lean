import SszProofs.X86_64.ssz_decode_value.PathB8

/-! Group (b) on x86-64: the `BitList` part (label 33), the walk and the head 609 to 648.

- `lastB`, `bsSt`, `step_bits_*`: `decBitList` as the code takes its branches.
- `Setup.bs_head`: 609 to 648: TRUNCATED, EMPTY_ENCODING, then the last byte; continues at 650
  (last byte zero) or 677 (not zero) through the continuations `kz` and `knz`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore finish_ok)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt step_part)
open Crypto.ARM64.Imported (DataAccess)

/-- The last byte of the `BitList` encoding. -/
def lastB (m : Bytes) (a : Args) (stp : DState) : Nat := (byteAt m (stp.pos + scope m a - 1)).toNat

/-- The accepted `BitList` state with the delimiter at bit `d` of the last byte. -/
def bsSt (m : Bytes) (a : Args) (r bb : Nat) (stp : DState) (d : Nat) : DState :=
  let bits := d + 8 * (scope m a - 1)
  let data := (bits + 7) / 8
  let c := stp.next
  let st1 := ({ stp with pos := stp.pos + scope m a }.store (partRefWrite r c bb bits)).store
    (c, bytesAt m stp.pos data)
  let st2 := if d = 0 then st1 else st1.store (c + data - 1,
    ⟨#[byteAt m (stp.pos + data - 1) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩)
  { st2 with next := c + roundUp8 data }

section
variable {m : Bytes} {a : Args} {r bb : Nat} {stp : DState}

theorem step_bits {hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r bb stp}
    (hk : (nd m a).kind = kindBitList) :
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (decBitList m (nd m a) r bb (scope m a) (endAddr m a) stp) := by
  rw [step_part hp (kid m a)]
  unfold decPart
  rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk]

theorem step_bits_trunc (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r bb stp)
    (hk : (nd m a).kind = kindBitList) (hT : endAddr m a < stp.pos + scope m a) :
    walk m a = .error Ssz.Status.TRUNCATED := by
  rw [walk_step, step_bits (hp := hp) hk]
  unfold decBitList
  rw [if_pos hT]; rfl

theorem step_bits_empty (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r bb stp)
    (hk : (nd m a).kind = kindBitList) (hT : ¬endAddr m a < stp.pos + scope m a) (hS : scope m a = 0) :
    walk m a = .error Ssz.Status.EMPTY_ENCODING := by
  rw [walk_step, step_bits (hp := hp) hk]
  unfold decBitList
  rw [if_neg hT, if_pos hS]; rfl

theorem step_bits_zero (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r bb stp)
    (hk : (nd m a).kind = kindBitList) (hT : ¬endAddr m a < stp.pos + scope m a) (hS : ¬scope m a = 0)
    (hl : lastB m a stp = 0) :
    walk m a = decFinish (slotRef m a)
      (if (List.range (scope m a)).all (fun k => (byteAt m (stp.pos + k)).toNat = 0) then
        .error Ssz.Status.NO_DELIMITER else .error Ssz.Status.TRAILING_ZEROS) := by
  rw [walk_step, step_bits (hp := hp) hk]
  unfold decBitList
  rw [if_neg hT, if_neg hS]
  unfold lastB at hl
  simp only [hl, if_true]

theorem step_bits_limit (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r bb stp)
    (hk : (nd m a).kind = kindBitList) (hT : ¬endAddr m a < stp.pos + scope m a) (hS : ¬scope m a = 0)
    (hl : lastB m a stp ≠ 0)
    (hL : (nd m a).length < Nat.log2 (lastB m a stp) + 8 * (scope m a - 1)) :
    walk m a = .error Ssz.Status.LIMIT := by
  rw [walk_step, step_bits (hp := hp) hk]
  unfold decBitList
  rw [if_neg hT, if_neg hS]
  unfold lastB at hl hL
  simp only [if_neg hl, if_pos hL]; rfl

theorem step_bits_ok (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r bb stp)
    (hk : (nd m a).kind = kindBitList) (hT : ¬endAddr m a < stp.pos + scope m a) (hS : ¬scope m a = 0)
    (hl : lastB m a stp ≠ 0)
    (hL : ¬(nd m a).length < Nat.log2 (lastB m a stp) + 8 * (scope m a - 1)) :
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (bsSt m a r bb stp (Nat.log2 (lastB m a stp)))) := by
  rw [step_bits (hp := hp) hk]
  unfold decBitList
  rw [if_neg hT, if_neg hS]
  unfold lastB at hl hL
  simp only [if_neg hl, if_neg hL]
  rfl

end

theorem nv_pred {x : Nat} (hx : 1 ≤ x) (hx64 : x < 2 ^ 64) : nv x + 0xffffffffffffffff#64 = nv (x - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_ofNat_lt hx64, toNat_ofNat_lt (by omega)]
  simp
  omega

theorem nv_andD {x : Nat} (hx : x < 2 ^ 32) : nv x &&& Size.d.mask = nv x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofNat_lt (by omega), show Size.d.mask.toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
/-- The `BitList` part, 609 to 648. -/
theorem bs_head {SB : Bytes → Args → Nat} (hSB : 2 ^ 72 ≤ SB m a) {u : Cpu} {n : Nat}
    {r bb : Nat} {stp : DState} (b : Bd e m a u n stp) (pc : u.rip = pcOf dv e.link 609)
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r bb stp) (hk : (nd m a).kind = kindBitList)
    (rk : Rk u r bb (scope m a)) (hnb : n ≤ 2 ^ 57)
    (kz : ∀ (v : Cpu) (n' : Nat), Bd e m a v n' stp → v.rip = pcOf dv e.link 650 → Rk v r bb (scope m a) →
      v.regs.get .rsi = nv stp.pos → v.regs.get .rdi = nv (stp.pos + scope m a) → n' ≤ 2 ^ 58 →
      ¬endAddr m a < stp.pos + scope m a → ¬scope m a = 0 → lastB m a stp = 0 → Fin SB e m a)
    (knz : ∀ (v : Cpu) (n' : Nat), Bd e m a v n' stp → v.rip = pcOf dv e.link 677 → Rk v r bb (scope m a) →
      v.regs.get .rsi = nv stp.pos → v.regs.get .rdi = nv (stp.pos + scope m a) →
      v.regs.get .rax = nv (lastB m a stp) → n' ≤ 2 ^ 58 →
      ¬endAddr m a < stp.pos + scope m a → ¬scope m a = 0 → lastB m a stp ≠ 0 → Fin SB e m a) :
    Fin SB e m a := by
  have he := h.entry
  obtain ⟨hw0, hpos, hbn⟩ := partAt_facts he hp
  have hS := scope_lt64 m a
  have hE := e56_of_entry he
  have hE64 := end_lt64 m a
  have hPE := pe_of_entry he
  -- 609: rsi := cursor.pos
  obtain ⟨v1, b1, r1, m1, x1, g1, _⟩ := h.bd_ld b (j := 609) (len := 4) (dst := .rsi) (base := .r13) (disp := 0#64)
    (by decide) i609_l pc (h.cur_safe b.core 0 (Or.inl rfl))
  have rsi1 : v1.regs.get .rsi = nv stp.pos := by rw [x1]; exact h.cur0_word b.core b.cur
  have rk1 : Rk v1 r bb (scope m a) := rk.step g1 (by decide)
  -- 613: rdi := ctx.end
  obtain ⟨v2, b2, r2, m2, x2, g2, _⟩ := h.bd_ld b1 (j := 613) (len := 4) (dst := .rdi) (base := .rbx) (disp := 0x18#64)
    (by decide) i613_l r1 (h.ctx_safe b1.core 24 (by omega))
  have rdi2 : v2.regs.get .rdi = nv (endAddr m a) := by rw [x2]; exact h.end_word b1.core b1.cur
  have rk2 : Rk v2 r bb (scope m a) := rk1.step g2 (by decide)
  have rsi2 : v2.regs.get .rsi = nv stp.pos := by rw [g2 _ (by decide)]; exact rsi1
  -- 617: rdi := rdi - rsi
  obtain ⟨v3, b3, r3, m3, x3, g3⟩ := h.bd_subRR b2 (j := 617) (len := 3) (d := .rdi) (r := .rsi) (by decide) i617_l r2
  have rdi3 : v3.regs.get .rdi = nv (endAddr m a - stp.pos) := by
    rw [x3, rdi2, rsi2, nv_sub (by omega) hE64]
  have rk3 : Rk v3 r bb (scope m a) := rk2.step g3 (by decide)
  have rsi3 : v3.regs.get .rsi = nv stp.pos := by rw [g3 _ (by decide)]; exact rsi2
  -- 620: cmp rdi, rbp
  obtain ⟨v4, b4, r4, m4, g4, f4⟩ := h.bd_cmpRR b3 (j := 620) (len := 3) (r := .rdi) (s := .rbp) i620_l r3
  have fl4 : Cc.b.eval v4.flags = decide (endAddr m a - stp.pos < scope m a) := by
    rw [f4, b_sub, rdi3, rk3.2.2, toNat_ofNat_lt (by omega), toNat_ofNat_lt hS]
  have rk4 : Rk v4 r bb (scope m a) := rk3.same g4
  have rsi4 : v4.regs.get .rsi = nv stp.pos := by rw [g4]; exact rsi3
  by_cases hT : endAddr m a < stp.pos + scope m a
  · -- 623: jb 2035 (TRUNCATED)
    have hold : Cc.b.eval v4.flags = true := by rw [fl4]; exact decide_eq_true (by omega)
    have b5 := h.bd_jt b4 (j := 623) (len := 6) (c := .b) (d := 0x57e#64) i623_l r4 2035 (by decide)
      (by rw [offset_eq]; rfl) hold
    exact h.refuse_bd (J := 2035) b5 i2035_l i2040_l rfl (by rw [offset_eq]; rfl) (c := Ssz.Status.TRUNCATED)
      (by decide) (by decide) (by omega) (step_bits_trunc hp hk hT)
  have hold : Cc.b.eval v4.flags = false := by rw [fl4]; exact decide_eq_false (by omega)
  have b5 := h.bd_jn b4 (j := 623) (len := 6) (c := .b) (d := 0x57e#64) i623_l r4 hold
  have rk5 : Rk _ r bb (scope m a) := rk4.same (fun _ => rfl)
  have rsi5 : ({v4 with rip := pcOf dv e.link (623 + 6)} : Cpu).regs.get .rsi = nv stp.pos := rsi4
  -- 629: rdi := rsi + rbp
  obtain ⟨v6, b6, r6, m6, x6, g6, _⟩ := h.bd_leaIdx b5 (j := 629) (len := 4) (dst := .rdi) (base := .rsi) (idx := .rbp)
    (disp := 0#64) (by decide) i629_l rfl
  have rdi6 : v6.regs.get .rdi = nv (stp.pos + scope m a) := by
    rw [x6, rsi5, rk5.2.2]
    have e1 : nv (scope m a) * 1 = nv (scope m a) := by simp
    rw [e1, BitVec.add_zero, nv_addm (by omega)]
  have rk6 : Rk v6 r bb (scope m a) := rk5.step g6 (by decide)
  have rsi6 : v6.regs.get .rsi = nv stp.pos := by rw [g6 _ (by decide)]; exact rsi5
  -- 633: test rbp, rbp
  obtain ⟨v7, b7, r7, m7, g7, z7⟩ := h.bd_testQ b6 (j := 633) (len := 3) (r := .rbp) i633_l r6
  have rk7 : Rk v7 r bb (scope m a) := rk6.same g7
  have rsi7 : v7.regs.get .rsi = nv stp.pos := by rw [g7]; exact rsi6
  have rdi7 : v7.regs.get .rdi = nv (stp.pos + scope m a) := by rw [g7]; exact rdi6
  by_cases hS0 : scope m a = 0
  · -- 636: je 2063 (EMPTY_ENCODING)
    have hold : Cc.e.eval v7.flags = true := by
      simp [Cc.eval, z7, rk6.2.2, hS0]
    have b8 := h.bd_jt b7 (j := 636) (len := 6) (c := .e) (d := 0x58d#64) i636_l r7 2063 (by decide)
      (by rw [offset_eq]; rfl) hold
    exact h.refuse_bd (J := 2063) b8 i2063_l i2068_l rfl (by rw [offset_eq]; rfl)
      (c := Ssz.Status.EMPTY_ENCODING) (by decide) (by decide) (by omega) (step_bits_empty hp hk hT hS0)
  have hold : Cc.e.eval v7.flags = false := by
    simp [Cc.eval, z7, rk6.2.2]
    intro c0
    have := nv_inj' (by omega) (by omega) (c0.trans (by rfl : (0#64) = nv 0))
    exact hS0 this
  have b8 := h.bd_jn b7 (j := 636) (len := 6) (c := .e) (d := 0x58d#64) i636_l r7 hold
  have rk8 : Rk _ r bb (scope m a) := rk7.same (fun _ => rfl)
  have rsi8 : ({v7 with rip := pcOf dv e.link (636 + 6)} : Cpu).regs.get .rsi = nv stp.pos := rsi7
  have rdi8 : ({v7 with rip := pcOf dv e.link (636 + 6)} : Cpu).regs.get .rdi = nv (stp.pos + scope m a) := rdi7
  -- 642: eax := byte at rdi - 1
  have hP1 : 1 ≤ stp.pos + scope m a := by omega
  have hwith : Within (pos m a) (endAddr m a - pos m a) (nv (stp.pos + scope m a - 1)) := by
    unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
  have encB := h.enc_byte b8.cur (nv (stp.pos + scope m a - 1)) hwith
  obtain ⟨v9, b9, r9, m9, x9, g9⟩ := h.bd_ldB b8 (j := 642) (len := 4) (dst := .rax) (base := .rdi)
    (disp := 0xffffffffffffffff#64) (by decide) i642_l rfl (fun k hk => by
      right; apply allowed_rd; left; right; right; right
      have hk0 : k = 0 := by omega
      subst hk0
      rw [rdi8, nv_pred hP1 (by omega), BitVec.add_zero]
      exact hwith)
  have rax9 : v9.regs.get .rax = nv (lastB m a stp) := by
    rw [x9, rdi8, nv_pred hP1 (by omega), encB]
    unfold lastB byteAt
    rfl
  have rk9 : Rk v9 r bb (scope m a) := rk8.step g9 (by decide)
  have rsi9 : v9.regs.get .rsi = nv stp.pos := by rw [g9 _ (by decide)]; exact rsi8
  have rdi9 : v9.regs.get .rdi = nv (stp.pos + scope m a) := by rw [g9 _ (by decide)]; exact rdi8
  -- 646: test eax, eax
  obtain ⟨v10, b10, r10, m10, g10, z10⟩ := h.bd_testD b9 (j := 646) (len := 2) (r := .rax) i646_l r9
  have hl256 : lastB m a stp < 256 := (byteAt m (stp.pos + scope m a - 1)).toBitVec.isLt
  have zl : v10.flags.zf = decide (lastB m a stp = 0) := by
    rw [z10, rax9, nv_andD (by omega)]
    apply decide_eq_decide.mpr
    constructor
    · intro c0; exact nv_inj' (by omega) (by omega) (c0.trans (by rfl : (0#64) = nv 0))
    · intro c0; rw [c0]; rfl
  have rk10 : Rk v10 r bb (scope m a) := rk9.same g10
  have rsi10 : v10.regs.get .rsi = nv stp.pos := by rw [g10]; exact rsi9
  have rdi10 : v10.regs.get .rdi = nv (stp.pos + scope m a) := by rw [g10]; exact rdi9
  have rax10 : v10.regs.get .rax = nv (lastB m a stp) := by rw [g10]; exact rax9
  by_cases hl0 : lastB m a stp = 0
  · have hold : Cc.ne.eval v10.flags = false := by simp [Cc.eval, zl, hl0]
    have b11 := h.bd_jn b10 (j := 648) (len := 2) (c := .ne) (d := 0x1b#64) i648_l r10 hold
    exact kz _ _ b11 rfl (rk10.same (fun _ => rfl)) rsi10 rdi10 (by omega) hT hS0 hl0
  · have hold : Cc.ne.eval v10.flags = true := by simp [Cc.eval, zl, hl0]
    have b11 := h.bd_jt b10 (j := 648) (len := 2) (c := .ne) (d := 0x1b#64) i648_l r10 677 (by decide)
      (by rw [offset_eq]; rfl) hold
    exact knz _ _ b11 rfl (rk10.same (fun _ => rfl)) rsi10 rdi10 rax10 (by omega) hT hS0 hl0

end Setup

end Ssz.X86_64.ssz_decode_value
