import SszProofs.X86_64.ssz_decode_value.PathB5

/-! Group (b) on x86-64: the `ByteList` part, 498 to 541.

`Setup.bl_head`: 498 `cmp 8(%r12), %rbp` (LIMIT), 509 to 523 (TRUNCATED), 529 to 537: `cursor.pos`
moves to `pos + scope`, `r8 := cursor.next`; then `Setup.bl_store`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore finish_ok)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt step_part)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
/-- The `ByteList` part from 498. -/
theorem bl_head {SB : Bytes → Args → Nat} (hSB : 2 ^ 72 ≤ SB m a) (j1967 : J1967 SB e m a) {u : Cpu} {n : Nat}
    {r bb : Nat} {stp : DState} (b : Bd e m a u n stp) (pc : u.rip = pcOf dv e.link 498)
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r bb stp) (hk : (nd m a).kind = kindByteList)
    (rk : Rk u r bb (scope m a)) (hnb : n ≤ 2 ^ 57) : Fin SB e m a := by
  have he := h.entry
  obtain ⟨hw0, hpos, hbn⟩ := partAt_facts he hp
  have hS := scope_lt64 m a
  have hE := e56_of_entry he
  have hE64 := end_lt64 m a
  have hPE := pe_of_entry he
  have hL := nd_length_lt m a
  have hwk := step_bl hp hk
  -- 498: cmp 8(%r12), %rbp
  obtain ⟨v1, b1, r1, m1, g1, f1⟩ := h.bd_cmpRM b (j := 498) (len := 5) (r := .rbp) (base := .r12) (disp := 8#64)
    i498_l pc (h.len_safe b.core)
  have lw := h.len_word b.core b.cur
  have fl1 : Cc.a.eval v1.flags = decide ((nd m a).length < scope m a) := by
    rw [f1, a_sub', rk.2.2, lw, toNat_ofNat_lt hL, toNat_ofNat_lt hS]
  have rk1 : Rk v1 r bb (scope m a) := rk.same g1
  by_cases hLS : (nd m a).length < scope m a
  · -- 503: ja 2056 (LIMIT)
    have hold : Cc.a.eval v1.flags = true := by rw [fl1]; exact decide_eq_true hLS
    have b2 := h.bd_jt b1 (j := 503) (len := 6) (c := .a) (d := 0x60b#64) i503_l r1 2056 (by decide)
      (by rw [offset_eq]; rfl) hold
    exact h.refuse_bd (J := 2056) b2 i2056_l i2061_l rfl (by rw [offset_eq]; rfl) (c := Ssz.Status.LIMIT)
      (by decide) (by decide) (by omega) (by rw [walk_step, hwk, if_pos hLS]; rfl)
  have hold : Cc.a.eval v1.flags = false := by rw [fl1]; exact decide_eq_false hLS
  have b2 := h.bd_jn b1 (j := 503) (len := 6) (c := .a) (d := 0x60b#64) i503_l r1 hold
  have rk2 : Rk _ r bb (scope m a) := rk1.same (fun _ => rfl)
  -- 509: rsi := cursor.pos
  obtain ⟨v3, b3, r3, m3, x3, g3, _⟩ := h.bd_ld b2 (j := 509) (len := 4) (dst := .rsi) (base := .r13) (disp := 0#64)
    (by decide) i509_l rfl (h.cur_safe b2.core 0 (Or.inl rfl))
  have rsi3 : v3.regs.get .rsi = nv stp.pos := by rw [x3]; exact h.cur0_word b2.core b2.cur
  have rk3 : Rk v3 r bb (scope m a) := rk2.step g3 (by decide)
  -- 513: rax := ctx.end
  obtain ⟨v4, b4, r4, m4, x4, g4, _⟩ := h.bd_ld b3 (j := 513) (len := 4) (dst := .rax) (base := .rbx) (disp := 0x18#64)
    (by decide) i513_l r3 (h.ctx_safe b3.core 24 (by omega))
  have rax4 : v4.regs.get .rax = nv (endAddr m a) := by rw [x4]; exact h.end_word b3.core b3.cur
  have rk4 : Rk v4 r bb (scope m a) := rk3.step g4 (by decide)
  have rsi4 : v4.regs.get .rsi = nv stp.pos := by rw [g4 _ (by decide)]; exact rsi3
  -- 517: rax := rax - rsi
  obtain ⟨v5, b5, r5, m5, x5, g5⟩ := h.bd_subRR b4 (j := 517) (len := 3) (d := .rax) (r := .rsi) (by decide) i517_l r4
  have rax5 : v5.regs.get .rax = nv (endAddr m a - stp.pos) := by
    rw [x5, rax4, rsi4, nv_sub (by omega) hE64]
  have rk5 : Rk v5 r bb (scope m a) := rk4.step g5 (by decide)
  have rsi5 : v5.regs.get .rsi = nv stp.pos := by rw [g5 _ (by decide)]; exact rsi4
  -- 520: cmp rax, rbp
  obtain ⟨v6, b6, r6, m6, g6, f6⟩ := h.bd_cmpRR b5 (j := 520) (len := 3) (r := .rax) (s := .rbp) i520_l r5
  have fl6 : Cc.b.eval v6.flags = decide (endAddr m a - stp.pos < scope m a) := by
    rw [f6, b_sub, rax5, rk5.2.2, toNat_ofNat_lt (by omega), toNat_ofNat_lt hS]
  have rk6 : Rk v6 r bb (scope m a) := rk5.same g6
  have rsi6 : v6.regs.get .rsi = nv stp.pos := by rw [g6]; exact rsi5
  by_cases hT : endAddr m a < stp.pos + scope m a
  · -- 523: jb 2035 (TRUNCATED)
    have hold6 : Cc.b.eval v6.flags = true := by
      rw [fl6]; exact decide_eq_true (by omega)
    have b7 := h.bd_jt b6 (j := 523) (len := 6) (c := .b) (d := 0x5e2#64) i523_l r6 2035 (by decide)
      (by rw [offset_eq]; rfl) hold6
    exact h.refuse_bd (J := 2035) b7 i2035_l i2040_l rfl (by rw [offset_eq]; rfl) (c := Ssz.Status.TRUNCATED)
      (by decide) (by decide) (by omega) (by rw [walk_step, hwk, if_neg hLS, if_pos hT]; rfl)
  have hold6 : Cc.b.eval v6.flags = false := by
    rw [fl6]; exact decide_eq_false (by omega)
  have b7 := h.bd_jn b6 (j := 523) (len := 6) (c := .b) (d := 0x5e2#64) i523_l r6 hold6
  have rk7 : Rk _ r bb (scope m a) := rk6.same (fun _ => rfl)
  have rsi7 : ({v6 with rip := pcOf dv e.link (523 + 6)} : Cpu).regs.get .rsi = nv stp.pos := rsi6
  have hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (blSt m a r bb stp)) := by
    rw [hwk, if_neg hLS, if_neg hT]
  -- 529: rax := rsi + rbp
  obtain ⟨v8, b8, r8, m8, x8, g8, _⟩ := h.bd_leaIdx b7 (j := 529) (len := 4) (dst := .rax) (base := .rsi) (idx := .rbp)
    (disp := 0#64) (by decide) i529_l rfl
  have rax8 : v8.regs.get .rax = nv (stp.pos + scope m a) := by
    rw [x8, rsi7, rk7.2.2]
    have e1 : nv (scope m a) * 1 = nv (scope m a) := by simp
    rw [e1, BitVec.add_zero, nv_addm (by omega)]
  have rk8 : Rk v8 r bb (scope m a) := rk7.step g8 (by decide)
  have rsi8 : v8.regs.get .rsi = nv stp.pos := by rw [g8 _ (by decide)]; exact rsi7
  -- 533: cursor.pos := rax
  obtain ⟨v9, b9, r9, m9, g9⟩ := h.bd_stPos b8 (j := 533) (len := 4) (src := .rax) i533_l r8
    (x := stp.pos + scope m a) (by omega) rax8
  have rk9 : Rk v9 r bb (scope m a) := rk8.same g9
  have rsi9 : v9.regs.get .rsi = nv stp.pos := by rw [g9]; exact rsi8
  -- 537: r8 := cursor.next
  obtain ⟨v10, b10, r10, m10, x10, g10, _⟩ := h.bd_ld b9 (j := 537) (len := 4) (dst := .r8) (base := .r13)
    (disp := 8#64) (by decide) i537_l r9 (h.cur_safe b9.core 8 (Or.inr rfl))
  have w8 := h.cur8_word b9.core b9.cur
  have r8_10 : v10.regs.get .r8 = nv stp.next := by rw [x10]; exact w8
  have rk10 : Rk v10 r bb (scope m a) := rk9.step g10 (by decide)
  have rsi10 : v10.regs.get .rsi = nv stp.pos := by rw [g10 _ (by decide)]; exact rsi9
  exact h.bl_store hSB j1967 hp b10 r10 rk10 rsi10 r8_10 hT (by omega) hstep

end Setup

end Ssz.X86_64.ssz_decode_value
