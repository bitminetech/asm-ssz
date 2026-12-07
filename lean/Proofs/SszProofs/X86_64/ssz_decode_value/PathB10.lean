import SszProofs.X86_64.ssz_decode_value.PathB9

/-! Group (b) on x86-64: the zero scan of a `BitList` whose last byte is zero (offsets 650 to 672).

`Setup.bs_loop`: from 653 with `RCX = pos + k` and the first `k` bytes zero: every way out is a
refusal, `NO_DELIMITER` (all bytes zero) or `TRAILING_ZEROS` (a non-zero byte before the last). -/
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
theorem bs_loop {SB : Bytes → Args → Nat} (hSB : 2 ^ 72 ≤ SB m a) {r bb : Nat} {stp : DState}
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r bb stp) (hk : (nd m a).kind = kindBitList)
    (hT : ¬endAddr m a < stp.pos + scope m a) (hS0 : ¬scope m a = 0) (hl : lastB m a stp = 0)
    (hpos : stp.pos = pos m a) (hS57 : scope m a < 2 ^ 57) (k : Nat) (v : Cpu) (n : Nat) (hkS : k ≤ scope m a)
    (b : Bd e m a v n stp) (pc : v.rip = pcOf dv e.link 653) (rk : Rk v r bb (scope m a))
    (rcx : v.regs.get .rcx = nv (stp.pos + k)) (rdi : v.regs.get .rdi = nv (stp.pos + scope m a))
    (hz : ∀ i < k, (byteAt m (stp.pos + i)).toNat = 0) (hn : n + 6 * (scope m a - k) ≤ 2 ^ 60) :
    Fin SB e m a := by
  have he := h.entry
  have hE := e56_of_entry he
  have hPE := pe_of_entry he
  -- 653: cmp rcx, rdi; 656: jae 2070
  obtain ⟨v1, b1, r1, m1, g1, f1⟩ := h.bd_cmpRR b (j := 653) (len := 3) (r := .rcx) (s := .rdi) i653_l pc
  have rk1 : Rk v1 r bb (scope m a) := rk.same g1
  have fl1 : Cc.ae.eval v1.flags = decide (scope m a ≤ k) := by
    rw [f1, ae_sub, rcx, rdi, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    exact decide_eq_decide.mpr (by omega)
  by_cases hkS' : scope m a ≤ k
  · have hold : Cc.ae.eval v1.flags = true := by rw [fl1]; exact decide_eq_true hkS'
    have b2 := h.bd_jt b1 (j := 656) (len := 6) (c := .ae) (d := 0x580#64) i656_l r1 2070 (by decide)
      (by rw [offset_eq]; rfl) hold
    have hall : (List.range (scope m a)).all (fun i => (byteAt m (stp.pos + i)).toNat = 0) = true := by
      rw [List.all_eq_true]
      intro i hi
      exact decide_eq_true (hz i (by have := List.mem_range.mp hi; omega))
    exact h.refuse_bd (J := 2070) b2 i2070_l i2075_l rfl (by rw [offset_eq]; rfl) (c := Ssz.Status.NO_DELIMITER)
      (by decide) (by decide) (by omega) (by rw [step_bits_zero hp hk hT hS0 hl, if_pos hall]; rfl)
  have hold : Cc.ae.eval v1.flags = false := by rw [fl1]; exact decide_eq_false hkS'
  have b2 := h.bd_jn b1 (j := 656) (len := 6) (c := .ae) (d := 0x580#64) i656_l r1 hold
  have rk2 : Rk _ r bb (scope m a) := rk1.same (fun _ => rfl)
  have rcx2 : ({v1 with rip := pcOf dv e.link (656 + 6)} : Cpu).regs.get .rcx = nv (stp.pos + k) := by
    show v1.regs.get .rcx = _; rw [g1]; exact rcx
  have rdi2 : ({v1 with rip := pcOf dv e.link (656 + 6)} : Cpu).regs.get .rdi = nv (stp.pos + scope m a) := by
    show v1.regs.get .rdi = _; rw [g1]; exact rdi
  have wb : Within (pos m a) (endAddr m a - pos m a) (nv (stp.pos + k)) := by
    unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
  have encB := h.enc_byte b2.cur _ wb
  -- 662: edx := byte at rcx
  obtain ⟨v3, b3, r3, m3, x3, g3⟩ := h.bd_ldB b2 (j := 662) (len := 3) (dst := .rdx) (base := .rcx) (disp := 0#64)
    (by decide) i662_l rfl (fun i hi => by
      right; apply allowed_rd; left; right; right; right
      have hi0 : i = 0 := by omega
      subst hi0
      rw [rcx2]
      simp only [BitVec.add_zero]
      exact wb)
  have hb256 : (byteAt m (stp.pos + k)).toNat < 256 := (byteAt m (stp.pos + k)).toBitVec.isLt
  have rdx3 : v3.regs.get .rdx = nv (byteAt m (stp.pos + k)).toNat := by
    rw [x3, rcx2, BitVec.add_zero, encB]
    unfold byteAt
    rfl
  have rk3 : Rk v3 r bb (scope m a) := rk2.step g3 (by decide)
  have rcx3 : v3.regs.get .rcx = nv (stp.pos + k) := by rw [g3 _ (by decide)]; exact rcx2
  have rdi3 : v3.regs.get .rdi = nv (stp.pos + scope m a) := by rw [g3 _ (by decide)]; exact rdi2
  -- 665: inc rcx
  obtain ⟨v4, b4, r4, m4, x4, g4⟩ := h.bd_inc b3 (j := 665) (len := 3) (r := .rcx) (by decide) i665_l r3
  have rcx4 : v4.regs.get .rcx = nv (stp.pos + (k + 1)) := by
    rw [x4, rcx3, show (1#64 : Val) = nv 1 from rfl, nv_addm (by omega), ← Nat.add_assoc]
  have rk4 : Rk v4 r bb (scope m a) := rk3.step g4 (by decide)
  have rdi4 : v4.regs.get .rdi = nv (stp.pos + scope m a) := by rw [g4 _ (by decide)]; exact rdi3
  have rdx4 : v4.regs.get .rdx = nv (byteAt m (stp.pos + k)).toNat := by rw [g4 _ (by decide)]; exact rdx3
  -- 668: test edx, edx; 670: je 653
  obtain ⟨v5, b5, r5, m5, g5, z5⟩ := h.bd_testD b4 (j := 668) (len := 2) (r := .rdx) i668_l r4
  have zl : v5.flags.zf = decide ((byteAt m (stp.pos + k)).toNat = 0) := by
    rw [z5, rdx4, nv_andD (by omega)]
    apply decide_eq_decide.mpr
    constructor
    · intro c0; exact nv_inj' (by omega) (by omega) (c0.trans (by rfl : (0#64) = nv 0))
    · intro c0; rw [c0]; rfl
  have rk5 : Rk v5 r bb (scope m a) := rk4.same g5
  have rcx5 : v5.regs.get .rcx = nv (stp.pos + (k + 1)) := by rw [g5]; exact rcx4
  have rdi5 : v5.regs.get .rdi = nv (stp.pos + scope m a) := by rw [g5]; exact rdi4
  by_cases hbk : (byteAt m (stp.pos + k)).toNat = 0
  · have hold5 : Cc.e.eval v5.flags = true := by simp [Cc.eval, zl, hbk]
    have b6 := h.bd_jt b5 (j := 670) (len := 2) (c := .e) (d := 0xffffffffffffffed#64) i670_l r5 653 (by decide)
      (by rw [offset_eq]; rfl) hold5
    exact bs_loop (hSB := hSB) (hp := hp) (hk := hk) (hT := hT) (hS0 := hS0) (hl := hl) (hpos := hpos)
      (hS57 := hS57) (k := k + 1) (v := _) (n := _) (hkS := by omega) (b := b6) (pc := rfl)
      (rk := rk5.same (fun _ => rfl)) (rcx := rcx5) (rdi := rdi5) (hz := fun i hi => by
        by_cases hik : i = k
        · subst hik; exact hbk
        · exact hz i (by omega)) (hn := by omega)
  · have hold5 : Cc.e.eval v5.flags = false := by simp [Cc.eval, zl, hbk]
    have b6 := h.bd_jn b5 (j := 670) (len := 2) (c := .e) (d := 0xffffffffffffffed#64) i670_l r5 hold5
    have b7 := h.bd_jmp b6 (j := 672) (len := 5) (d := 0x578#64) i672_l rfl 2077 (by decide)
      (by rw [offset_eq]; rfl)
    have hall : ¬(List.range (scope m a)).all (fun i => (byteAt m (stp.pos + i)).toNat = 0) = true := by
      intro hc
      have := List.all_eq_true.mp hc k (List.mem_range.mpr (by omega))
      exact hbk (of_decide_eq_true this)
    exact h.refuse_bd (J := 2077) b7 i2077_l i2082_l rfl (by rw [offset_eq]; rfl) (c := Ssz.Status.TRAILING_ZEROS)
      (by decide) (by decide) (by omega) (by rw [step_bits_zero hp hk hT hS0 hl, if_neg hall]; rfl)
termination_by scope m a - k
decreasing_by omega

end Setup

end Ssz.X86_64.ssz_decode_value
