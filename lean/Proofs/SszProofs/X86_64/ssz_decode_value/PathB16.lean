import SszProofs.X86_64.ssz_decode_value.PathB15

/-! Group (b) on x86-64: the `BitList` part from 677 (last byte not zero), the whole part from 609. -/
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
/-- 677 to 704: the delimiter bit, the bit count against the length. -/
theorem bs_nz {SB : Bytes → Args → Nat} (hSB : 2 ^ 72 ≤ SB m a) (j1967 : J1967 SB e m a) {r bb : Nat}
    {stp : DState} (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r bb stp)
    (hk : (nd m a).kind = kindBitList) {u : Cpu} {n : Nat} (b : Bd e m a u n stp)
    (pc : u.rip = pcOf dv e.link 677) (rk : Rk u r bb (scope m a)) (hpos : stp.pos = pos m a)
    (hS57 : scope m a < 2 ^ 57) (rsi : u.regs.get .rsi = nv stp.pos)
    (rdi : u.regs.get .rdi = nv (stp.pos + scope m a)) (rax : u.regs.get .rax = nv (lastB m a stp))
    (hnb : n ≤ 2 ^ 58) (hT : ¬endAddr m a < stp.pos + scope m a) (hS0 : ¬scope m a = 0)
    (hl : lastB m a stp ≠ 0) : Fin SB e m a := by
  have he := h.entry
  have hS := scope_lt64 m a
  have hL := nd_length_lt m a
  have hl256 : lastB m a stp < 256 := (byteAt m (stp.pos + scope m a - 1)).toBitVec.isLt
  obtain ⟨hv1, hv2⟩ := bsrD_val hl hl256
  have hd8 : Nat.log2 (lastB m a stp) < 8 := (Nat.log2_lt hl).mpr (by omega)
  -- 677: bsr %eax, %ecx
  obtain ⟨v1, b1, r1, m1, x1, g1⟩ := h.bd_bsr b (j := 677) (len := 3) (d := .rcx) (r := .rax) (by decide) i677_l pc
    (by rw [rax]; exact hv2)
  have rcx1 : v1.regs.get .rcx = nv (Nat.log2 (lastB m a stp)) := by rw [x1, rax]; exact hv1
  have rk1 : Rk v1 r bb (scope m a) := rk.step g1 (by decide)
  have rsi1 : v1.regs.get .rsi = nv stp.pos := by rw [g1 _ (by decide)]; exact rsi
  have rdi1 : v1.regs.get .rdi = nv (stp.pos + scope m a) := by rw [g1 _ (by decide)]; exact rdi
  have rax1 : v1.regs.get .rax = nv (lastB m a stp) := by rw [g1 _ (by decide)]; exact rax
  -- 680: local 0x60 := rcx
  obtain ⟨v2, b2, r2, g2, hk2, l60_2, lk2⟩ := h.bd_stLocal b1 (j := 680) (len := 5) (src := .rcx) (d := 0x60)
    ⟨by omega, by omega⟩ i680_l r1
  have l60 : v2.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv (Nat.log2 (lastB m a stp)) := by rw [l60_2, rcx1]
  have rk2 : Rk v2 r bb (scope m a) := rk1.same g2
  have rsi2 : v2.regs.get .rsi = nv stp.pos := by rw [g2]; exact rsi1
  have rdi2 : v2.regs.get .rdi = nv (stp.pos + scope m a) := by rw [g2]; exact rdi1
  have rcx2 : v2.regs.get .rcx = nv (Nat.log2 (lastB m a stp)) := by rw [g2]; exact rcx1
  -- 685: rax := rbp - 1
  obtain ⟨v3, b3, r3, m3, x3, g3, _⟩ := h.bd_lea b2 (j := 685) (len := 4) (dst := .rax) (base := .rbp)
    (disp := 0xffffffffffffffff#64) (by decide) i685_l r2
  have rax3 : v3.regs.get .rax = nv (scope m a - 1) := by
    rw [x3, rk2.2.2]; exact nv_pred (by omega) hS
  -- 689: rax := rcx + rax * 8
  obtain ⟨v4, b4, r4, m4, x4, g4⟩ := h.bd_lea8 b3 (j := 689) (len := 4) (dst := .rax) (base := .rcx) (idx := .rax)
    (by decide) i689_l r3
  have rax4 : v4.regs.get .rax = nv (Nat.log2 (lastB m a stp) + 8 * (scope m a - 1)) := by
    rw [x4, rax3, g3 _ (by decide), rcx2, show (8#64 : Val) = nv 8 from rfl, ← BitVec.ofNat_mul,
      nv_addm (by omega), Nat.mul_comm]
  have rk3 : Rk v3 r bb (scope m a) := (rk2.same (fun _ => rfl)).step g3 (by decide)
  have rk4 : Rk v4 r bb (scope m a) := rk3.step g4 (by decide)
  have rsi4 : v4.regs.get .rsi = nv stp.pos := by rw [g4 _ (by decide), g3 _ (by decide)]; exact rsi2
  have rdi4 : v4.regs.get .rdi = nv (stp.pos + scope m a) := by rw [g4 _ (by decide), g3 _ (by decide)]; exact rdi2
  -- 693: cmp 8(%r12), %rax; 698: ja 2056 (LIMIT)
  obtain ⟨v5, b5, r5, m5, g5, f5⟩ := h.bd_cmpRM b4 (j := 693) (len := 5) (r := .rax) (base := .r12) (disp := 8#64)
    i693_l r4 (h.len_safe b4.core)
  have lw := h.len_word b4.core b4.cur
  have fl5 : Cc.a.eval v5.flags = decide ((nd m a).length < Nat.log2 (lastB m a stp) + 8 * (scope m a - 1)) := by
    rw [f5, a_sub', rax4, lw, toNat_ofNat_lt hL, toNat_ofNat_lt (by omega)]
  have rk5 : Rk v5 r bb (scope m a) := rk4.same g5
  by_cases hLim : (nd m a).length < Nat.log2 (lastB m a stp) + 8 * (scope m a - 1)
  · have hold : Cc.a.eval v5.flags = true := by rw [fl5]; exact decide_eq_true hLim
    have b6 := h.bd_jt b5 (j := 698) (len := 6) (c := .a) (d := 0x548#64) i698_l r5 2056 (by decide)
      (by rw [offset_eq]; rfl) hold
    exact h.refuse_bd (J := 2056) b6 i2056_l i2061_l rfl (by rw [offset_eq]; rfl) (c := Ssz.Status.LIMIT)
      (by decide) (by decide) (by omega) (step_bits_limit hp hk hT hS0 hl hLim)
  have hold : Cc.a.eval v5.flags = false := by rw [fl5]; exact decide_eq_false hLim
  have b6 := h.bd_jn b5 (j := 698) (len := 6) (c := .a) (d := 0x548#64) i698_l r5 hold
  have rax5 : v5.regs.get .rax = nv (Nat.log2 (lastB m a stp) + 8 * (scope m a - 1)) := by rw [g5]; exact rax4
  have rsi5 : v5.regs.get .rsi = nv stp.pos := by rw [g5]; exact rsi4
  have rdi5 : v5.regs.get .rdi = nv (stp.pos + scope m a) := by rw [g5]; exact rdi4
  have l60_5 : v5.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv (Nat.log2 (lastB m a stp)) := by
    rw [m5, m4, m3]; exact l60
  exact h.bs_store hSB j1967 hp hk hd8 b6 rfl (rk5.same (fun _ => rfl)) hT hS0 hpos hS57 rax5 rsi5 rdi5 l60_5
    (by omega) (step_bits_ok hp hk hT hS0 hl hLim)

set_option maxHeartbeats 4000000 in
/-- The `BitList` part from 609. -/
theorem bits_fin {SB : Bytes → Args → Nat} (hSB : 2 ^ 72 ≤ SB m a) (j1967 : J1967 SB e m a) {u : Cpu} {n : Nat}
    {r bb : Nat} {stp : DState} (b : Bd e m a u n stp) (pc : u.rip = pcOf dv e.link 609)
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r bb stp) (hk : (nd m a).kind = kindBitList)
    (rk : Rk u r bb (scope m a)) (hnb : n ≤ 2 ^ 57) : Fin SB e m a := by
  have he := h.entry
  obtain ⟨hw0, hpos, hbn⟩ := partAt_facts he hp
  have hE := e56_of_entry he
  have hPE := pe_of_entry he
  refine h.bs_head hSB b pc hp hk rk hnb ?_ ?_
  · intro v n' bv pcv rkv rsiv rdiv hn' hT hS0 hl
    have hS57 : scope m a < 2 ^ 57 := by omega
    obtain ⟨w, bw, rw', mw, xw, gw, _⟩ := h.bd_movR bv (j := 650) (len := 3) (dst := .rcx) (src := .rsi)
      (by decide) i650_l pcv
    exact h.bs_loop (hSB := hSB) (hp := hp) (hk := hk) (hT := hT) (hS0 := hS0) (hl := hl) (hpos := hpos)
      (hS57 := hS57) (k := 0) (v := w) (n := _) (hkS := Nat.zero_le _) (b := bw) (pc := rw')
      (rk := rkv.step gw (by decide)) (rcx := by rw [xw, rsiv]; rfl)
      (rdi := by rw [gw _ (by decide)]; exact rdiv) (hz := fun i hi => absurd hi (Nat.not_lt_zero _))
      (hn := by omega)
  · intro v n' bv pcv rkv rsiv rdiv raxv hn' hT hS0 hl
    have hS57 : scope m a < 2 ^ 57 := by omega
    exact h.bs_nz hSB j1967 hp hk bv pcv rkv hpos hS57 rsiv rdiv raxv hn' hT hS0 hl

end Setup

end Ssz.X86_64.ssz_decode_value
