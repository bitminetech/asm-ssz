import SszProofs.X86_64.ssz_decode_value.PathB13

/-! Group (b) on x86-64: the delimiter clear of a `BitList` part, 778 to 817, then `Setup.bs_tail`. -/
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
/-- 778 to 837 of a `BitList` part: the delimiter clear and the tail. -/
theorem bs_clear {SB : Bytes → Args → Nat} (hSB : 2 ^ 72 ≤ SB m a) (j1967 : J1967 SB e m a) {stp : DState}
    {u : Cpu} {n : Nat} {s3 : DState} (b : Bd e m a u n s3) (pc : u.rip = pcOf dv e.link 778) {c data d : Nat}
    (hd8 : d < 8) (r8 : u.regs.get .r8 = nv c)
    (l50 : u.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv data)
    (l60 : u.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv d)
    (hdata : data < 2 ^ 57) (hnx : c + roundUp8 data < 2 ^ 64) (hnb : n ≤ 2 ^ 59) (hdata1 : d ≠ 0 → 1 ≤ data)
    (hc64 : c < 2 ^ 64) (hcd : c + data ≤ 2 ^ 64)
    (hlast : d ≠ 0 → lastStore s3.writes (c + data - 1) = some (byteAt m (stp.pos + data - 1)))
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok {(if d = 0 then s3 else s3.store (c + data - 1,
        (⟨#[byteAt m (stp.pos + data - 1) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray)))
        with next := c + roundUp8 data})) : Fin SB e m a := by
  have hle := le_rnd8 data
  -- 778: cmpq $0, 0x60(%rsp); 784: je 817
  obtain ⟨v1, b1, r1, m1, g1, f1⟩ := h.bd_cmpMI b (j := 778) (len := 6) (base := .rsp) (disp := 0x60#64) (imm := 0#64)
    i778_l pc (h.local_safe b.core 0x60 (by omega))
  have zf1 : Cc.e.eval v1.flags = decide (nv d = 0#64) := by
    rw [f1, e_sub', h.ld_local b.core 0x60, l60]
  have r81 : v1.regs.get .r8 = nv c := by rw [g1]; exact r8
  have l50' : v1.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv data := by rw [m1]; exact l50
  have l60' : v1.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv d := by rw [m1]; exact l60
  by_cases hd0 : d = 0
  · have hold : Cc.e.eval v1.flags = true := by rw [zf1, hd0]; rfl
    have b2 := h.bd_jt b1 (j := 784) (len := 2) (c := .e) (d := 0x1f#64) i784_l r1 817 (by decide)
      (by rw [offset_eq]; rfl) hold
    rw [if_pos hd0] at hstep
    exact h.bs_tail hSB j1967 b2 rfl r81 l50' hdata hnx (by omega) hstep
  have hnz : (nv d = 0#64) ↔ False := by
    constructor
    · intro c0; exact hd0 (nv_inj' (by omega) (by omega) (c0.trans (by rfl : (0#64) = nv 0)))
    · intro c0; exact c0.elim
  have hold : Cc.e.eval v1.flags = false := by rw [zf1]; exact decide_eq_false (fun c0 => hnz.mp c0)
  have b2 := h.bd_jn b1 (j := 784) (len := 2) (c := .e) (d := 0x1f#64) i784_l r1 hold
  rw [if_neg hd0] at hstep
  -- 786: cmpq $0, ctx.write; 791: je 817
  obtain ⟨v3, b3, r3, m3, g3, f3⟩ := h.bd_cmpMI b2 (j := 786) (len := 5) (base := .rbx) (disp := 0x10#64) (imm := 0#64)
    i786_l rfl (h.ctx_safe b2.core 16 (by omega))
  have wv := h.wr_word b2.core b2.cur
  have r83 : v3.regs.get .r8 = nv c := by rw [g3]; exact r81
  have l50_3 : v3.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv data := by rw [m3]; exact l50'
  have l60_3 : v3.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv d := by rw [m3]; exact l60'
  rcases h.write_cases with w0 | w1
  · have hw : writes m a = false := by
      cases hw' : writes m a
      · rfl
      · rw [(writes_iff m a).mp hw'] at w0; exact absurd w0 (by decide)
    have hold3 : Cc.e.eval v3.flags = true := by rw [f3, e_sub', wv, w0]; rfl
    have b4 := h.bd_jt b3 (j := 791) (len := 2) (c := .e) (d := 0x18#64) i791_l r3 817 (by decide)
      (by rw [offset_eq]; rfl) hold3
    have b4' := b4.store_meas hw (c + data - 1,
      (⟨#[byteAt m (stp.pos + data - 1) &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray))
    exact h.bs_tail hSB j1967 b4' rfl r83 l50_3 hdata hnx (by omega) hstep
  · have hw : writes m a = true := (writes_iff m a).mpr w1
    have hold3 : Cc.e.eval v3.flags = false := by rw [f3, e_sub', wv, w1]; rfl
    have b4 := h.bd_jn b3 (j := 791) (len := 2) (c := .e) (d := 0x18#64) i791_l r3 hold3
    obtain ⟨fin, hfin, ws0, hfw⟩ := h.fin_of_step hstep
    -- 793: rcx := local 0x60; 798: eax := 1; 803: shl; 805: not; 807: rdx := local 0x50
    obtain ⟨v5, b5, r5, m5, x5, g5, _⟩ := h.bd_ld b4 (j := 793) (len := 5) (dst := .rcx) (base := .rsp)
      (disp := 0x60#64) (by decide) i793_l rfl (h.local_safe b4.core 0x60 (by omega))
    have rcx5 : v5.regs.get .rcx = nv d := by
      rw [x5]; show ({v3 with rip := _} : Cpu).mem.readSize .q _ = _
      rw [h.ld_local b4.core 0x60]; exact l60_3
    obtain ⟨v6, b6, r6, m6, x6, g6⟩ := h.bd_mov1 b5 r5
    obtain ⟨v7, b7, r7, m7, x7, g7⟩ := h.bd_shlCl b6 r6
    obtain ⟨v8, b8, r8', m8, x8, g8⟩ := h.bd_notD b7 r7
    have rcx6 : v6.regs.get .rcx = nv d := by rw [g6 _ (by decide)]; exact rcx5
    have rax8 : v8.regs.get .rax = raxClr d := by
      rw [x8, x7, x6, rcx6]
      rfl
    have l50_8 : v8.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv data := by
      rw [m8, m7, m6, m5]; exact l50_3
    have r8_8 : v8.regs.get .r8 = nv c := by
      rw [g8 _ (by decide), g7 _ (by decide), g6 _ (by decide), g5 _ (by decide)]; exact r83
    obtain ⟨v9, b9, r9, m9, x9, g9, _⟩ := h.bd_ld b8 (j := 807) (len := 5) (dst := .rdx) (base := .rsp)
      (disp := 0x50#64) (by decide) i807_l r8' (h.local_safe b8.core 0x50 (by omega))
    have rdx9 : v9.regs.get .rdx = nv data := by rw [x9, h.ld_local b8.core 0x50]; exact l50_8
    have rax9 : v9.regs.get .rax = raxClr d := by rw [g9 _ (by decide)]; exact rax8
    have r8_9 : v9.regs.get .r8 = nv c := by rw [g9 _ (by decide)]; exact r8_8
    have hy : byteAt v9.mem.read (c + data - 1) = byteAt m (stp.pos + data - 1) :=
      b9.cur.stores hw _ _ (hlast hd0)
    obtain ⟨v10, b10, r10, g10, hstk⟩ := h.bd_andB b9 r9 (c := c) (data := data) (d := d) ⟨by omega, hd8⟩ r8_9 rdx9
      rax9 (hdata1 hd0) hc64 (by omega) hcd hy hw hfin
      (by rw [hfw]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      ⟨ws0, hfw⟩
    have l50_10 : v10.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv data := by
      rw [h.loc_keep hstk 0x50 (by omega), m9]; exact l50_8
    have r8_10 : v10.regs.get .r8 = nv c := by rw [g10]; exact r8_9
    exact h.bs_tail hSB j1967 b10 r10 r8_10 l50_10 hdata hnx (by omega) hstep

end Setup

end Ssz.X86_64.ssz_decode_value
