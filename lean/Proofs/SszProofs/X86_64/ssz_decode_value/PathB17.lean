import SszProofs.X86_64.ssz_decode_value.PathB16

/-! **Group (b)** on x86-64: `path_b : PathB stepBound`, the `ByteList` part (label 31) and the
`BitList` part (labels 33 to 36).

From label 31 (492): `cmp $4, %rcx; jne 599`; a `ByteList` goes to `Setup.bl_head`; at 599
`cmp $6, %rcx; jne 1360`: another kind goes to label 50 (`J1342`), a `BitList` to `Setup.bits_fin`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore finish_ok)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt step_part)

theorem path_b : PathB stepBound := by
  intro e m a h j1342 j1967 u n r bb stp hr hn hc pc hp hk9 r14 r15 rbp rcx cur
  have hSB := stepBound_big m a
  have b0 : Bd e m a u n stp := ⟨hr, hc, cur⟩
  have rk : Rk u r bb (scope m a) := ⟨r14, r15, rbp⟩
  have hkl := kind_lt m a
  -- 492: cmp $4, %rcx; 496: jne 599
  obtain ⟨v1, b1, r1, m1, g1, f1⟩ := h.bd_cmpRI b0 (j := 492) (len := 4) (r := .rcx) (imm := 4#64) i492_l pc
  have rk1 : Rk v1 r bb (scope m a) := rk.same g1
  have e4 : (nv (nd m a).kind = 4#64) ↔ (nd m a).kind = kindByteList :=
    ⟨fun c0 => nv_inj' hkl (by decide) (c0.trans (by rfl)), fun c0 => by rw [c0]; rfl⟩
  have fl1 : Cc.ne.eval v1.flags = !decide ((nd m a).kind = kindByteList) := by
    have hd4 : decide (nv (nd m a).kind = 4#64) = decide ((nd m a).kind = kindByteList) :=
      decide_eq_decide.mpr e4
    rw [f1, ne_sub', rcx, hd4]
  by_cases hB : (nd m a).kind = kindByteList
  · have hold : Cc.ne.eval v1.flags = false := by rw [fl1]; simp [hB]
    have b2 := h.bd_jn b1 (j := 496) (len := 2) (c := .ne) (d := 0x65#64) i496_l r1 hold
    exact h.bl_head hSB j1967 b2 rfl hp hB (rk1.same (fun _ => rfl)) (by omega)
  · have hold : Cc.ne.eval v1.flags = true := by rw [fl1]; simp [hB]
    have b2 := h.bd_jt b1 (j := 496) (len := 2) (c := .ne) (d := 0x65#64) i496_l r1 599 (by decide)
      (by rw [offset_eq]; rfl) hold
    have rk2 : Rk _ r bb (scope m a) := rk1.same (fun _ => rfl)
    -- 599: cmp $6, %rcx; 603: jne 1360
    obtain ⟨v3, b3, r3, m3, g3, f3⟩ := h.bd_cmpRI b2 (j := 599) (len := 4) (r := .rcx) (imm := 6#64) i599_l rfl
    have rk3 : Rk v3 r bb (scope m a) := rk2.same g3
    have rcx3 : v3.regs.get .rcx = nv (nd m a).kind := by
      rw [g3]; show v1.regs.get .rcx = _; rw [g1]; exact rcx
    have e6 : (nv (nd m a).kind = 6#64) ↔ (nd m a).kind = kindBitList :=
      ⟨fun c0 => nv_inj' hkl (by decide) (c0.trans (by rfl)), fun c0 => by rw [c0]; rfl⟩
    have rcxb : ({v1 with rip := pcOf dv e.link 599} : Cpu).regs.get .rcx = nv (nd m a).kind := by
      show v1.regs.get .rcx = _; rw [g1]; exact rcx
    have hd6 : decide (nv (nd m a).kind = 6#64) = decide ((nd m a).kind = kindBitList) :=
      decide_eq_decide.mpr e6
    have fl3 : Cc.ne.eval v3.flags = !decide ((nd m a).kind = kindBitList) := by
      rw [f3, ne_sub', rcxb, hd6]
    by_cases hBL : (nd m a).kind = kindBitList
    · have hold3 : Cc.ne.eval v3.flags = false := by rw [fl3]; simp [hBL]
      have b4 := h.bd_jn b3 (j := 603) (len := 6) (c := .ne) (d := 0x2ef#64) i603_l r3 hold3
      exact h.bits_fin hSB j1967 b4 rfl hp hBL (rk3.same (fun _ => rfl)) (by omega)
    · have hold3 : Cc.ne.eval v3.flags = true := by rw [fl3]; simp [hBL]
      have b4 := h.bd_jt b3 (j := 603) (len := 6) (c := .ne) (d := 0x2ef#64) i603_l r3 1360 (by decide)
        (by rw [offset_eq]; rfl) hold3
      have rk4 : Rk _ r bb (scope m a) := rk3.same (fun _ => rfl)
      exact j1342 _ _ r bb stp b4.reach (by omega) b4.core rfl hp hk9 hB hBL rk4.1 rk4.2.1 rk4.2.2 b4.cur

end Ssz.X86_64.ssz_decode_value
