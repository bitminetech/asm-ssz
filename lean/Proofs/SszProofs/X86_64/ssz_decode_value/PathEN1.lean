import SszProofs.X86_64.ssz_decode_value.PathEN0

/-! Group (e) on x86-64, label 67 (offsets 1842 to 1888): the facts of the part, the loop's state, and
the prologue.

- `NestF`: the facts of a part of variable size elements after the offset checks.
- `NestI`: the state at 1888 after `k` entries (`NestI` carries the locals 0x48, 0x50, 0x58, 0x60).
- `Setup.n67`: 1842 `mov %rsi, 0x58(%rsp)`, 1847 `mov 0x8(%r13), %rax`, `WRITE_PARTREF %rax, %r8`
  (1851 to 1871), 1871 `lea (%rsi,%r8,4), %rax`, 1875 `mov %rax, (%r13)`, 1879 `movq $0, 0x60(%rsp)`:
  to the state at 1888 with no entry done. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_sub a_sub ae_sub ne_logic e_logic imulRI_step testRR_step
  addRR_step cmpMI_step stImm_step zeroD_step movImmD_step imul_eq)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall varTable nestedStep nestedStart nestedStop)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)

set_option maxRecDepth 100000

/-- The facts of a part of variable size elements after the offset checks. -/
structure NestF (m : Bytes) (a : Args) (r b : Nat) (stp : DState) (count : Nat) : Prop where
  part : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp
  walk : peWalk m a r b stp
  hs : (nd m a).kind = kindVector ∨ (nd m a).kind = kindList
  hes : (el m a).sszSize = 0
  hne : ¬((nd m a).kind ≠ kindVector ∧ scope m a = 0)
  htab : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count
  hchk : checkOffsets m (pos m a) (scope m a) count = .ok ()
  fit : pos m a + 4 * count ≤ endAddr m a
  fsc : 4 * count ≤ scope m a

/-- The state at 1888 after `k` entries. -/
structure NestI (e : Env) (m : Bytes) (a : Args) (u : Cpu) (n : Nat) (r b : Nat) (stp : DState) (count k : Nat)
    (stk : DState) : Prop where
  gd : Gd e m a u n 1888 stk
  kle : k ≤ count
  rbp : u.regs.get .rbp = nv (scope m a)
  l48 : lw e u 0x48 = nv ((D m a).nodeAddr (nd m a).element)
  l50 : lw e u 0x50 = nv count
  l58 : lw e u 0x58 = nv (pos m a)
  l60 : lw e u 0x60 = nv k
  walk : (List.range k).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
    (nestedStart r b stp count) = .ok stk

theorem en_reg4 (x k : Nat) : nv x + nv k * 4 = nv (x + 4 * k) := by
  have h4 : (4 : Val) = nv 4 := rfl
  rw [h4, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm]

theorem en_and32 (y : Nat) (hy : y < 2 ^ 32) : nv y &&& Size.d.mask = nv y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofNat_lt (show y < 2 ^ 64 by omega)]
  show y &&& (2 ^ 32 - 1) = y
  exact Nat.and_two_pow_sub_one_of_lt_two_pow hy

theorem en_u32_lt (m : Bytes) (x : Nat) : u32At m x < 2 ^ 32 :=
  Ssz.Proofs.Reference.MerklePacked.readLE_lt m 4 x

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Four bytes of the encoding at `x`, as a machine read. -/
theorem en_enc32 {u : Cpu} {st : DState} (c : CurAt e m a u st) {x : Nat}
    (hx : pos m a ≤ x ∧ x + 4 ≤ endAddr m a) :
    u.mem.readSize .d (nv x) = nv (u32At m x) ∧
      ∀ j < 4, Allowed m a false (nv x + BitVec.ofNat 64 j) := by
  have he := h.entry
  have hend := (enc_fit he).2
  have hin : ∀ j < 4, Within (pos m a) (endAddr m a - pos m a) (nv (x + j)) := by
    intro j hj
    unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
  refine ⟨?_, ?_⟩
  · show u.mem.readN (nv x) 4 = _
    rw [readN_ofNat m u.mem 4 x (fun j hj => h.enc_byte c _ (hin j hj))]
    rfl
  · intro j hj
    apply allowed_rd; left; right; right; right
    rw [← BitVec.ofNat_add]
    exact hin j hj

set_option maxHeartbeats 8000000 in
theorem n67 (rs : RegionOffStack e m a) {s0 : Cpu} {n r b : Nat} {stp : DState} {count : Nat}
    (g : Gd e m a s0 n 1842 stp) (F : NestF m a r b stp count) (hc : count < 2 ^ 62)
    (r14 : s0.regs.get .r14 = nv r) (r15 : s0.regs.get .r15 = nv b) (rbp : s0.regs.get .rbp = nv (scope m a))
    (rsi : s0.regs.get .rsi = nv stp.pos) (r8 : s0.regs.get .r8 = nv count)
    (l48 : lw e s0 0x48 = nv ((D m a).nodeAddr (nd m a).element)) (l50 : lw e s0 0x50 = nv count) :
    ∃ v k, k ≤ 11 ∧ NestI e m a v (n + k) r b stp count 0 (nestedStart r b stp count) := by
  have co0 := g.core
  have l0 := co0.fr.live
  have hpp : stp.pos = pos m a := pe_pos F.part
  have hnx := part_next_lt h.entry F.part
  have hend := (enc_fit h.entry).2
  have hcnt : count < 2 ^ 64 := by omega
  have hsc := sc_lt m a
  have hxp : pos m a + 4 * count < 2 ^ 64 := by
    have := F.fit
    have : (2 : Nat) ^ 56 < 2 ^ 64 := by decide
    omega
  -- 1842: [SP + 0x58] := rsi
  obtain ⟨s1, g1, rg1, ff1, w1, fr1⟩ := h.advS g rs i1842_l rfl rfl 0x58 (Or.inr ⟨by omega, by omega⟩)
    (h.rsp_add co0 0x58) (by rw [accessOf_store s0 5 .rsp .rsi 0x58#64]; simp)
    (movStore_step s0 l0 .rsi .rsp 0x58#64 5) rfl
  have l1 := g1.core.fr.live
  have co1 := g1.core
  -- 1847: rax := [r13 + 8]
  obtain ⟨sf2, v2⟩ := h.rdC8 g1
  obtain ⟨s2, g2, rg2, mm2, ff2⟩ := h.adv g1 i1847_l rfl rfl
    (by rw [accessOf_load s1 4 .rax .r13 0x8#64]; exact sf2)
    (movLoad_step s1 l1 .rax .r13 0x8#64 4) (keepR .rax (by decide) _ _) rfl
  have l2 := g2.core.fr.live
  have x2 : s2.regs.get .rax = nv stp.next := by rw [rg2, Regs.get_set_same]; exact v2
  have x2r8 : s2.regs.get .r8 = nv count := by
    rw [rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1]; exact r8
  have x2r14 : s2.regs.get .r14 = nv r := by
    rw [rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1]; exact r14
  have x2r15 : s2.regs.get .r15 = nv b := by
    rw [rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1]; exact r15
  have x2si : s2.regs.get .rsi = nv stp.pos := by
    rw [rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1]; exact rsi
  have x2bp : s2.regs.get .rbp = nv (scope m a) := by
    rw [rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1]; exact rbp
  -- WRITE_PARTREF %rax, %r8
  obtain ⟨s3, k3, hk3, g3, rg3, lw3⟩ := h.wpr g2 rs (X := .rax) (Y := .r8) x2 x2r8 x2r14 x2r15 hnx hcnt
    (part_b_lt F.part) (by decide) (fun _ => part_b_le h.entry F.part)
    (fun _ => en_hW F.part F.walk F.hes F.hne F.htab F.hchk)
    i1851_l i1856_l i1858_l i1861_l i1864_l i1867_l (by rw [offset_eq]; rfl) (by decide)
  have l3 := g3.core.fr.live
  have co3 := g3.core
  -- 1871: rax := rsi + 4 * r8
  obtain ⟨s4, g4, rg4, mm4, ff4⟩ := h.adv (g3.cast rfl rfl) i1871_l rfl rfl
    (by rw [accessOf_lea s3 4 .rax {base := some .rsi, index := some .r8, scale := Scale.s4, disp := 0#64}]
        exact safeAcc_nil _ _)
    (leaX4_step s3 l3 .rax .rsi .r8 4) (keepR .rax (by decide) _ _) rfl
  have l4 := g4.core.fr.live
  have x4 : s4.regs.get .rax = nv (pos m a + 4 * count) := by
    rw [rg4, Regs.get_set_same, rg3 .rsi (by decide), rg3 .r8 (by decide), x2si, x2r8, hpp, en_reg4]
  -- 1875: [r13] := rax
  have r13' : s4.regs.get .r13 = nv a.cursor := g4.core.fr.r13
  obtain ⟨s5, g5, rg5, lw5⟩ := h.advCur
    (st' := {stp.store (partRefWrite r stp.next b count) with pos := pos m a + 4 * count}) g4 i1875_l rfl rfl 0 _
    (Or.inl rfl) (fun _ => hxp) (A := s4.regs.get .r13 + 0x0#64) (w := s4.regs.get .rax) (by rw [r13', BitVec.add_zero]; rfl) x4
    (by rw [accessOf_store s4 4 .r13 .rax 0x0#64]; simp)
    (movStore_step s4 l4 .rax .r13 0x0#64 4) rfl (Or.inr ⟨rfl, rfl⟩)
  have l5 := g5.core.fr.live
  have co5 := g5.core
  -- 1879: [SP + 0x60] := 0
  obtain ⟨s6, g6, rg6, ff6, w6, fr6⟩ := h.advS g5 rs i1879_l rfl rfl 0x60 (Or.inr ⟨by omega, by omega⟩)
    (h.rsp_add co5 0x60) (by rw [accessOf_stImm s5 9 .rsp 0x60#64 0x0#64]; simp)
    (stImm_step s5 l5 .rsp 0x60#64 0x0#64 9) rfl
  have hns : nestedStart r b stp count =
      {stp.store (partRefWrite r stp.next b count) with pos := pos m a + 4 * count} := by
    unfold nestedStart; rw [← hpp]; rfl
  -- the locals
  have lw3' : ∀ c, c + 8 ≤ 176 → lw e s3 c = lw e s2 c := lw3
  have lw2 : ∀ c, lw e s2 c = lw e s1 c := by
    intro c; show s2.mem.readSize .q _ = s1.mem.readSize .q _; rw [mm2]
  have lw4 : ∀ c, lw e s4 c = lw e s3 c := by
    intro c; show s4.mem.readSize .q _ = s3.mem.readSize .q _; rw [mm4]
  have W48 : lw e s6 0x48 = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [fr6 0x48 (by omega) (Or.inl (by omega)), lw5 0x48 (by omega), lw4, lw3' 0x48 (by omega), lw2,
      fr1 0x48 (by omega) (Or.inl (by omega))]
    exact l48
  have W50 : lw e s6 0x50 = nv count := by
    rw [fr6 0x50 (by omega) (Or.inl (by omega)), lw5 0x50 (by omega), lw4, lw3' 0x50 (by omega), lw2,
      fr1 0x50 (by omega) (Or.inl (by omega))]
    exact l50
  have W58 : lw e s6 0x58 = nv (pos m a) := by
    rw [fr6 0x58 (by omega) (Or.inl (by omega)), lw5 0x58 (by omega), lw4, lw3' 0x58 (by omega), lw2, w1, rsi, hpp]
  have W60 : lw e s6 0x60 = nv 0 := by rw [w6]
  refine ⟨s6, 1 + 1 + k3 + 1 + 1 + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hns]; exact (g6.cast (by omega) (by rfl))
  · exact Nat.zero_le _
  · rw [rg6, rg5, rg4, Regs.get_set_ne _ _ _ _ (by decide), rg3 .rbp (by decide)]; exact x2bp
  · exact W48
  · exact W50
  · exact W58
  · exact W60
  · rfl

end Setup

end Ssz.X86_64.ssz_decode_value
