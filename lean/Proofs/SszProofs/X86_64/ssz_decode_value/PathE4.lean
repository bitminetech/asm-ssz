import SszProofs.X86_64.ssz_decode_value.PathE3

/-! Group (e) on x86-64, label 50 after the head, fixed size elements (offsets 1390 to 1427).

1390 `test %rbp, %rbp`, 1393 `je 1587` (scope 0: label 55); 1399 `mov %rbp, %rax`, 1402
`xor %edx, %edx`, 1404 `div %rcx`, 1407 `test %rdx, %rdx`, 1410 `jne 2084` (`SCOPE_UNDIVIDED`),
1416 `cmp 0x8(%r12), %rax`, 1421 `ja 2056` (`LIMIT`).
`Setup.e_chk`: the four outcomes as states at 1587, 2084, 2056 and 1427 (RAX = the count). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (ne_sub e_sub a_sub ae_sub ne_logic e_logic imulRI_step testRR_step
  addRR_step cmpMI_step stImm_step zeroD_step movImmD_step imul_eq)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

theorem nvz {x : Nat} (hx : x < 2 ^ 64) : nv x = 0 ↔ x = 0 := nv_eq_lit hx (by decide)

theorem nv_div {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : nv x / nv y = nv (x / y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, toNat_ofNat_lt hx, toNat_ofNat_lt hy, toNat_ofNat_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

theorem nv_mod {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : nv x % nv y = nv (x % y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, toNat_ofNat_lt hx, toNat_ofNat_lt hy, toNat_ofNat_lt (lt_of_le_of_lt (Nat.mod_le _ _) hx)]

/-- The walk of the call from a part: `decElems`. -/
def peWalk (m : Bytes) (a : Args) (r b : Nat) (stp : DState) : Prop :=
  decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
    decFinish (slotRef m a) (decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp)

theorem pe_walk {m : Bytes} {a : Args} {r b : Nat} {stp : DState}
    (h : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hk1 : (nd m a).kind ≠ kindContainer) (hk2 : (nd m a).kind ≠ kindByteList) (hk3 : (nd m a).kind ≠ kindBitList) :
    peWalk m a r b stp := by
  unfold peWalk
  rw [Ssz.Proofs.Reference.CallSite.DecodeRel.step_part h,
    Ssz.Proofs.Reference.CallSite.DecodeRel.part_elems _ hk1 hk2 hk3]

theorem pe_seq {m : Bytes} {a : Args} (he : entry m a) {r b : Nat} {stp : DState}
    (h : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hk1 : (nd m a).kind ≠ kindContainer) (hk2 : (nd m a).kind ≠ kindByteList) (hk3 : (nd m a).kind ≠ kindBitList) :
    (nd m a).kind = kindVector ∨ (nd m a).kind = kindList := by
  obtain ⟨hco, hN, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  rw [Ssz.Proofs.Reference.CallSite.DecodeChild.valueFuel_eq] at hco
  exact Ssz.Proofs.Reference.CallSite.DecodeRel.part_seq hN hco h hk1 hk2 hk3

theorem pe_elem {m : Bytes} {a : Args} (he : entry m a)
    (hs : (nd m a).kind = kindVector ∨ (nd m a).kind = kindList) : (nd m a).element < (D m a).nodesCount := by
  have hi := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a he
  exact (Ssz.Proofs.Reference.DecodeEntry2.elem_order (Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []).2.1
    (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hi) hs).2

theorem pe_pos {m : Bytes} {a : Args} {r b : Nat} {stp : DState}
    (h : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) : stp.pos = pos m a := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

theorem sc_lt (m : Bytes) (a : Args) : scope m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
theorem e_chk {s0 : Cpu} {n : Nat} {st : DState} (g0 : Gd e m a s0 n 1390 st)
    (rbp : s0.regs.get .rbp = nv (scope m a)) (rcx : s0.regs.get .rcx = nv (el m a).sszSize)
    (hne : (el m a).sszSize ≠ 0) :
    (scope m a = 0 → ∃ s, Gd e m a s (n + 2) 1587 st ∧ s.regs = s0.regs ∧ s.mem = s0.mem) ∧
    (scope m a ≠ 0 → scope m a % (el m a).sszSize ≠ 0 → ∃ s, Gd e m a s (n + 7) 2084 st) ∧
    (scope m a ≠ 0 → scope m a % (el m a).sszSize = 0 → (nd m a).length < scope m a / (el m a).sszSize →
      ∃ s, Gd e m a s (n + 9) 2056 st) ∧
    (scope m a ≠ 0 → scope m a % (el m a).sszSize = 0 → ¬(nd m a).length < scope m a / (el m a).sszSize →
      ∃ s, Gd e m a s (n + 9) 1427 st ∧ s.regs.get .rax = nv (scope m a / (el m a).sszSize) ∧
        s.regs.get .rcx = nv (el m a).sszSize ∧ (∀ x, x ≠ .rax → x ≠ .rcx → x ≠ .rdx → s.regs.get x = s0.regs.get x) ∧
        s.mem = s0.mem) := by
  have co0 := g0.core
  have hsc := sc_lt m a
  have hsz : (el m a).sszSize < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hlen := nd_length_lt m a
  have hi := h.nodeIdx_lt
  have l0 := co0.fr.live
  -- 1390: test rbp, rbp
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g0 i1390_l rfl rfl
    (by rw [show accessOf i1390 s0 = _ from accessOf_binRegReg s0 3 .test .q .rbp .rbp]; exact safeAcc_nil _ _)
    (testRR_step s0 l0 .rbp 3) (keepR0 _) (df_logic _ _ _ _)
  have l1 := g1.core.fr.live
  have fz : Cc.e.eval s1.flags = decide (scope m a = 0) := by
    rw [ff1, e_logic, rbp]; simp only [decide_eq_decide]; exact nvz hsc
  have rbp1 : s1.regs.get .rbp = nv (scope m a) := by rw [rg1]; exact rbp
  have rcx1 : s1.regs.get .rcx = nv (el m a).sszSize := by rw [rg1]; exact rcx
  by_cases hz0 : scope m a = 0
  · -- 1393: je 1587
    have gj := h.jt g1 i1393_l 1587 (by decide) (by rw [offset_eq]; rfl) (by rw [fz]; simp [hz0])
    exact ⟨fun _ => ⟨_, gj, rg1, mm1⟩, fun hz => absurd hz0 hz, fun hz => absurd hz0 hz, fun hz => absurd hz0 hz⟩
  have hz : scope m a ≠ 0 := hz0
  have hf : Cc.e.eval s1.flags = false := by rw [fz]; simp [hz0]
  have g2 := h.jf g1 i1393_l hf
  generalize hs2 : ({s1 with rip := pcOf dv e.link (1393 + 6)} : Cpu) = s2 at g2
  have l2 := g2.core.fr.live
  -- 1399: rax := rbp
  obtain ⟨s3, g3, rg3, mm3, ff3⟩ := h.adv g2 i1399_l rfl rfl
    (by rw [show accessOf i1399 s2 = _ from accessOf_movReg s2 3 .rax .rbp]; exact safeAcc_nil _ _)
    (movReg_step s2 l2 .rax .rbp 3) (keepR .rax (by decide) _ _) rfl
  have l3 := g3.core.fr.live
  -- 1402: edx := 0
  obtain ⟨s4, g4, rg4, mm4, ff4⟩ := h.adv g3 i1402_l rfl rfl
    (by rw [show accessOf i1402 s3 = [] from by simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]]
        exact safeAcc_nil _ _)
    (zeroD_step s3 l3 .rdx 2) (keepR .rdx (by decide) _ _) (df_logic _ _ _ _)
  have l4 := g4.core.fr.live
  have rbp2 : s2.regs.get .rbp = nv (scope m a) := by rw [← hs2]; exact rbp1
  have rcx2 : s2.regs.get .rcx = nv (el m a).sszSize := by rw [← hs2]; exact rcx1
  have x3 : s3.regs.get .rax = nv (scope m a) := by rw [rg3, Regs.get_set_same]; exact rbp2
  have x4a : s4.regs.get .rax = nv (scope m a) := by rw [rg4, Regs.get_set_ne _ _ _ _ (by decide)]; exact x3
  have x4d : s4.regs.get .rdx = 0 := by rw [rg4, Regs.get_set_same]
  have x4c : s4.regs.get .rcx = nv (el m a).sszSize := by
    rw [rg4, Regs.get_set_ne _ _ _ _ (by decide), rg3, Regs.get_set_ne _ _ _ _ (by decide)]; exact rcx2
  have hnz : s4.regs.get .rcx ≠ 0 := by
    rw [x4c]; intro c; exact hne ((nvz hsz).mp c)
  -- 1404: div rcx
  obtain ⟨s5, g5, rg5, mm5, ff5⟩ := h.adv g4 i1404_l rfl rfl
    (by rw [Acc2.divQ s4 3 .rcx]; exact safeAcc_nil _ _)
    (divQ_step s4 l4 .rcx 3 hnz x4d) (fun x hx => by
      rw [keepR .rdx (by decide) _ _ x hx, keepR .rax (by decide) _ _ x hx]) (df_div _ _ _ _ _ _ _)
  have l5 := g5.core.fr.live
  have x5a : s5.regs.get .rax = nv (scope m a / (el m a).sszSize) := by
    rw [rg5, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same, x4a, x4c, nv_div hsc hsz]
  have x5d : s5.regs.get .rdx = nv (scope m a % (el m a).sszSize) := by
    rw [rg5, Regs.get_set_same, x4a, x4c, nv_mod hsc hsz]
  have x5c : s5.regs.get .rcx = nv (el m a).sszSize := by
    rw [rg5, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]; exact x4c
  -- 1407: test rdx, rdx
  obtain ⟨s6, g6, rg6, mm6, ff6⟩ := h.adv g5 i1407_l rfl rfl
    (by rw [show accessOf i1407 s5 = _ from accessOf_binRegReg s5 3 .test .q .rdx .rdx]; exact safeAcc_nil _ _)
    (testRR_step s5 l5 .rdx 3) (keepR0 _) (df_logic _ _ _ _)
  have l6 := g6.core.fr.live
  have hmod : scope m a % (el m a).sszSize < 2 ^ 64 := lt_of_le_of_lt (Nat.mod_le _ _) hsc
  have fz6 : Cc.ne.eval s6.flags = !decide (scope m a % (el m a).sszSize = 0) := by
    rw [ff6]
    show Cc.ne.eval (Flags.logic .q _ _ _) = _
    rw [ne_logic, x5d]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_inj_iff, decide_eq_decide]
    exact nvz hmod
  by_cases hmz : scope m a % (el m a).sszSize = 0
  swap
  · -- 1410: jne 2084
    have gj := h.jt g6 i1410_l 2084 (by decide) (by rw [offset_eq]; rfl) (by rw [fz6]; simp [hmz])
    exact ⟨fun h0 => absurd h0 hz0, fun _ _ => ⟨_, gj⟩, fun _ hmz' => absurd hmz' hmz, fun _ hmz' => absurd hmz' hmz⟩
  have hf6 : Cc.ne.eval s6.flags = false := by rw [fz6]; simp [hmz]
  have g7 := h.jf g6 i1410_l hf6
  generalize hs7 : ({s6 with rip := pcOf dv e.link (1410 + 6)} : Cpu) = s7 at g7
  have l7 := g7.core.fr.live
  -- 1416: cmp rax, [r12 + 8]
  obtain ⟨sf8, v8⟩ := h.rdN g7 hi (h.selfN g7.core) 8 (by omega)
  obtain ⟨s8, g8, rg8, mm8, ff8⟩ := h.adv g7 i1416_l rfl rfl
    (by rw [show accessOf i1416 s7 = _ from Acc2.cmpRM s7 5 .rax .r12 0x8#64]; exact sf8)
    (cmpRMq_step s7 l7 .rax .r12 0x8#64 5) (keepR0 _) (df_sub _ _ _ _)
  have l8 := g8.core.fr.live
  have fa : Cc.a.eval s8.flags = decide ((nd m a).length < scope m a / (el m a).sszSize) := by
    rw [ff8]
    show Cc.a.eval (Flags.sub .q (s7.regs.get .rax) (s7.mem.readSize .q (s7.regs.get .r12 + 0x8#64)) _) = _
    rw [a_sub, v8]
    simp only [decide_eq_decide]
    show (nv (nd m a).length).toNat < (s7.regs.get .rax).toNat ↔ _
    rw [show s7.regs.get .rax = nv (scope m a / (el m a).sszSize) from by rw [← hs7]; show s6.regs.get .rax = _; rw [rg6]; exact x5a,
      toNat_ofNat_lt hlen, toNat_ofNat_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hsc)]
  have GR : ∀ x, x ≠ .rax → x ≠ .rcx → x ≠ .rdx → s8.regs.get x = s0.regs.get x := by
    intro x h1 h2 h3
    have e8 : s8.regs.get x = s5.regs.get x := by rw [rg8, ← hs7]; show s6.regs.get x = _; rw [rg6]
    rw [e8, rg5, Regs.get_set_ne _ _ _ _ (Ne.symm h3), Regs.get_set_ne _ _ _ _ (Ne.symm h1), rg4,
      Regs.get_set_ne _ _ _ _ (Ne.symm h3), rg3, Regs.get_set_ne _ _ _ _ (Ne.symm h1), ← hs2]
    show s1.regs.get x = _
    rw [rg1]
  have MM : s8.mem = s0.mem := by simp [mm8, ← hs7, mm6, mm5, mm4, mm3, ← hs2, mm1]
  by_cases hl : (nd m a).length < scope m a / (el m a).sszSize
  · have gj := h.jt g8 i1421_l 2056 (by decide) (by rw [offset_eq]; rfl) (by rw [fa]; simp [hl])
    exact ⟨fun h0 => absurd h0 hz0, fun _ hmn => absurd hmz hmn, fun _ _ _ => ⟨_, gj⟩, fun _ _ hl' => absurd hl hl'⟩
  · have hf8 : Cc.a.eval s8.flags = false := by rw [fa]; simp [hl]
    have gf := h.jf g8 i1421_l hf8
    have RAX : s8.regs.get .rax = nv (scope m a / (el m a).sszSize) := by rw [rg8, ← hs7]; show s6.regs.get .rax = _; rw [rg6]; exact x5a
    have RCX : s8.regs.get .rcx = nv (el m a).sszSize := by rw [rg8, ← hs7]; show s6.regs.get .rcx = _; rw [rg6]; exact x5c
    exact ⟨fun h0 => absurd h0 hz0, fun _ hmn => absurd hmz hmn, fun _ _ hl' => absurd hl' hl,
      fun _ _ _ => ⟨_, gf, RAX, RCX, GR, MM⟩⟩

end Setup

end Ssz.X86_64.ssz_decode_value
