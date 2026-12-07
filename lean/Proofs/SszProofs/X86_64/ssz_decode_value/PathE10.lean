import SszProofs.X86_64.ssz_decode_value.PathE9

/-! Group (e) on x86-64, label 50 for fixed size elements after the checks (offsets 1427 to 1491).

1427 `mov %rax, 0x50(%rsp)` (count), 1432 `mov 0x8(%r13), %r8` (`next`), 1436 `mov %r8, 0x58(%rsp)`,
1441 to 1460 `WRITE_PARTREF %r8, %rax` (count), 1461 `mov 0x48(%rsp), %rcx`, 1466 `mov 0x20(%rcx), %rax`
(`mem_size`), 1470 `imul 0x50(%rsp), %rax`, 1476 `add $7`, 1480 `and $-8`, 1484 `add %r8, %rax`, 1487
`mov %rax, 0x8(%r13)`. `Setup.e_fixC`: to label 52 (1491) with the walk state `stF`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (imul_eq addRR_step)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

theorem Gd.cast {e : Env} {m : Bytes} {a : Args} {s : Cpu} {n n' j j' : Nat} {st : DState} (g : Gd e m a s n j st)
    (hn : n = n') (hj : j = j') : Gd e m a s n' j' st := by subst hn; subst hj; exact g

/-- The walk state at label 52 (before the entries). -/
def stF (m : Bytes) (a : Args) (r b : Nat) (stp : DState) : DState :=
  { stp.store (partRefWrite r stp.next b (cnt m a)) with next := stp.next + roundUp8 ((el m a).memSize * cnt m a) }

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
theorem e_fixC {s0 : Cpu} {n r b : Nat} {stp : DState} (g0 : Gd e m a s0 n 1427 stp) (rs : RegionOffStack e m a)
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hel : (nd m a).element < (D m a).nodesCount)
    (r14 : s0.regs.get .r14 = nv r) (r15 : s0.regs.get .r15 = nv b)
    (rax : s0.regs.get .rax = nv (cnt m a)) (l48 : lw e s0 0x48 = nv ((D m a).nodeAddr (nd m a).element))
    (hcnt : cnt m a < 2 ^ 64)
    (hW : writes m a = true → ∀ fin, walk m a = .ok fin → partRefWrite r stp.next b (cnt m a) ∈ fin.writes) :
    ∃ s k, k ≤ 16 ∧ Gd e m a s (n + k) 1491 (stF m a r b stp) ∧ s.regs.get .r15 = nv b ∧
      lw e s 0x48 = nv ((D m a).nodeAddr (nd m a).element) ∧ lw e s 0x50 = nv (cnt m a) ∧
      lw e s 0x58 = nv stp.next ∧ (∀ x, x ≠ .rax → x ≠ .rcx → x ≠ .rdx → x ≠ .r8 → s.regs.get x = s0.regs.get x) := by
  have co0 := g0.core
  have l0 := co0.fr.live
  have hnx := part_next_lt h.entry hP
  have hmem64 : (el m a).memSize < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  -- 1427: [SP + 0x50] := rax
  obtain ⟨s1, g1, rg1, ff1, w1, fr1⟩ := h.advS g0 rs i1427_l rfl rfl 0x50 (Or.inr ⟨by omega, by omega⟩)
    (h.rsp_add co0 0x50) (by rw [accessOf_store s0 5 .rsp .rax 0x50#64]; simp)
    (movStore_step s0 l0 .rax .rsp 0x50#64 5) rfl
  have l1 := g1.core.fr.live
  have w50 : lw e s1 0x50 = nv (cnt m a) := by rw [w1, rax]
  have w48 : lw e s1 0x48 = nv ((D m a).nodeAddr (nd m a).element) := by rw [fr1 0x48 (by omega) (Or.inl (by omega)), l48]
  -- 1432: r8 := [r13 + 8]
  obtain ⟨sf2, v2⟩ := h.rdC8 g1
  obtain ⟨s2, g2, rg2, mm2, ff2⟩ := h.adv g1 i1432_l rfl rfl
    (by rw [accessOf_load s1 4 .r8 .r13 0x8#64]; exact sf2)
    (movLoad_step s1 l1 .r8 .r13 0x8#64 4) (keepR .r8 (by decide) _ _) rfl
  have l2 := g2.core.fr.live
  have x2 : s2.regs.get .r8 = nv stp.next := by rw [rg2, Regs.get_set_same]; exact v2
  have co2 := g2.core
  -- 1436: [SP + 0x58] := r8
  obtain ⟨s3, g3, rg3, ff3, w3, fr3⟩ := h.advS g2 rs i1436_l rfl rfl 0x58 (Or.inr ⟨by omega, by omega⟩)
    (h.rsp_add co2 0x58) (by rw [accessOf_store s2 5 .rsp .r8 0x58#64]; simp)
    (movStore_step s2 l2 .r8 .rsp 0x58#64 5) rfl
  have l3 := g3.core.fr.live
  have w58 : lw e s3 0x58 = nv stp.next := by rw [w3, x2]
  have w50' : lw e s3 0x50 = nv (cnt m a) := by
    rw [fr3 0x50 (by omega) (Or.inl (by omega))]; show s2.mem.readSize .q _ = _; rw [mm2]; exact w50
  have w48' : lw e s3 0x48 = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [fr3 0x48 (by omega) (Or.inl (by omega))]; show s2.mem.readSize .q _ = _; rw [mm2]; exact w48
  have hr8 : s3.regs.get .r8 = nv stp.next := by rw [rg3]; exact x2
  have hrax : s3.regs.get .rax = nv (cnt m a) := by
    rw [rg3, rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1]; exact rax
  have hr14 : s3.regs.get .r14 = nv r := by
    rw [rg3, rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1]; exact r14
  have hr15 : s3.regs.get .r15 = nv b := by
    rw [rg3, rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1]; exact r15
  -- WRITE_PARTREF %r8, %rax
  obtain ⟨s4, k4, hk4, g4, rg4, lw4⟩ := h.wpr g3 rs (X := .r8) (Y := .rax) hr8 hrax hr14 hr15 hnx hcnt
    (part_b_lt hP) (by decide) (fun _ => part_b_le h.entry hP) hW
    i1441_l i1446_l i1448_l i1451_l i1454_l i1457_l (by rw [offset_eq]; rfl) (by decide)
  have l4 := g4.core.fr.live
  have co4 := g4.core
  have w48'' : lw e s4 0x48 = nv ((D m a).nodeAddr (nd m a).element) := by rw [lw4 0x48 (by omega)]; exact w48'
  have w50'' : lw e s4 0x50 = nv (cnt m a) := by rw [lw4 0x50 (by omega)]; exact w50'
  have w58'' : lw e s4 0x58 = nv stp.next := by rw [lw4 0x58 (by omega)]; exact w58
  -- 1461: rcx := [SP + 0x48]
  obtain ⟨sf5, v5⟩ := h.rdS co4 0x48 (by omega)
  obtain ⟨s5, g5, rg5, mm5, ff5⟩ := h.adv g4 (by exact i1461_l) rfl rfl
    (by rw [accessOf_load s4 5 .rcx .rsp 0x48#64]; exact sf5)
    (movLoad_step s4 l4 .rcx .rsp 0x48#64 5) (keepR .rcx (by decide) _ _) rfl
  have l5 := g5.core.fr.live
  have x5 : s5.regs.get .rcx = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [rg5, Regs.get_set_same, v5]; exact w48''
  -- 1466: rax := [rcx + 0x20]
  obtain ⟨sf6, v6⟩ := h.rdN g5 hel x5 32 (by omega)
  obtain ⟨s6, g6, rg6, mm6, ff6⟩ := h.adv g5 i1466_l rfl rfl
    (by rw [accessOf_load s5 4 .rax .rcx 0x20#64]; exact sf6)
    (movLoad_step s5 l5 .rax .rcx 0x20#64 4) (keepR .rax (by decide) _ _) rfl
  have l6 := g6.core.fr.live
  have x6 : s6.regs.get .rax = nv (el m a).memSize := by rw [rg6, Regs.get_set_same]; exact v6
  have co6 := g6.core
  -- 1470: rax := rax * [SP + 0x50]
  obtain ⟨sf7, v7⟩ := h.rdS co6 0x50 (by omega)
  obtain ⟨s7, g7, rg7, mm7, ff7⟩ := h.adv g6 i1470_l rfl rfl
    (by rw [Acc2.imulM s6 6 .rsp 0x50#64]; exact sf7)
    (imulM_step s6 l6 .rsp 0x50#64 6) (fun x hx => by
      rw [keepR .rax (by decide) _ _ x hx]) (df_mul _ _ _ _ _ _)
  have l7 := g7.core.fr.live
  have w50r : lw e s6 0x50 = nv (cnt m a) := by
    show s6.mem.readSize .q _ = _; rw [mm6, mm5]; exact w50''
  have x7 : s7.regs.get .rax = nv ((el m a).memSize * cnt m a) := by
    rw [rg7, Regs.get_set_same, imul_eq, x6, v7, w50r, ← BitVec.ofNat_mul]
  -- 1476: rax := rax + 7
  obtain ⟨s8, g8, rg8, mm8, ff8⟩ := h.adv g7 i1476_l rfl rfl
    (by rw [show accessOf i1476 s7 = [] from accessOf_binRegImm s7 4 .add .q .rax 0x7#64]; exact safeAcc_nil _ _)
    (addRIq_step s7 l7 .rax 0x7#64 4) (keepR .rax (by decide) _ _) (df_add _ _ _ _)
  have l8 := g8.core.fr.live
  -- 1480: rax := rax & -8
  obtain ⟨s9, g9, rg9, mm9, ff9⟩ := h.adv g8 i1480_l rfl rfl
    (by rw [show accessOf i1480 s8 = [] from accessOf_binRegImm s8 4 .and .q .rax 0xfffffffffffffff8#64]
        exact safeAcc_nil _ _)
    (andRIq_step s8 l8 .rax 0xfffffffffffffff8#64 4) (keepR .rax (by decide) _ _) (df_logic _ _ _ _)
  have l9 := g9.core.fr.live
  have x9 : s9.regs.get .rax = nv (roundUp8 ((el m a).memSize * cnt m a)) := by
    rw [rg9, Regs.get_set_same, rg8, Regs.get_set_same, x7, round8]
  -- 1484: rax := rax + r8
  have x9r : s9.regs.get .r8 = nv stp.next := by
    rw [rg9, Regs.get_set_ne _ _ _ _ (by decide), rg8, Regs.get_set_ne _ _ _ _ (by decide), rg7,
      Regs.get_set_ne _ _ _ _ (by decide), rg6, Regs.get_set_ne _ _ _ _ (by decide), rg5,
      Regs.get_set_ne _ _ _ _ (by decide)]
    show s4.regs.get .r8 = _
    rw [rg4 .r8 (by decide)]; exact hr8
  obtain ⟨s10, g10, rg10, mm10, ff10⟩ := h.adv g9 i1484_l rfl rfl
    (by rw [show accessOf i1484 s9 = [] from accessOf_binRegReg s9 3 .add .q .rax .r8]; exact safeAcc_nil _ _)
    (addRR_step s9 l9 .rax .r8 3) (keepR .rax (by decide) _ _) (df_add _ _ _ _)
  have l10 := g10.core.fr.live
  have x10 : s10.regs.get .rax = nv (stp.next + roundUp8 ((el m a).memSize * cnt m a)) := by
    rw [rg10, Regs.get_set_same, x9, x9r, ← BitVec.ofNat_add, Nat.add_comm]
  -- 1487: [r13 + 8] := rax
  have r13' : s10.regs.get .r13 = nv a.cursor := g10.core.fr.r13
  obtain ⟨s11, g11, rg11, lw11⟩ := h.advCur (st' := stF m a r b stp) g10 i1487_l rfl rfl 8 _ (Or.inr rfl)
    (fun h => by cases h)
    (A := s10.regs.get .r13 + 0x8#64) (w := s10.regs.get .rax) (by rw [r13']; exact h.cur8') x10
    (by rw [accessOf_store s10 4 .r13 .rax 0x8#64]; simp)
    (movStore_step s10 l10 .rax .r13 0x8#64 4) rfl (Or.inl ⟨rfl, rfl⟩)
  -- the facts of the state at 1491
  have MM : s10.mem = s4.mem := by rw [mm10, mm9, mm8, mm7, mm6, mm5]
  have LW : ∀ c, c + 8 ≤ 176 → lw e s11 c = lw e s4 c := by
    intro c hc; rw [lw11 c hc]; show s10.mem.readSize .q _ = s4.mem.readSize .q _; rw [MM]
  have GR : ∀ x, x ≠ .rax → x ≠ .rcx → x ≠ .rdx → x ≠ .r8 → s11.regs.get x = s0.regs.get x := by
    intro x h1 h2 h3 h4
    rw [rg11, rg10, Regs.get_set_ne _ _ _ _ (Ne.symm h1), rg9, Regs.get_set_ne _ _ _ _ (Ne.symm h1), rg8,
      Regs.get_set_ne _ _ _ _ (Ne.symm h1), rg7, Regs.get_set_ne _ _ _ _ (Ne.symm h1), rg6,
      Regs.get_set_ne _ _ _ _ (Ne.symm h1), rg5, Regs.get_set_ne _ _ _ _ (Ne.symm h2), rg4 x h3, rg3, rg2,
      Regs.get_set_ne _ _ _ _ (Ne.symm h4), rg1]
  refine ⟨s11, 10 + k4, by omega, g11.cast (by omega) (by rfl), ?_, ?_, ?_, ?_, GR⟩
  · rw [GR .r15 (by decide) (by decide) (by decide) (by decide)]; exact r15
  · rw [LW 0x48 (by omega)]; exact w48''
  · rw [LW 0x50 (by omega)]; exact w50''
  · rw [LW 0x58 (by omega)]; exact w58''

end Setup

end Ssz.X86_64.ssz_decode_value
