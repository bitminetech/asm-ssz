import SszProofs.X86_64.ssz_decode_value.PathE2

/-! Group (e) on x86-64, label 50 (offsets 1360 to 1390): the element's node.

1360 `mov 0x10(%r12), %rax`, 1365 `imul $72, %rax, %rax`, 1369 `add (%rbx), %rax` (the node
address of the element), 1372 `mov %rax, 0x48(%rsp)`, 1377 `mov 0x18(%rax), %rcx` (the
element's `ssz_size`), 1381 `test %rcx, %rcx`, 1384 `je 1619`.
`Setup.e_head`: 7 steps to 1619 (variable size elements) or to 1390. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (ne_sub e_sub a_sub ae_sub ne_logic e_logic imulRI_step testRR_step
  addRR_step cmpMI_step stImm_step zeroD_step movImmD_step imul_eq)

/-- The facts after label 50's head. -/
structure H50 (e : Env) (m : Bytes) (a : Args) (s s0 : Cpu) : Prop where
  rax : s.regs.get .rax = nv ((D m a).nodeAddr (nd m a).element)
  rcx : s.regs.get .rcx = nv (el m a).sszSize
  l48 : lw e s 0x48 = nv ((D m a).nodeAddr (nd m a).element)
  regs : ∀ x, x ≠ .rax → x ≠ .rcx → s.regs.get x = s0.regs.get x
  lws : ∀ c, c + 8 ≤ 176 → (c + 8 ≤ 0x48 ∨ 0x48 + 8 ≤ c) → lw e s c = lw e s0 c

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
theorem e_head {s0 : Cpu} {n : Nat} {st : DState} (g0 : Gd e m a s0 n 1360 st) (rs : RegionOffStack e m a)
    (hel : (nd m a).element < (D m a).nodesCount) :
    ((el m a).sszSize = 0 → ∃ s, Gd e m a s (n + 7) 1619 st ∧ H50 e m a s s0) ∧
    ((el m a).sszSize ≠ 0 → ∃ s, Gd e m a s (n + 7) 1390 st ∧ H50 e m a s s0) := by
  have co0 := g0.core
  have hi := h.nodeIdx_lt
  have hc64 : a.ctx + 64 ≤ 2 ^ 64 := ctxFits_of_entry h.entry
  have hnodes : ctxNodes m a.ctx = a.desc + (D m a).nodesOffset := ctxNodes_of_entry h.entry
  have l0 := co0.fr.live
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  -- 1360: rax := [r12 + 0x10]
  obtain ⟨sf1, v1⟩ := h.rdN g0 hi (h.selfN co0) 16 (by omega)
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g0 i1360_l rfl rfl
    (by rw [accessOf_load s0 5 .rax .r12 0x10#64]; exact sf1)
    (movLoad_step s0 l0 .rax .r12 0x10#64 5) (keepR .rax (by decide) _ _) rfl
  have x1 : s1.regs.get .rax = nv (nd m a).element := by rw [rg1, Regs.get_set_same]; exact v1
  have l1 := g1.core.fr.live
  -- 1365: rax := rax * 72
  obtain ⟨s2, g2, rg2, mm2, ff2⟩ := h.adv g1 i1365_l rfl rfl
    (by rw [show accessOf i1365 s1 = _ from Ssz.X86_64.Machine.accessOf_imulr s1 4 .rax .rax (some 0x48#64)]
        exact safeAcc_nil _ _)
    (imulRI_step s1 l1 .rax .rax 0x48#64 4) (keepR .rax (by decide) _ _) (df_mul _ _ _ _ _ _)
  have x2 : s2.regs.get .rax = nv ((nd m a).element * 72) := by
    rw [rg2, Regs.get_set_same, imul_eq, x1, ← BitVec.ofNat_mul]
  have l2 := g2.core.fr.live
  -- 1369: rax := rax + [rbx]
  obtain ⟨sf3, v3⟩ := h.rdX g2 0 (by omega)
  obtain ⟨s3, g3, rg3, mm3, ff3⟩ := h.adv g2 i1369_l rfl rfl
    (by rw [show accessOf i1369 s2 = _ from Ssz.X86_64.Machine.accessOf_addRM s2 3 .rax .rbx]; exact sf3)
    (Ssz.X86_64.addRM_step s2 l2 .rax .rbx 3) (keepR .rax (by decide) _ _) (df_add _ _ _ _)
  have x3 : s3.regs.get .rax = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [BitVec.add_zero] at v3
    rw [rg3, Regs.get_set_same, x2, v3, ← BitVec.ofNat_add]
    refine congrArg nv ?_
    show (nd m a).element * 72 + ctxNodes m a.ctx = (D m a).base + (D m a).nodesOffset + nodeStride * (nd m a).element
    rw [hnodes, show (D m a).base = a.desc from rfl, show nodeStride = 72 from rfl]
    omega
  have l3 := g3.core.fr.live
  have co3 := g3.core
  -- 1372: [SP + 0x48] := rax
  obtain ⟨s4, g4, rg4, ff4, w4, fr4⟩ := h.advS g3 rs i1372_l rfl rfl 0x48 (Or.inr ⟨by omega, by omega⟩)
    (h.rsp_add co3 0x48) (by rw [accessOf_store s3 5 .rsp .rax 0x48#64]; simp)
    (movStore_step s3 l3 .rax .rsp 0x48#64 5) rfl
  have l4 := g4.core.fr.live
  -- 1377: rcx := [rax + 0x18]
  have b4 : s4.regs.get .rax = nv ((D m a).nodeAddr (nd m a).element) := by rw [rg4]; exact x3
  obtain ⟨sf5, v5⟩ := h.rdN g4 hel b4 24 (by omega)
  obtain ⟨s5, g5, rg5, mm5, ff5⟩ := h.adv g4 i1377_l rfl rfl
    (by rw [accessOf_load s4 4 .rcx .rax 0x18#64]; exact sf5)
    (movLoad_step s4 l4 .rcx .rax 0x18#64 4) (keepR .rcx (by decide) _ _) rfl
  have x5 : s5.regs.get .rcx = nv (el m a).sszSize := by rw [rg5, Regs.get_set_same]; exact v5
  have l5 := g5.core.fr.live
  -- 1381: test rcx, rcx
  obtain ⟨s6, g6, rg6, mm6, ff6⟩ := h.adv g5 i1381_l rfl rfl
    (by rw [show accessOf i1381 s5 = _ from accessOf_binRegReg s5 3 .test .q .rcx .rcx]; exact safeAcc_nil _ _)
    (testRR_step s5 l5 .rcx 3) (keepR0 _) (df_logic _ _ _ _)
  have l6 := g6.core.fr.live
  have hrcx : s6.regs.get .rcx = nv (el m a).sszSize := by rw [rg6]; exact x5
  have hsz : (el m a).sszSize < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have fl : Cc.e.eval s6.flags = decide ((el m a).sszSize = 0) := by
    rw [ff6, e_logic, x5]
    simp only [decide_eq_decide]
    exact nv_eq_lit hsz (by decide)
  have GR : ∀ x, x ≠ .rax → x ≠ .rcx → s6.regs.get x = s0.regs.get x := by
    intro x h1 h2
    rw [rg6, rg5, rg4, rg3, rg2, rg1]
    simp [Ne.symm h1, Ne.symm h2]
  have LW : ∀ c, c + 8 ≤ 176 → (c + 8 ≤ 0x48 ∨ 0x48 + 8 ≤ c) → lw e s6 c = lw e s0 c := by
    intro c hc1 hc2
    show s6.mem.readSize .q _ = s0.mem.readSize .q _
    rw [mm6, mm5]
    refine (fr4 c hc1 hc2).trans ?_
    show s3.mem.readSize .q _ = _
    rw [mm3, mm2, mm1]
  have W48 : lw e s6 0x48 = nv ((D m a).nodeAddr (nd m a).element) := by
    show s6.mem.readSize .q _ = _
    rw [mm6, mm5]
    exact w4.trans x3
  have RAX : s6.regs.get .rax = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [rg6, rg5, Regs.get_set_ne _ _ _ _ (by decide), rg4]; exact x3
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · have gj := h.jt g6 i1384_l 1619 (by decide) (by rw [offset_eq]; rfl) (by rw [fl]; simp [hz])
    exact ⟨_, gj, RAX, hrcx, W48, GR, LW⟩
  · have gj := h.jf g6 i1384_l (by rw [fl]; simp [hz])
    exact ⟨_, gj, RAX, hrcx, W48, GR, LW⟩

end Setup

end Ssz.X86_64.ssz_decode_value
