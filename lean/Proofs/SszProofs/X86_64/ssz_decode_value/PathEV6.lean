import SszProofs.X86_64.ssz_decode_value.PathEV5
import SszProofs.X86_64.ssz_decode_value.PathEV3
import SszProofs.X86_64.ssz_decode_value.PathEV2

/-! Group (e) on x86-64, label 60 and label 64 glue.

- `Setup.ev_kind`: 1619 to 1693 for a list (`mov 0x40(%rsp), %rcx`, `cmp $7, %rcx`, `jne 1693`).
- `Setup.ev_e64`: label 64 (1791) to the offset check loop at 1798 with no entry checked
  (`mov 0x50(%rsp), %r8`, `xor %ecx, %ecx`). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_sub a_sub ne_logic e_logic zeroD_step)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
/-- 1619 to 1693: the node is not a vector. -/
theorem ev_kind {s0 : Cpu} {n : Nat} {st : DState} (g0 : Gd e m a s0 n 1619 st) (hnv : (nd m a).kind ≠ kindVector) :
    ∃ s, Gd e m a s (n + 3) 1693 st ∧ (∀ x, x ≠ .rcx → s.regs.get x = s0.regs.get x) ∧ s.mem = s0.mem := by
  have co0 := g0.core
  have l0 := co0.fr.live
  obtain ⟨sf1, v1⟩ := h.rdS co0 0x40 (by omega)
  have k40 : lw e s0 0x40 = nv (nd m a).kind := by
    have := co0.kind; rwa [show SP e + (0x40 : Val) = nv (rE e - 168 + 0x40) from h.sp_add 0x40] at this
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g0 i1619_l rfl rfl
    (by rw [accessOf_load s0 5 .rcx .rsp 0x40#64]; exact sf1)
    (movLoad_step s0 l0 .rcx .rsp 0x40#64 5) (keepR .rcx (by decide) _ _) rfl
  have l1 := g1.core.fr.live
  have x1 : s1.regs.get .rcx = nv (nd m a).kind := by rw [rg1, Regs.get_set_same, v1, k40]
  obtain ⟨s2, g2, rg2, mm2, ff2⟩ := h.adv g1 i1624_l rfl rfl
    (by rw [show accessOf i1624 s1 = [] from accessOf_binRegImm s1 4 .cmp .q .rcx 0x7#64]; exact safeAcc_nil _ _)
    (cmpRegImm_step s1 l1 .rcx 0x7#64 4) (keepR0 _) (df_sub _ _ _ _)
  have fne : Cc.ne.eval s2.flags = true := by
    rw [ff2, ne_sub]
    show (!decide (s1.regs.get .rcx = 0x7#64)) = true
    rw [x1]
    have : ¬ nv (nd m a).kind = 0x7#64 := by
      intro hh
      have hk : (nd m a).kind < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
      have := (ev_nv_eq hk (by decide : 7 < 2 ^ 64)).mp hh
      exact hnv this
    simp [this]
  have gj := h.jt g2 i1628_l 1693 (by decide) (by rw [offset_eq]; rfl) fne
  refine ⟨_, gj.cast (by omega) rfl, fun x hx => ?_, ?_⟩
  · show s2.regs.get x = _
    rw [rg2, rg1, Regs.get_set_ne _ _ _ _ hx.symm]
  · show s2.mem = _
    rw [mm2, mm1]

set_option maxHeartbeats 4000000 in
/-- Label 64 (1791) to the loop at 1798, no entry checked. -/
theorem ev_e64 {s0 s : Cpu} {n r b count : Nat} {st : DState} (g : Gd e m a s n 1791 st) (V : V64 e m a s s0 st count)
    (r14 : s0.regs.get .r14 = nv r) (r15 : s0.regs.get .r15 = nv b) (rbp : s0.regs.get .rbp = nv (scope m a))
    (w48 : lw e s0 0x48 = nv ((D m a).nodeAddr (nd m a).element)) :
    ∃ s', L65 e m a s' (n + 2) r b st count 0 := by
  have co := g.core
  have l0 := co.fr.live
  obtain ⟨sf1, v1⟩ := h.rdS co 0x50 (by omega)
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g i1791_l rfl rfl
    (by rw [accessOf_load s 5 .r8 .rsp 0x50#64]; exact sf1)
    (movLoad_step s l0 .r8 .rsp 0x50#64 5) (keepR .r8 (by decide) _ _) rfl
  have l1 := g1.core.fr.live
  have x1 : s1.regs.get .r8 = nv count := by rw [rg1, Regs.get_set_same, v1]; exact V.w50
  obtain ⟨s2, g2, rg2, mm2, ff2⟩ := h.adv g1 i1796_l rfl rfl
    (by rw [show accessOf i1796 s1 = [] from by
          simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]]
        exact safeAcc_nil _ _)
    (zeroD_step s1 l1 .rcx 2) (keepR .rcx (by decide) _ _) (df_logic _ _ _ _)
  refine ⟨s2, g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rg2, Regs.get_set_same]; rfl
  · rw [rg2, Regs.get_set_ne _ _ _ _ (by decide)]; exact x1
  · rw [rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1, Regs.get_set_ne _ _ _ _ (by decide)]; exact V.rsi
  · rw [rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1, Regs.get_set_ne _ _ _ _ (by decide),
      V.regs _ (by decide) (by decide) (by decide) (by decide)]; exact rbp
  · rw [rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1, Regs.get_set_ne _ _ _ _ (by decide),
      V.regs _ (by decide) (by decide) (by decide) (by decide)]; exact r14
  · rw [rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1, Regs.get_set_ne _ _ _ _ (by decide),
      V.regs _ (by decide) (by decide) (by decide) (by decide)]; exact r15
  · show s2.mem.readSize .q _ = _
    rw [mm2, mm1]
    exact (V.lws 0x48 (by omega) (Or.inl (by omega))).trans w48
  · show s2.mem.readSize .q _ = _
    rw [mm2, mm1]
    exact V.w50

end Setup

end Ssz.X86_64.ssz_decode_value
