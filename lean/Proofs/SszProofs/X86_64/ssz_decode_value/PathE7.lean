import SszProofs.X86_64.ssz_decode_value.PathE6

/-! Group (e) on x86-64: label 55 (offsets 1587 to 1614), the empty part.

1587 `mov 0x8(%r13), %r8`, 1591 `xor %r9d, %r9d`, `WRITE_PARTREF %r8, %r9` (1594 to 1613), 1614
`jmp 1994`. `Setup.e55`: from a state at 1587 to `Fin`, given that the walk's `decElems` is the
part with count 0.

- `walk_mem`: a store of the state before `decFinish` is a store of the walk.
- `part_facts`: the offset base of a part is below its `next` in write mode. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (zeroD_step)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

theorem walk_mem {m : Bytes} {a : Args} {st' fin : DState}
    (hd : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st')) (hfin : walk m a = .ok fin) : ∀ w ∈ st'.writes, w ∈ fin.writes := by
  rw [walk_step, hd, Ssz.Proofs.Reference.DecodeWalk.finish_ok] at hfin
  by_cases hf : (slotRef m a).form = formNested
  · rw [if_pos hf] at hfin
    injection hfin with hfin; subst hfin
    intro w hw; exact List.mem_append_left _ hw
  · rw [if_neg hf] at hfin
    injection hfin with hfin; subst hfin; exact fun w hw => hw

theorem part_b_le {m : Bytes} {a : Args} (he : entry m a) {r b : Nat} {stp : DState}
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) : b ≤ stp.next := by
  rcases hP with ⟨_, _, _, rfl, rfl⟩ | ⟨hpl, hs, _, rfl, rfl⟩
  · show (slotRef m a).p ≤ (slotRef m a).p + _; omega
  · exact (Ssz.Proofs.Reference.DecodeRequests.part_base_le m a he hpl hs).2.2

theorem part_b_lt {m : Bytes} {a : Args} {r b : Nat} {stp : DState}
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) : b < 2 ^ 64 := by
  rcases hP with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  · exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

theorem part_next_lt {m : Bytes} {a : Args} {r b : Nat} {stp : DState} (he : entry m a)
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) : stp.next < 2 ^ 64 := by
  rcases hP with ⟨hf, hk, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact Ssz.Proofs.Reference.DecodeRequests.nest_fit m a he hf (Or.inr hk)
  · exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
theorem e55 {SB : Bytes → Args → Nat} (hSB : 2 ^ 72 ≤ SB m a) (rs : RegionOffStack e m a)
    (j1967 : J1967 SB e m a) {s0 : Cpu} {n r b : Nat} {stp : DState} (g : Gd e m a s0 n 1587 stp) (hn : n ≤ 256)
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (r14 : s0.regs.get .r14 = nv r) (r15 : s0.regs.get .r15 = nv b)
    (hE : decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp =
      .ok (stp.store (partRefWrite r stp.next b 0)))
    (hpw : peWalk m a r b stp) : Fin SB e m a := by
  have l0 := g.core.fr.live
  have hnx := part_next_lt h.entry hP
  have hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (stp.store (partRefWrite r stp.next b 0))) := by rw [hpw, hE]
  -- 1587: r8 := [r13 + 8]
  obtain ⟨sf1, v1⟩ := h.rdC8 g
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g i1587_l rfl rfl
    (by rw [accessOf_load s0 4 .r8 .r13 0x8#64]; exact sf1)
    (movLoad_step s0 l0 .r8 .r13 0x8#64 4) (keepR .r8 (by decide) _ _) rfl
  have l1 := g1.core.fr.live
  have x1 : s1.regs.get .r8 = nv stp.next := by rw [rg1, Regs.get_set_same]; exact v1
  -- 1591: r9d := 0
  obtain ⟨s2, g2, rg2, mm2, ff2⟩ := h.adv g1 i1591_l rfl rfl
    (by rw [show accessOf i1591 s1 = [] from by
          simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]]
        exact safeAcc_nil _ _)
    (zeroD_step s1 l1 .r9 3) (keepR .r9 (by decide) _ _) (df_logic _ _ _ _)
  have x2 : s2.regs.get .r9 = nv 0 := by rw [rg2, Regs.get_set_same]; rfl
  have x2' : s2.regs.get .r8 = nv stp.next := by
    rw [rg2, Regs.get_set_ne _ _ _ _ (by decide)]; exact x1
  have x2r : s2.regs.get .r14 = nv r := by
    rw [rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1, Regs.get_set_ne _ _ _ _ (by decide)]; exact r14
  have x2b : s2.regs.get .r15 = nv b := by
    rw [rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1, Regs.get_set_ne _ _ _ _ (by decide)]; exact r15
  -- WRITE_PARTREF %r8, %r9
  obtain ⟨s3, k, hk, g3, rg3, lw3⟩ := h.wpr g2 rs (X := .r8) (Y := .r9) x2' x2 x2r x2b hnx (by decide)
    (part_b_lt hP) (by decide) (fun _ => part_b_le h.entry hP)
    (fun hw fin hfin => walk_mem hstep hfin _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
    i1594_l i1599_l i1601_l i1604_l i1607_l i1610_l (by rw [offset_eq]; rfl) (by decide)
  -- 1614: jmp 1994
  have g4 := h.jm g3 i1614_l 1994 (by decide) (by rw [offset_eq]; rfl)
  exact j1967 _ _ _ g4.reach (by omega) g4.core rfl hstep g4.cur

end Setup

end Ssz.X86_64.ssz_decode_value
